"""Turing machines for SWAP and for the exchange of the second and third
entries of a stack (SW23).  The proof engine and the helpers are copied
from ` agent_ctmops.py ` , whose theorems are in the database before the
anchor."""

import itertools
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from port import Db, anchorEnd  # noqa: E402

AUTHOR = "opus"
ANCHOR = "tmstk0fv"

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
        key = (ref, hs, " ".join(f.split()) if f else None)
        memo = self.__dict__.setdefault("memo", {})
        if key in memo:
            return memo[key]
        memo[key] = name = self._call(ref, *hs, f=f)
        return name

    def _call(self, ref, *hs, f=None):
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
        elif re.fullmatch(r"; 1 \d", e):
            s = P.a1(self.K, f"1{e[-1]}nn0")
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

def rep0(c, s, x, xv=None):
    """` ( K -> REP ( s , 0 , x ) = x ) ` ."""
    v = xv or c.v(x)
    return c.P.app("tmblkrep0", v, f=f"{REP(s, '0', x)} = {x}")


def repsuc(c, s, j, x):
    return c.P.app("tmblkrepsuc", c.nn(j),
                   f=f"{REP(s, f'( {j} + 1 )', x)} = "
                   f"( {s} NCPair {REP(s, j, x)} )")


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

def blkval(c, a, r):
    return c.P.app("tmblkval", c.nn(a), c.nn(r),
                   f=f"( {a} TMBlk {r} ) = {REP('1', a, f'( 2 NCPair {r} )')}")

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

def _sqcl(c, F, A):
    t = rd(F)
    pre = "seq 0 ( ( u e. _V , v e. _V |-> ( ( "
    suf = f" NCNth ( {A} - v ) ) TMBlk u ) ) , ( _I |` NN0 ) )"
    if t.startswith(pre) and t.endswith(suf):
        C = t[len(pre):-len(suf)]
        return c.P.app("tmstksqcl", c.nn(C), c.nn(A))
    raise Fail(f"sqcl: {t} at {A}")


sqcl_hook = _sqcl  # noqa: F811

def pairfacts(c, a, b):
    """` NC1st ` and ` NC2nd ` of ` ( a NCPair b ) ` ."""
    P = c.P
    x = P.app("nc1stpair", c.nn(a), c.nn(b),
              f=f"( NC1st ` ( {a} NCPair {b} ) ) = {a}")
    y = P.app("nc2ndpair", c.nn(a), c.nn(b),
              f=f"( NC2nd ` ( {a} NCPair {b} ) ) = {b}")
    return x, y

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


MV = {-1: "-u 1", 0: "0", 1: "1"}


def NUM(q):
    """The set.mm numeral of a state or symbol (decimals from 10 on)."""
    if isinstance(q, int) and q >= 10:
        assert q < 20
        return f"; 1 {q - 10}"
    return str(q)


def kk(q, s):
    return f"<. {NUM(q)} , {NUM(s)} >."


def vv(r, w, m):
    return f"<. <. {NUM(r)} , {NUM(w)} >. , {MV[m]} >."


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
    """` |- a =/= b ` for distinct numbers below 20."""
    lo, hi = sorted((int(a), int(b)))
    if hi <= 9:
        lt = P("0lt1") if (lo, hi) == (0, 1) else \
            P(f"{hi}pos") if lo == 0 else P(f"{lo}lt{hi}")
    elif lo <= 9:
        l10 = P("10pos") if lo == 0 else P(f"{lo}lt10")
        lt = P("declti", P("1nn"), P(f"{hi - 10}nn0"), P(f"{lo}nn0"), l10)
    else:
        lt = P("declt", P("1nn0"), P(f"{lo - 10}nn0"), P(f"{hi - 10}nn"),
               P("0lt1") if lo == 10 and hi == 11 else
               P(f"{hi - 10}pos") if lo == 10 else
               P(f"{lo - 10}lt{hi - 10}"))
    re_ = P(f"{lo}re") if lo <= 9 else P("nn0rei", P(f"{lo}nn0"))
    s = P("ltneii", re_, lt, f=f"{NUM(lo)} =/= {NUM(hi)}")
    return s if int(a) == lo else P("necomi", s)


def pair_ne(P, k1, k2, first=None):
    """` |- <. q1 , s1 >. =/= <. q2 , s2 >. ` ; ` first ` may be a setvar
    in place of ` s1 ` when the states differ."""
    (q1, s1), (q2, s2) = k1, k2
    a1, b1, a2, b2 = q1, s1, q2, s2
    q1, s1, q2, s2 = NUM(q1), NUM(s1), NUM(q2), NUM(s2)
    if a1 != a2:
        d = P("orci", num_ne(P, a1, a2), f=f"( {q1} =/= {q2} \\/ {s1} =/= "
              f"{s2} )")
    else:
        d = P("olci", num_ne(P, b1, b2), f=f"( {q1} =/= {q2} \\/ {s1} =/= "
              f"{s2} )")
    sx = P("vex", f=f"{s1} e. _V") if not str(s1).isdigit() else \
        num_ex(P, b1)
    o = P("opthne", num_ex(P, a1), sx,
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
        Q_, S_, R_, W_ = NUM(q), NUM(s), NUM(r), NUM(w)
        a = P("opelxpi", f=f"( ( {Q_} e. NN0 /\\ {S_} e. NN0 ) -> {kk(q, s)} "
              f"e. ( NN0 X. NN0 ) )")
        a = P("mp2an", P(f"{q}nn0"), P(f"{s}nn0"), a)
        b = P("opelxpi", f=f"( ( {R_} e. NN0 /\\ {W_} e. NN0 ) -> <. {R_} , "
              f"{W_} >. e. ( NN0 X. NN0 ) )")
        b = P("mp2an", P(f"{r}nn0"), P(f"{w}nn0"), b)
        tp = {-1: "tpid1", 0: "tpid2", 1: "tpid3"}[m]
        mx = {-1: P("negex", f="-u 1 e. _V"), 0: P("c0ex"),
              1: P("1ex")}[m]
        t = P(tp, mx, f=f"{MV[m]} e. {{ -u 1 , 0 , 1 }}")
        b = P("opelxpi", f=f"( ( <. {R_} , {W_} >. e. ( NN0 X. NN0 ) /\\ "
              f"{MV[m]} e. {{ -u 1 , 0 , 1 }} ) -> {vv(r, w, m)} e. ( ( NN0 "
              f"X. NN0 ) X. {{ -u 1 , 0 , 1 }} ) )")
        b = P("mp2an", P("mp2an", P(f"{r}nn0"), P(f"{w}nn0"),
                         P("opelxpi", f=f"( ( {R_} e. NN0 /\\ {W_} e. NN0 ) -> "
                           f"<. {R_} , {W_} >. e. ( NN0 X. NN0 ) )")), t, b)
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
            out.append(("h", f"|- A. s e. NN0 -. <. {NUM(self.halt)} , s >. e. "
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
        return P.app(lab, tm, c.nn(NUM(q)), c.nn(L), c.nn(NUM(s)), c.nn(R),
                     d, f)

    def haltdm(self, c, X):
        """` ( K -> -. <. halt , ( TMDec ` X ) >. e. dom ( TMStep ` D ) ) ` ."""
        P = c.P
        H = NUM(self.halt)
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
    H = NUM(M["halt"])
    keys = [(q, s) for q, s, _, _, _ in tab]
    nes = [pair_ne(P, (M["halt"], "s"), k) for k in keys]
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


# The machines.  The core (states 1 to 10) is shared:  it exchanges the
# blocks at the head and the next block, for any cells to the left.

CORE = [(1, 1, 2, 3, 1), (1, 2, 6, 1, 1), (2, 1, 2, 1, 1), (2, 2, 3, 2, 1),
        (3, 1, 3, 1, 1), (3, 3, 4, 3, -1), (3, 2, 4, 2, -1), (3, 0, 4, 2, -1),
        (4, 1, 5, 3, -1), (4, 2, 8, 1, -1), (5, 1, 5, 1, -1), (5, 2, 5, 2, -1),
        (5, 3, 1, 3, 1), (6, 1, 6, 1, 1), (6, 3, 7, 3, -1), (6, 2, 7, 2, -1),
        (6, 0, 7, 2, -1), (7, 1, 9, 2, 1), (8, 1, 8, 1, -1), (8, 3, 9, 2, 1),
        (9, 1, 9, 1, 1), (9, 3, 9, 1, 1), (9, 2, 10, 2, -1),
        (10, 1, 10, 1, -1), (10, 2, 10, 2, -1), (10, 3, 10, 1, -1)]
TSWAP = [(0, 0, 0, 2, 0), (0, 1, 1, 1, 0), (0, 2, 1, 2, 0)] + CORE + \
    [(10, 0, 11, 0, 1)]
TSW23 = [(0, 0, 0, 2, 0), (0, 1, 0, 1, 1), (0, 2, 1, 4, 1),
         (1, 0, 10, 0, -1)] + CORE + \
    [(10, 4, 11, 2, -1), (11, 1, 11, 1, -1), (11, 0, 12, 0, 1)]
MCORE = Mach(CORE, None)
MS = Mach(TSWAP, 11)
M23 = Mach(TSW23, 12)


# Walks to the right that replace the symbol ` S ` by ` T ` .

KW = "( L e. NN0 /\\ R e. NN0 /\\ J e. NN0 )"
TSD = "( TMStep ` D )"


def LV(x, r):
    """The code after a step to the left from cells ` x ` to the left of
    the head:  ` ( ( NC2nd ` x ) NCPair ( ( NC1st ` x ) NCPair r ) ) ` ."""
    return PR(N2(x), PR(N1(x), r))


WTH = [("1", "|- D e. TM"), ("2", "|- Q e. NN0"), ("3", "|- S e. NN0"),
       ("4", "|- T e. NN0"), ("5", "|- <. Q , S >. e. dom D"),
       ("6", "|- ( D ` <. Q , S >. ) = <. <. Q , T >. , 1 >.")]
P = Pf(WTH)
ST = CF("Q", PR("L", REP("S", "J", "R")))


def XW(i):
    return REACH("D", ST, CF("Q", PR(REP("T", i, "L"),
                                     REP("S", f"( J - {i} )", "R"))))


def _b(c):
    P = c.P
    r = rrefl(P, c.K, ST)
    e1 = rep0(c, "T", "L")
    e2 = P("subid1d", c.cc("J"))
    return P.rwr(r, XW("0"), [e1, e2])


def _s(d, ih):
    P = d.P
    e = jk(d, "J", "j")
    J1 = "( J - ( j + 1 ) )"
    ih = P.rw(ih, [e])
    ih = P.rw(ih, [repsuc(d, "S", J1, "R")])
    st = P.app("tmopstepr", hyp(d, "1"), d.nn("Q"), d.nn(REP("T", "j", "L")),
               d.nn("S"), d.nn(REP("S", J1, "R")), hyp(d, "5"), hyp(d, "6"))
    r = rstep(P, ih, st)
    return P.rwr(r, XW("( j + 1 )"), [repsuc(d, "T", "j", "L")])


r = nindle(P, KW, XW, "J", "J", _b, _s)
x = walk_final(P, KW, r, "J", XW("J"))
c = Ctx(P, KW)
x = P.rw(x, [P("subidd", c.cc("J"))])
P.rw(x, [rep0(c, "S", "R")])
thm("tmopswwalkr",
    "A machine that in state ` Q ` writes ` T ` over the symbol ` S ` and "
    "moves right walks over a run of ` J ` cells with the symbol ` S ` and "
    "replaces them by ` T ` .  Compare ~ tmopwalkr .",
    f"( {KW} -> {REACH('D', ST, CF('Q', PR(REP('T', 'J', 'L'), 'R')))} )", P)


def walkrw(c, q, s, t, L, R, J):
    P = c.P
    return P.app("tmopswwalkr", c.nn(L), c.nn(R), c.nn(J),
                 h=["tm", P(f"{q}nn0"), P(f"{s}nn0"), P(f"{t}nn0"),
                    f"d{q}{s}", f"f{q}{s}"])


# Two runs of one symbol make one run.

KA = "( S e. NN0 /\\ X e. NN0 /\\ K e. NN0 )"
P = Pf()


def RA(i):
    return f"{REP('S', i, REP('S', 'K', 'X'))} = {REP('S', f'( {i} + K )', 'X')}"


def _b(c):
    P = c.P
    a = rep0(c, "S", REP("S", "K", "X"))
    b = P.cong(c.K, REP("S", "( 0 + K )", "X"), [P("addlidd", c.cc("K"))])
    return P("eqtr4d", a, b)


def _s(d, ih):
    P = d.P
    a = repsuc(d, "S", "j", REP("S", "K", "X"))
    a = P("eqtrd", a, P.cong(d.K, f"( S NCPair {REP('S', 'j', REP('S', 'K', 'X'))} )", [ih]))
    b = P.cong(d.K, REP("S", "( ( j + 1 ) + K )", "X"),
               [P("add32d", d.cc("j"), d.cc("1"), d.cc("K"))])
    b = P("eqtrd", b, repsuc(d, "S", "( j + K )", "X"))
    return P("eqtr4d", a, b)


r = nind(P, KA, RA("i"), "J", _b, _s)
thm("tmopswrepadd",
    "A run of ` J ` cells with the symbol ` S ` in front of a run of ` K ` "
    "such cells is a run of ` J + K ` such cells.",
    f"( ( {KA} /\\ J e. NN0 ) -> {RA('J')} )", P)


def repadd(c, s, j, k, x):
    return c.P.app("tmopswrepadd", c.nn(s), c.nn(x), c.nn(k), c.nn(j),
                   f=f"{REP(s, j, REP(s, k, x))} = {REP(s, f'( {j} + {k} )', x)}")


# A step to the left onto the cells after the unmarked ones:  marked cells
# (symbol 3) and a 2, or a blank cell where the 2 is written.

def W3(j="J", r="R"):
    return REP("3", j, PR("2", r))


def DISJ(v="V", j="J", r="R"):
    return f"( {v} = {W3(j, r)} \\/ ( {v} = 0 /\\ {j} = 0 /\\ {r} = 0 ) )"


SLH = [("tm", "|- D e. TM"), ("q", "|- Q e. NN0"),
       ("d3", "|- <. Q , 3 >. e. dom D"),
       ("f3", "|- ( D ` <. Q , 3 >. ) = <. <. P , 3 >. , -u 1 >."),
       ("d2", "|- <. Q , 2 >. e. dom D"),
       ("f2", "|- ( D ` <. Q , 2 >. ) = <. <. P , 2 >. , -u 1 >."),
       ("d0", "|- <. Q , 0 >. e. dom D"),
       ("f0", "|- ( D ` <. Q , 0 >. ) = <. <. P , 2 >. , -u 1 >.")]
P = Pf(SLH)
KS = f"( ( L e. NN0 /\\ J e. NN0 /\\ R e. NN0 ) /\\ {DISJ()} )"
GOAL = f"{CF('Q', PR('L', 'V'))} {TSD} {CF('P', LV('L', W3()))}"


def stl(d, s, R, hd, hf):
    P = d.P
    return P.app("tmopstepl", hyp(d, "tm"), d.nn("Q"), d.nn("L"), d.nn(s),
                 d.nn(R), hyp(d, hd), hyp(d, hf))


def _c1(d):
    P = d.P
    vw = d.h(f"V = {W3()}")
    d.nns["V"] = P("eqeltrd", vw, d.nn(W3()))

    def z(e):
        P = e.P
        w0 = P("eqtrd", P.cong(e.K, W3(), [e.h("J = 0")]),
               rep0(e, "3", PR("2", "R")))
        st = stl(e, "2", "R", "d2", "f2")
        return P.rwr(st, GOAL, [P("eqtrd", e.h(f"V = {W3()}"), w0), w0])

    def nz(e):
        P = e.P
        an = e.h("-. J = 0")
        ne = P("sylibr", an, P("df-ne", f="( J =/= 0 <-> -. J = 0 )"))
        nn = P("sylibr", P("jca", e.nn("J"), ne),
               P("elnnne0", f="( J e. NN <-> ( J e. NN0 /\\ J =/= 0 ) )"))
        J1 = "( J - 1 )"
        e.nns[J1] = P.app("nnm1nn0", nn)
        e1 = P("eqcomd", P("npcand", P("nncnd", nn), P.a1(e.K, "ax-1cn"),
                           f=f"( {e.K} -> ( {J1} + 1 ) = J )"))
        w1 = P("eqtrd", P.cong(e.K, W3(), [e1]),
               repsuc(e, "3", J1, PR("2", "R")))
        st = stl(e, "3", W3(J1), "d3", "f3")
        return P.rwr(st, GOAL, [P("eqtrd", e.h(f"V = {W3()}"), w1), w1])
    return d.split("J = 0", z, nz)


def _c2(d):
    P = d.P
    v0 = P("eqtr4d", d.h("V = 0"), p00(d))
    w0 = P("eqtrd", P.cong(d.K, W3(), [d.h("J = 0"), d.h("R = 0")]),
           rep0(d, "3", PR("2", "0")))
    st = stl(d, "0", "0", "d0", "f0")
    return P.rwr(st, GOAL, [v0, w0])


c = Ctx(P, KS)
a = _c1(Ctx(P, f"( {KS} /\\ V = {W3()} )"))
b = _c2(Ctx(P, f"( {KS} /\\ ( V = 0 /\\ J = 0 /\\ R = 0 ) )"))
P("mpjaodan", a, b, c.h(DISJ()))
thm("tmopswstepl",
    "A step to the left from a run of ` J ` cells with the symbol 3 "
    "followed by a 2 (which is read when ` J = 0 ` ), or from a blank cell, "
    "where a 2 is written.  In both cases the cells right of the head "
    "afterwards are the run and the 2.",
    f"( {KS} -> {GOAL} )", P)


def stepl3(c, q, L, V, J, R, disj):
    """The step of ~ tmopswstepl in state ` q ` ."""
    P = c.P
    return P.app("tmopswstepl", c.nn(L), c.nn(J), c.nn(R), disj,
                 h=["tm", P(f"{q}nn0"), f"d{q}3", f"f{q}3", f"d{q}2",
                    f"f{q}2", f"d{q}0", f"f{q}0"])


def disjl(c, V, J, R):
    """` ( K -> DISJ ) ` for ` V = W3 ( J , R ) ` itself."""
    P = c.P
    e = P("eqidd", f=f"( {c.K} -> {V} = {V} )")
    return P("orcd", e, f=f"( {c.K} -> {DISJ(V, J, R)} )")


# A step without moving on the first cell of a block.

B0H = [("tm", "|- D e. TM"), ("q", "|- Q e. NN0"),
       ("d1", "|- <. Q , 1 >. e. dom D"),
       ("f1", "|- ( D ` <. Q , 1 >. ) = <. <. P , 1 >. , 0 >."),
       ("d2", "|- <. Q , 2 >. e. dom D"),
       ("f2", "|- ( D ` <. Q , 2 >. ) = <. <. P , 2 >. , 0 >.")]
P = Pf(B0H)
KB3 = "( L e. NN0 /\\ A e. NN0 /\\ R e. NN0 )"
c = Ctx(P, KB3)
CQ0 = f"<. Q , {DEC(PR('L', BLK('A', 'R')))} >."
GB0 = f"{CQ0} {TSD} <. P , {DEC(PR('L', BLK('A', 'R')))} >."


def _z(d):
    P = d.P
    e = P("eqtrd", P.cong(d.K, BLK("A", "R"), [d.h("A = 0")]),
          P.app("tmblk0", d.nn("R")))
    st = P.app("tmopstep0", hyp(d, "tm"), d.nn("Q"), d.nn("L"), d.nn("2"),
               d.nn("R"), hyp(d, "d2"), hyp(d, "f2"))
    return P.rwr(st, GB0, [e])


def _p(d):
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
    st = P.app("tmopstep0", hyp(d, "tm"), d.nn("Q"), d.nn("L"), d.nn("1"),
               d.nn(BLK(J, "R")), hyp(d, "d1"), hyp(d, "f1"))
    return P.rwr(st, GB0, [e])


c.split("A = 0", _z, _p)
thm("tmopswblkst0",
    "A machine that in state ` Q ` keeps the symbols 1 and 2 and does not "
    "move makes a step without moving on the first cell of a block.  "
    "Compare ~ tmblkstepl .",
    f"( {KB3} -> {GB0} )", P)


# The core.  Marked cells have the symbol 3.  ` CJ ( J , A , B ) ` :  ` J `
# marked cells left of the head (then the cells ` L ` ), the head on ` A `
# unmarked ones, a 2, ` B ` unmarked ones, ` J ` marked cells and the 2 that
# ends the second block, then the cells ` R ` .

def CJ(j, a, b):
    return PR(REP("3", j, "L"),
              REP("1", a, PR("2", REP("1", b, W3(j)))))


def hl(keys):
    return [n for n, _ in MCORE.hyps(keys)]


def chain(P, r, *rest):
    for x in rest:
        r = rtr(P, r, x)
    return r


K1 = {(1, 1), (2, 1), (2, 2), (3, 1), (3, 3), (3, 2), (3, 0), (4, 1),
      (5, 1), (5, 2), (5, 3)}
P = Pf(MCORE.hyps(K1))
KR = "( ( L e. NN0 /\\ R e. NN0 /\\ J e. NN0 ) /\\ ( A e. NN0 /\\ B e. NN0 ) )"
c = Ctx(P, KR)
A1, B1, J1 = "( A + 1 )", "( B + 1 )", "( J + 1 )"
L3 = REP("3", "J", "L")
W = W3()
X0 = PR("2", REP("1", B1, W))
S0 = CF("1", CJ("J", A1, B1))
e = repsuc(c, "1", "A", X0)
st = MCORE.step(c, 1, 1, L3, REP("1", "A", X0))
r = P.rwr(reach1(P, st), REACH("D", S0, CF("2", PR(PR("3", L3),
                                                     REP("1", "A", X0)))), [e])
r = rtr(P, r, walkr(c, 2, 1, PR("3", L3), X0, "A"))
M1 = REP("1", "A", PR("3", L3))
r = rstep(P, r, MCORE.step(c, 2, 2, M1, REP("1", B1, W)))
r = rtr(P, r, walkr(c, 3, 1, PR("2", M1), W, B1))
M2 = REP("1", B1, PR("2", M1))
r = rstep(P, r, stepl3(c, 3, M2, W, "J", "R", disjl(c, W, "J", "R")))
M3 = REP("1", "B", PR("2", M1))
f1, f2 = pairfacts(c, "1", M3)
r = P.rw(r, [repsuc(c, "1", "B", PR("2", M1))])
r = P.rw(r, [f1, f2])
r = rstep(P, r, MCORE.step(c, 4, 1, M3, W))
r = rtr(P, r, walkl(c, 5, 1, 1, PR("2", M1), PR("3", W), "B"))
Z = REP("1", "B", PR("3", W))
f1, f2 = pairfacts(c, "2", M1)
r = P.rw(r, [f1, f2])
r = rstep(P, r, MCORE.step(c, 5, 2, M1, Z))
r = rtr(P, r, walkl(c, 5, 1, 1, PR("3", L3), PR("2", Z), "A"))
f1, f2 = pairfacts(c, "3", L3)
r = P.rw(r, [f1, f2])
r = rstep(P, r, MCORE.step(c, 5, 3, L3, REP("1", "A", PR("2", Z))))
P.rwr(r, REACH("D", S0, CF("1", CJ(J1, "A", "B"))),
      [repsuc(c, "3", "J", "L"), repsuc(c, "3", "J", PR("2", "R"))])
thm("tmopswlem1",
    "Lemma for ~ tmopswap :  one round of the core of the machine.  It "
    "marks the first unmarked 1 of the first block and the last unmarked 1 "
    "of the second block, and returns to the next unmarked cell.",
    f"( {KR} -> {REACH('D', S0, CF('1', CJ(J1, 'A', 'B')))} )", P)


P = Pf(MCORE.hyps(K1))
KL = "( ( L e. NN0 /\\ R e. NN0 /\\ N e. NN0 ) /\\ ( A e. NN0 /\\ B e. NN0 ) )"
SL = CF("1", CJ("0", "( N + A )", "( N + B )"))


def XD(i):
    return REACH("D", SL, CF("1", CJ(i, f"( ( N - {i} ) + A )",
                                    f"( ( N - {i} ) + B )")))


def _b(c):
    P = c.P
    r = rrefl(P, c.K, SL)
    return P.rwr(r, XD("0"), [P("subid1d", c.cc("N"))])


def _s(d, ih):
    P = d.P
    e = jk(d, "N", "j")
    ih = P.rw(ih, [e])
    X = "( N - ( j + 1 ) )"
    ea = P("add32d", d.cc(X), d.cc("1"), d.cc("A"))
    eb = P("add32d", d.cc(X), d.cc("1"), d.cc("B"))
    ih = P.rw(ih, [ea, eb])
    st = P.app("tmopswlem1", d.nn("L"), d.nn("R"), d.nn("j"),
               d.nn(f"( {X} + A )"), d.nn(f"( {X} + B )"), h=hl(K1))
    return rtr(P, ih, st)


r = nindle(P, KL, XD, "N", "N", _b, _s)
x = walk_final(P, KL, r, "N", XD("N"))
c = Ctx(P, KL)
x = P.rw(x, [P("subidd", c.cc("N"))])
P.rw(x, [P("addlidd", c.cc("A")), P("addlidd", c.cc("B"))])
thm("tmopswlem2",
    "Lemma for ~ tmopswap :  ` N ` rounds of the core with ~ tmopswlem1 .",
    f"( {KL} -> {REACH('D', SL, CF('1', CJ('N', 'A', 'B')))} )", P)


# The end when the first block has no unmarked ones left.

K3 = {(1, 2), (6, 1), (6, 3), (6, 2), (6, 0), (7, 1)}
P = Pf(MCORE.hyps(K3))
KE = (f"( ( L e. NN0 /\\ R e. NN0 /\\ N e. NN0 ) /\\ ( B e. NN0 /\\ V e. NN0 )"
      f" /\\ {DISJ('V', 'N', 'R')} )")
c = Ctx(P, KE)
L3 = REP("3", "N", "L")
W = W3("N")
S1 = CF("1", PR(L3, PR("2", REP("1", "B", "V"))))


def FIN(b, cc):
    return CF("9", PR(PR("2", REP("1", b, L3)), REP("1", cc, W)))


r = reach1(P, MCORE.step(c, 1, 2, L3, REP("1", "B", "V")))
r = rtr(P, r, walkr(c, 6, 1, PR("1", L3), "V", "B"))
M = REP("1", "B", PR("1", L3))
r = rstep(P, r, stepl3(c, 6, M, "V", "N", "R", c.h(DISJ("V", "N", "R"))))
r = P.rw(r, [repcom(c, "1", L3, "B")])
f1, f2 = pairfacts(c, "1", REP("1", "B", L3))
r = P.rw(r, [f1, f2])
r = rstep(P, r, MCORE.step(c, 7, 1, REP("1", "B", L3), W))
P.rwr(r, REACH("D", S1, FIN("B", "0")), [rep0(c, "1", W)])
thm("tmopswlem3",
    "Lemma for ~ tmopswap :  the core when the first block has no unmarked "
    "ones left.  The 2 between the blocks becomes a 1, and the last "
    "unmarked 1 of the second block becomes the new 2 between the blocks.",
    f"( {KE} -> {REACH('D', S1, FIN('B', '0'))} )", P)


# The end when the second block has no unmarked ones left.

K4 = {(1, 1), (2, 1), (2, 2), (3, 3), (3, 2), (3, 0), (4, 2), (8, 1), (8, 3)}
P = Pf(MCORE.hyps(K4))
KE = (f"( ( L e. NN0 /\\ R e. NN0 /\\ N e. NN0 ) /\\ ( A e. NN0 /\\ V e. NN0 )"
      f" /\\ {DISJ('V', 'N', 'R')} )")
c = Ctx(P, KE)
S2 = CF("1", PR(L3, REP("1", A1, PR("2", REP("1", "0", "V")))))
X0 = PR("2", "V")
e = repsuc(c, "1", "A", X0)
st = MCORE.step(c, 1, 1, L3, REP("1", "A", X0))
SA = CF("1", PR(L3, REP("1", A1, X0)))
r = P.rwr(reach1(P, st), REACH("D", SA, CF("2", PR(PR("3", L3),
                                                     REP("1", "A", X0)))), [e])
r = rtr(P, r, walkr(c, 2, 1, PR("3", L3), X0, "A"))
M1 = REP("1", "A", PR("3", L3))
r = rstep(P, r, MCORE.step(c, 2, 2, M1, "V"))
r = rstep(P, r, stepl3(c, 3, PR("2", M1), "V", "N", "R",
                       c.h(DISJ("V", "N", "R"))))
f1, f2 = pairfacts(c, "2", M1)
r = P.rw(r, [f1, f2])
r = rstep(P, r, MCORE.step(c, 4, 2, M1, W))
r = rtr(P, r, walkl(c, 8, 1, 1, PR("3", L3), PR("1", W), "A"))
f1, f2 = pairfacts(c, "3", L3)
r = P.rw(r, [f1, f2])
r = rstep(P, r, MCORE.step(c, 8, 3, L3, REP("1", "A", PR("1", W))))
ew = P("eqtr4d", repsuc(c, "1", "A", W), repcom(c, "1", W, "A"))
P.rwr(r, REACH("D", S2, FIN("0", A1)), [rep0(c, "1", "V"), rep0(c, "1", L3),
                                        ew])
thm("tmopswlem4",
    "Lemma for ~ tmopswap :  the core when the second block has no "
    "unmarked ones left.  The 2 between the blocks becomes a 1, and the "
    "last marked cell of the first block becomes the new 2 between the "
    "blocks.",
    f"( {KE} -> {REACH('D', S2, FIN('0', A1))} )", P)


# The final walks:  unmark the cells and return to the cells ` L ` .

K5 = {(9, 1), (9, 3), (9, 2), (10, 1), (10, 2), (10, 3)}
P = Pf(MCORE.hyps(K5))
KF = "( ( L e. NN0 /\\ R e. NN0 /\\ N e. NN0 ) /\\ ( B e. NN0 /\\ C e. NN0 ) )"
c = Ctx(P, KF)
G = PR("2", REP("1", "B", L3))
r = walkr(c, 9, 1, G, W, "C")
r = rtr(P, r, walkrw(c, 9, 3, 1, REP("1", "C", G), PR("2", "R"), "N"))
r = rstep(P, r, MCORE.step(c, 9, 2, REP("1", "N", REP("1", "C", G)), "R"))
r = rtr(P, r, walkl(c, 10, 1, 1, REP("1", "C", G), PR("2", "R"), "N"))
r = rtr(P, r, walkl(c, 10, 1, 1, G, REP("1", "N", PR("2", "R")), "C"))
Y = REP("1", "C", REP("1", "N", PR("2", "R")))
f1, f2 = pairfacts(c, "2", REP("1", "B", L3))
r = P.rw(r, [f1, f2])
r = rstep(P, r, MCORE.step(c, 10, 2, REP("1", "B", L3), Y))
r = rtr(P, r, walkl(c, 10, 1, 1, L3, PR("2", Y), "B"))
r = rtr(P, r, walkl(c, 10, 3, 1, "L", REP("1", "B", PR("2", Y)), "N"))
FOUT = CF("; 1 0", LV("L", REP("1", "N", REP("1", "B", PR("2", Y)))))
thm("tmopswlem5",
    "Lemma for ~ tmopswap :  the end of the core.  The machine walks right "
    "to the 2 that ends the second block, unmarking the cells, and walks "
    "left to the cells ` L ` , unmarking the cells of the first block.",
    f"( {KF} -> {REACH('D', FIN('B', 'C'), FOUT)} )", P)


# Normal forms of codes:  empty runs removed.

_RP = "seq 0 ( ( u e. _V , v e. _V |-> ( "
_RM = " NCPair u ) ) , ( NN0 X. { "


def _rep0s(t):
    """The innermost subterm ` REP ( s , 0 , x ) ` of the tree ` t ` , as
    ` ( s , x ) ` , or None."""
    if isvar(t):
        return None
    for k in t[1].values():
        f = _rep0s(k)
        if f:
            return f
    if t[0] == "cfv" and rd(t[1]["A"]) == "0":
        F = rd(t[1]["F"])
        if F.startswith(_RP) and F.endswith(" } ) )"):
            rest = F[len(_RP):-len(" } ) )")]
            i = rest.index(_RM)
            return rest[:i], rest[i + len(_RM):]
    return None


def to_nf(c, e, ops):
    """` ( K -> e = e' ) ` and ` e' ` :  ` ops ` is a list of lists of
    equality steps (one rewriting pass each) and of the string "N"
    (remove the empty runs)."""
    P = c.P
    cur = None

    def add(s):
        nonlocal cur, e
        e = rd(P.imp(s)[1][1]["B"])
        cur = s if cur is None else P("eqtrd", cur, s)
    for op in ops:
        if op == "N":
            while True:
                f = _rep0s(cls(e))
                if not f:
                    break
                add(P.cong(c.K, e, [rep0(c, f[0], f[1])]))
        else:
            add(P.cong(c.K, e, op))
    return cur, e


def eqnorm(c, e1, ops1, e2, ops2):
    """` ( K -> e1 = e2 ) ` when both have the same normal form."""
    P = c.P
    s1, n1 = to_nf(c, e1, ops1 + ["N"])
    s2, n2 = to_nf(c, e2, ops2 + ["N"])
    if n1 != n2:
        raise Fail(f"eqnorm:\n  {n1}\n  {n2}")
    if s1 is None and s2 is None:
        return c.eq(e1, e2)
    if s2 is None:
        return s1
    if s1 is None:
        return P("eqcomd", s2)
    return P("eqtr4d", s1, s2)


def codes(P, r):
    """The codes of the start and the end of a reach step."""
    x, y = ends(P, r)
    return x.split(" , ( TMDec ` ", 1)[1][:-len(" ) >.")], \
        y.split(" , ( TMDec ` ", 1)[1][:-len(" ) >.")]


def connect(c, r, target, s_ops, rs_ops, e_ops, re_ops, ts, te):
    """Proves ` ( K -> target ) ` for a reach statement ` target ` with the
    start code ` ts ` and end code ` te ` from the reach step ` r ` ."""
    rs, re_ = codes(c.P, r)
    a = eqnorm(c, ts, s_ops, rs, rs_ops)
    b = eqnorm(c, te, e_ops, re_, re_ops)
    return c.P.rwr(r, target, [a, b])


K6 = set(k[:2] for k in CORE)
P = Pf(MCORE.hyps(K6))
DV2 = "( V = ( 2 NCPair R ) \\/ ( V = 0 /\\ B = 0 /\\ R = 0 ) )"
KM = (f"( ( L e. NN0 /\\ R e. NN0 /\\ V e. NN0 ) /\\ ( A e. NN0 /\\ B e. NN0 )"
      f" /\\ {DV2} )")
TSM = PR("L", REP("1", "A", PR("2", REP("1", "B", "V"))))
TEM = LV("L", REP("1", "B", PR("2", REP("1", "A", PR("2", "R")))))
GM = REACH("D", CF("1", TSM), CF("; 1 0", TEM))


def loop(d, N, A, B):
    return d.P.app("tmopswlem2", d.nn("L"), d.nn("R"), d.nn(N), d.nn(A),
                   d.nn(B), h=hl(K1))


def end1(d, N, B, V, disj):
    return d.P.app("tmopswlem3", d.nn("L"), d.nn("R"), d.nn(N), d.nn(B),
                   d.nn(V), disj, h=hl(K3))


def end2(d, N, A, V, disj):
    return d.P.app("tmopswlem4", d.nn("L"), d.nn("R"), d.nn(N), d.nn(A),
                   d.nn(V), disj, h=hl(K4))


def fin(d, N, B, C):
    return d.P.app("tmopswlem5", d.nn("L"), d.nn("R"), d.nn(N), d.nn(B),
                   d.nn(C), h=hl(K5))


def _Ia(d):
    P = d.P
    BA = "( B - A )"
    submnn(d, "A", "B")
    lp = loop(d, "A", "0", BA)
    lp = P.rw(lp, [rep0(d, "1", PR("2", REP("1", BA, W3("A"))))])
    r = chain(P, lp, end1(d, "A", BA, W3("A"), disjl(d, W3("A"), "A", "R")),
              fin(d, "A", BA, "0"))
    vq = d.h("V = ( 2 NCPair R )")
    pn = P("pncan3d", d.cc("A"), d.cc("B"))
    X = PR("2", REP("1", "A", PR("2", "R")))
    return connect(d, r, GM, [[vq]], [[P("addridd", d.cc("A")), pn]],
                   [], ["N", [repadd(d, "1", "A", BA, X)], [pn]], TSM, TEM)


def _Ib(d):
    P = d.P
    lt = P("mpbird", d.h("-. A <_ B"), P("ltnled", d.re("B"), d.re("A")))
    le = P("mpbid", lt, P.app("nn0ltp1le", d.nn("B"), d.nn("A"),
                              f="( B < A <-> ( B + 1 ) <_ A )"))
    a = "( A - ( B + 1 ) )"
    d.nns[a] = P("mpbid", le, P.app("nn0sub", d.nn("( B + 1 )"), d.nn("A"),
                                    f=f"( ( B + 1 ) <_ A <-> {a} e. NN0 )"))
    a1 = f"( {a} + 1 )"
    e1 = P.cong(d.K, a1, [P("eqcomd", P("subsub4d", d.cc("A"), d.cc("B"),
                                        d.cc("1")))])
    e1 = P("eqtrd", e1, P("npcand", P("subcld", d.cc("A"), d.cc("B")),
                          d.cc("1")))
    eA = P("eqtrd", P.cong(d.K, f"( B + {a1} )", [e1]),
           P("pncan3d", d.cc("B"), d.cc("A")))
    r = chain(P, loop(d, "B", a1, "0"),
              end2(d, "B", a, W3("B"), disjl(d, W3("B"), "B", "R")),
              fin(d, "B", "0", a1))
    vq = d.h("V = ( 2 NCPair R )")
    eA2 = P("eqtrd", P("addcomd", d.cc(a1), d.cc("B")), eA)
    return connect(d, r, GM, [[vq]], [[eA, P("addridd", d.cc("B"))]],
                   [], ["N", [repadd(d, "1", a1, "B", PR("2", "R"))], [eA2]],
                   TSM, TEM)


def disjr(d, N):
    P = d.P
    t = P("3jca", d.h("V = 0"), P("eqidd", f=f"( {d.K} -> {N} = {N} )"),
          d.h("R = 0"))
    return P("olcd", t, f=f"( {d.K} -> {DISJ('V', N, 'R')} )")


def _IIa(d):
    P = d.P
    r = chain(P, end1(d, "0", "0", "V", disjr(d, "0")), fin(d, "0", "0", "0"))
    ab = [d.h("A = 0"), d.h("B = 0")]
    return connect(d, r, GM, [ab], [], [ab], [], TSM, TEM)


def _IIb(d):
    P = d.P
    an = d.h("-. A = 0")
    ne = P("sylibr", an, P("df-ne", f="( A =/= 0 <-> -. A = 0 )"))
    nn = P("sylibr", P("jca", d.nn("A"), ne),
           P("elnnne0", f="( A e. NN <-> ( A e. NN0 /\\ A =/= 0 ) )"))
    a = "( A - 1 )"
    d.nns[a] = P.app("nnm1nn0", nn)
    e1 = P("eqcomd", P("npcand", P("nncnd", nn), P.a1(d.K, "ax-1cn"),
                       f=f"( {d.K} -> ( {a} + 1 ) = A )"))
    a1 = f"( {a} + 1 )"
    r = chain(P, end2(d, "0", a, "V", disjr(d, "0")), fin(d, "0", "0", a1))
    ab = [e1, d.h("B = 0")]
    return connect(d, r, GM, [ab], [], [ab], [], TSM, TEM)


c = Ctx(P, KM)
x1 = Ctx(P, f"( {KM} /\\ V = ( 2 NCPair R ) )").split("A <_ B", _Ia, _Ib)
x2 = Ctx(P, f"( {KM} /\\ ( V = 0 /\\ B = 0 /\\ R = 0 ) )").split(
    "A = 0", _IIa, _IIb)
P("mpjaodan", x1, x2, c.h(DV2))
thm("tmopswlem6",
    "Lemma for ~ tmopswap :  the core of the machine exchanges the block of "
    "` A ` at the head and the next block, of ` B ` , which may also be "
    "missing (a blank cell, when ` V = 0 ` ).  It pairs off the ones of the "
    "two blocks from the outside in with ~ tmopswlem2 , moves the 2 between "
    "the blocks with ~ tmopswlem3 or ~ tmopswlem4 , and ends on the cell "
    "left of the blocks with ~ tmopswlem5 .  The cells ` L ` to the left "
    "are arbitrary.",
    f"( {KM} -> {GM} )", P)


# Stacks whose entries are all zero.

P = Pf()
KZ0 = f"( C e. NN0 /\\ {ZR('C', '0', 'j')} )"
c = Ctx(P, KZ0)
r0 = P("eqeq2d", P("ncnthz", f="( j e. NN0 -> ( 0 NCNth j ) = 0 )"),
       f="( j e. NN0 -> ( ( C NCNth j ) = ( 0 NCNth j ) <-> ( C NCNth j ) = 0 "
       ") )")
r0 = P("ralimia", P("biimprd", r0))
rq = P("raleqi", P("nn0uz"), f=f"( A. j e. NN0 ( C NCNth j ) = 0 <-> "
       f"{ZR('C', '0', 'j')} )")
zall = P("syl", P("sylibr", c.h(ZR("C", "0", "j")), rq), r0)
P("mpbird", zall, P.app("ncntheq", c.nn("C"), c.nn("0"),
                        f="( C = 0 <-> A. j e. NN0 ( C NCNth j ) = ( 0 NCNth "
                        "j ) )"))
thm("tmopswstkz0",
    "A stack whose entries are all zero is the stack ` 0 ` .",
    f"( {KZ0} -> C = 0 )", P)

P = Pf()
s = P("rgen", P("ncnthz", f="( j e. NN0 -> ( 0 NCNth j ) = 0 )"),
      f="A. j e. NN0 ( 0 NCNth j ) = 0")
P("mpbi", s, P("raleqi", P("nn0uz"), f=f"( A. j e. NN0 ( 0 NCNth j ) = 0 <-> "
               f"{ZR('0', '0', 'j')} )"))
thm("tmopswz00", "The entries of the stack ` 0 ` are zero.", ZR("0", "0", "j"),
    P)


def stkz0(c, C, zs):
    """From ` ( K -> ZR ( C , 0 ) ) ` get ` ( K -> C = 0 ) ` ."""
    return c.P.app("tmopswstkz0", c.nn(C), zs, f=f"{C} = 0")


def z00(c):
    return c.P.a1(c.K, "tmopswz00", f=ZR("0", "0", "j"))


def sqcons(c, a, rest, M):
    """` ( K -> SQ ( a NCPair rest , M + 1 ) = ( a TMBlk SQ ( rest , M ) ) ) ` ."""
    P = c.P
    s = P.app("tmstksq", c.nn(PR(a, rest)), c.nn(M))
    return P.rw(s, list(pairfacts(c, a, rest)))


def sq0(c, C):
    return c.P.a1(c.K, "tmstkseq0", f=f"{SQJ(C, '0', '0')} = 0")


def exintro(c, G, av, bv, bs):
    """` ( K -> EX ) ` from ` bs ` proving ` BODY ` with ` a ` , ` b ` ."""
    P = c.P
    tmpl = BODY(W1, "D", G, "x", "j", "a", "b")
    h1 = P.cong(f"a = {av}", tmpl, [P("id", f=f"( a = {av} -> a = {av} )")])
    t2 = BODY(W1, "D", G, "x", "j", av, "b")
    h2 = P.cong(f"b = {bv}", t2, [P("id", f=f"( b = {bv} -> b = {bv} )")])
    ev = P("rspc2ev", h1, h2, f=f"( ( {av} e. NN0 /\\ {bv} e. NN0 /\\ "
           f"{BODY(W1, 'D', G, 'x', 'j', av, bv)} ) -> "
           f"{EX(W1, 'D', G, 'x', **ALT)} )")
    return P("syl3anc", c.nn(av), c.nn(bv), bs, ev)


def ahproof2(P, G, body):
    """Proves ` AH ( D , G ) ` from ` body ( c ) ` proving ` EX ` ."""
    c = Ctx(P, KX)
    c.nns["x"] = c.h("x e. NN0")
    c.nns["w"] = c.h("w e. NN0")
    return P("rgen2", P("ex", body(c)), f=AH("D", G))


def wpos(d, w="w"):
    """Under ` -. w = 0 ` :  ` ( w - 1 ) e. NN0 ` and
    ` ( ( w - 1 ) + 1 ) = w ` ."""
    P = d.P
    an = d.h(f"-. {w} = 0")
    ne = P("sylibr", an, P("df-ne", f=f"( {w} =/= 0 <-> -. {w} = 0 )"))
    nn = P("sylibr", P("jca", d.nn(w), ne),
           P("elnnne0", f=f"( {w} e. NN <-> ( {w} e. NN0 /\\ {w} =/= 0 ) )"))
    u = f"( {w} - 1 )"
    d.nns[u] = P.app("nnm1nn0", nn)
    return u, P("npcand", P("nncnd", nn), P.a1(d.K, "ax-1cn"),
                f=f"( {d.K} -> ( {u} + 1 ) = {w} )")


# SWAP.

MSWAP = machine("tmopswaptm", TSWAP, 11,
                "The machine for SWAP is a Turing machine.")
KSR = {(0, 1), (0, 2), (10, 0)} | K6
P = Pf(MS.hyps(KSR))
KSW = f"( ( A e. NN0 /\\ B e. NN0 /\\ V e. NN0 ) /\\ R e. NN0 /\\ {DV2} )"
c = Ctx(P, KSW)
XB = REP("1", "B", "V")
SS = CF("0", PR("0", BLK("A", XB)))
ES = CF("; 1 1", PR("0", BLK("B", BLK("A", "R"))))
st = P.app("tmopswblkst0", c.nn("0"), c.nn("A"), c.nn(XB),
           h=["tm", P("0nn0"), "d01", "f01", "d02", "f02"])
r = reach1(P, st)
bv = blkval(c, "A", XB)
r = P.rw(r, [bv])
m = P.app("tmopswlem6", c.nn("0"), c.nn("R"), c.nn("V"), c.nn("A"),
          c.nn("B"), c.h(DV2), h=hl(K6))
r = P.rw(rtr(P, r, m), n0s(c))
Z = REP("1", "B", PR("2", REP("1", "A", PR("2", "R"))))
r = rstep(P, r, MS.step(c, 10, 0, "0", Z))
r = P.rw(r, [p00(c)])
e2 = P("eqtrd", blkval(c, "B", BLK("A", "R")),
       P.cong(c.K, REP("1", "B", PR("2", BLK("A", "R"))),
              [blkval(c, "A", "R")]))
P.rwr(r, REACH("D", SS, ES), [bv, e2])
thm("tmopswaplem1",
    "Lemma for ~ tmopswap :  the run of the machine on the tape with the "
    "block of ` A ` and the block of ` B ` , or a blank cell when ` V = 0 ` "
    "and ` B = 0 ` .  It switches to state 1 and runs the core "
    "~ tmopswlem6 , steps right and halts.",
    f"( {KSW} -> {REACH('D', SS, ES)} )", P)

GSWAP = ("( c e. NN0 |-> ( ( NC1st ` ( NC2nd ` c ) ) NCPair ( ( NC1st ` c ) "
         "NCPair ( NC2nd ` ( NC2nd ` c ) ) ) ) )")
BSWAP = ("( ( NC1st ` ( NC2nd ` c ) ) NCPair ( ( NC1st ` c ) NCPair "
         "( NC2nd ` ( NC2nd ` c ) ) ) )")
Y2 = N2(X2)
BX2 = N1(X2)


def _swap(c):
    P = c.P

    def zero(d):
        P = d.P
        w0 = d.h("w = 0")
        tin = stksuc(d, "x", "w")
        e = P("eqtrd", P.cong(d.K, SQ(X2, "w"), [w0]), sq0(d, X2))
        tin = P("eqtrd", tin, d.calc(rd(P.imp(tin)[1][1]["B"]), [e]))
        x2z = stkz0(d, X2, P.rw(stkz2nd(d), [w0]))
        t = P("eqidd", f=f"( {d.K} -> 0 = 0 )")
        dj = P("olcd", P("3jca", t, t, t), f=f"( {d.K} -> ( 0 = ( 2 NCPair 0 "
               ") \\/ ( 0 = 0 /\\ 0 = 0 /\\ 0 = 0 ) ) )")
        run = P.app("tmopswaplem1", d.nn(AX), d.nn("0"), d.nn("0"),
                    d.nn("0"), dj, h=[n for n, _ in MS.hyps(KSR)])
        run = P.rw(run, [rep0(d, "1", "0")])
        val = PR("0", PR(AX, "0"))
        geq = P.rw(P.rw(fvmptx(d, GSWAP, BSWAP), [x2z]), n0s(d))
        M = "( 0 + 1 )"
        bv = f"( {M} + 1 )"
        tout = stksuc(d, val, M)
        f1, f2 = pairfacts(d, "0", PR(AX, "0"))
        tout = P.rw(tout, [f1, f2])
        tout = P.rw(tout, [sqcons(d, AX, "0", "0")])
        tout = P.rw(tout, [sq0(d, "0")])
        code = PR("0", BLK("0", BLK(AX, "0")))
        hz = MS.haltdm(d, code)
        z = zcons(d, "0", PR(AX, "0"), M, zcons(d, AX, "0", "0", z00(d)))
        bs = finish_body(d, GSWAP, geq, val, "; 1 1", bv, tin, run, tout, hz,
                         z)
        return exintro(d, GSWAP, "; 1 1", bv, bs)

    def pos(d):
        P = d.P
        u, eu = wpos(d)
        tin = stksuc(d, "x", "w")
        sqx = P.rw(P.app("tmstksq", d.nn(X2), d.nn(u)), [eu])
        R1 = SQ(Y2, u)
        bvB = blkval(d, BX2, R1)
        tin = P("eqtrd", tin, d.calc(rd(P.imp(tin)[1][1]["B"]), [sqx, bvB]))
        V = PR("2", R1)
        dj = P("orcd", P("eqidd", f=f"( {d.K} -> {V} = {V} )"),
               f=f"( {d.K} -> ( {V} = ( 2 NCPair {R1} ) \\/ ( {V} = 0 /\\ "
               f"{BX2} = 0 /\\ {R1} = 0 ) ) )")
        run = P.app("tmopswaplem1", d.nn(AX), d.nn(BX2), d.nn(V), d.nn(R1),
                    dj, h=[n for n, _ in MS.hyps(KSR)])
        val = PR(BX2, PR(AX, Y2))
        geq = fvmptx(d, GSWAP, BSWAP)
        tout = stksuc(d, val, "w")
        f1, f2 = pairfacts(d, BX2, PR(AX, Y2))
        tout = P.rw(tout, [f1, f2])
        tout = P.rw(tout, [P.rw(sqcons(d, AX, Y2, u), [eu])])
        code = PR("0", BLK(BX2, BLK(AX, R1)))
        hz = MS.haltdm(d, code)
        z1 = P.rw(stkz2nd(d), [P("eqcomd", eu)])
        z2 = P("mpd", z1, P.app("tmstkz2nd", d.nn(X2), d.nn(u)))
        z3 = P.rw(zcons(d, AX, Y2, u, z2), [eu])
        z = zcons(d, BX2, PR(AX, Y2), "w", z3)
        bs = finish_body(d, GSWAP, geq, val, "; 1 1", W1, tin, run, tout, hz,
                         z)
        return exintro(d, GSWAP, "; 1 1", W1, bs)

    return c.split("w = 0", zero, pos)


P = Pf(MS.hyps())
ahproof2(P, GSWAP, _swap)
thm("tmopswaplem2",
    "Lemma for ~ tmopswap :  a machine with these transitions carries out "
    "SWAP on stacks with at least one entry written.  When only the top "
    "entry is written, the second entry is zero and the machine writes "
    "its block in the blank cell after the top block.",
    AH("D", GSWAP), P)
opf("tmopswapf", GSWAP, BSWAP, "The function SWAP of ~ df-stkrec maps "
    "stacks to stacks.")
final("tmopswap", MSWAP, MS, "tmopswaplem2", GSWAP, lambda P: P("tmopswapf"),
      "There is a Turing machine that carries out the operation SWAP of "
      "stack programs, see ~ df-stkrec :  it exchanges the blocks of the "
      "two top entries.  The machine is the one of ~ tmopswaptm , and its "
      "core is described in ~ tmopswlem6 .")


# SW23:  exchange the second and third entries.  The machine walks over the
# top block, marks its 2 with a 4, runs the core and walks back.

def blkexp(c, items, r):
    """` ( K -> ( a1 TMBlk ( a2 TMBlk ... r ) ) = REP ( 1 , a1 , ( 2
    NCPair ... ) ) ) ` ."""
    P = c.P
    a = items[0]
    if len(items) == 1:
        return blkval(c, a, r)
    inner = blkexp(c, items[1:], r)
    x = rd(P.imp(inner)[1][1]["B"])
    s = P.cong(c.K, BLK(a, nest(items[1:], r)), [inner])
    return P("eqtrd", s, blkval(c, a, x))


def nest(items, r):
    for a in reversed(items):
        r = BLK(a, r)
    return r


def rwfix(P, s, eqs):
    """Rewrites with ` eqs ` as long as something changes."""
    while True:
        try:
            s = P.rw(s, eqs)
        except Fail:
            return s


MSW23 = machine("tmopsw23tm", TSW23, 12,
                "The machine for SW23 (exchange of the second and third "
                "entries) is a Turing machine.")
K23 = {(0, 1), (0, 2), (10, 4), (11, 1), (11, 0)} | K6
DVC = "( V = ( 2 NCPair R ) \\/ ( V = 0 /\\ C = 0 /\\ R = 0 ) )"
P = Pf(M23.hyps(K23))
KT = (f"( ( A e. NN0 /\\ B e. NN0 /\\ C e. NN0 ) /\\ ( V e. NN0 /\\ R e. NN0 )"
      f" /\\ {DVC} )")
c = Ctx(P, KT)
XC = REP("1", "C", "V")
Y = BLK("B", XC)
K0 = REP("1", "A", "0")
S23 = CF("0", PR("0", nest(["A", "B"], XC)))
E23 = CF("; 1 2", PR("0", nest(["A", "C", "B"], "R")))
r = walkr(c, 0, 1, "0", PR("2", Y), "A")
r = rstep(P, r, M23.step(c, 0, 2, K0, Y))
r = P.rw(r, [blkval(c, "B", XC)])
m = P.app("tmopswlem6", c.nn(PR("4", K0)), c.nn("R"), c.nn("V"), c.nn("B"),
          c.nn("C"), c.h(DVC), h=hl(K6))
r = rtr(P, r, m)
f1, f2 = pairfacts(c, "4", K0)
r = P.rw(r, [f1, f2])
Z = REP("1", "C", PR("2", REP("1", "B", PR("2", "R"))))
r = rstep(P, r, M23.step(c, 10, 4, K0, Z))
r = rtr(P, r, walkl(c, 11, 1, 1, "0", PR("2", Z), "A"))
r = P.rw(r, n0s(c))
r = rstep(P, r, M23.step(c, 11, 0, "0", REP("1", "A", PR("2", Z))))
r = P.rw(r, [p00(c)])
P.rwr(r, REACH("D", S23, E23), [blkexp(c, ["A", "B"], XC),
                                 blkexp(c, ["A", "C", "B"], "R")])
thm("tmopsw23lem1",
    "Lemma for ~ tmopswap23 :  the run of the machine on the tape with the "
    "blocks of ` A ` , ` B ` and ` C ` , where the last may be missing (a "
    "blank cell, when ` V = 0 ` ).  The machine walks over the first block, "
    "writes a 4 over its 2, runs the core ~ tmopswlem6 on the next two "
    "blocks, writes the 2 back and walks to the start.",
    f"( {KT} -> {REACH('D', S23, E23)} )", P)

K230 = {(0, 1), (0, 2), (1, 0), (10, 4), (11, 1), (11, 0)}
P = Pf(M23.hyps(K230))
c = Ctx(P, "A e. NN0")
S0_ = CF("0", PR("0", BLK("A", "0")))
E0_ = CF("; 1 2", PR("0", BLK("A", "0")))
r = walkr(c, 0, 1, "0", PR("2", "0"), "A")
r = rstep(P, r, M23.step(c, 0, 2, K0, "0"))
st = P.rw(M23.step(c, 1, 0, PR("4", K0), "0"), [p00(c)])
r = rstep(P, r, st)
f1, f2 = pairfacts(c, "4", K0)
r = P.rw(r, [f1, f2])
r = rstep(P, r, M23.step(c, 10, 4, K0, "0"))
r = rtr(P, r, walkl(c, 11, 1, 1, "0", PR("2", "0"), "A"))
r = P.rw(r, n0s(c))
r = rstep(P, r, M23.step(c, 11, 0, "0", REP("1", "A", PR("2", "0"))))
r = P.rw(r, [p00(c)])
P.rwr(r, REACH("D", S0_, E0_), [blkval(c, "A", "0")])
thm("tmopsw23lem0",
    "Lemma for ~ tmopswap23 :  the run of the machine on the tape with "
    "only the top block written.  The machine walks over the block, finds "
    "a blank cell, and walks back.",
    f"( A e. NN0 -> {REACH('D', S0_, E0_)} )", P)

G23 = ("( c e. NN0 |-> ( ( NC1st ` c ) NCPair ( ( NC1st ` ( NC2nd ` ( NC2nd "
       "` c ) ) ) NCPair ( ( NC1st ` ( NC2nd ` c ) ) NCPair ( NC2nd ` ( NC2nd "
       "` ( NC2nd ` c ) ) ) ) ) ) )")
B23 = ("( ( NC1st ` c ) NCPair ( ( NC1st ` ( NC2nd ` ( NC2nd ` c ) ) ) NCPair "
       "( ( NC1st ` ( NC2nd ` c ) ) NCPair ( NC2nd ` ( NC2nd ` ( NC2nd ` c ) "
       ") ) ) ) )")
CY = N1(Y2)
Y3 = N2(Y2)
H23 = [n for n, _ in M23.hyps(K23)]


def wpos2(d, w, ne0):
    """` ( w - 1 ) e. NN0 ` and ` ( ( w - 1 ) + 1 ) = w ` from the step
    ` ne0 ` : ` ( K -> -. w = 0 ) ` ."""
    P = d.P
    ne = P("sylibr", ne0, P("df-ne", f=f"( {w} =/= 0 <-> -. {w} = 0 )"))
    nn = P("sylibr", P("jca", d.nn(w), ne),
           P("elnnne0", f=f"( {w} e. NN <-> ( {w} e. NN0 /\\ {w} =/= 0 ) )"))
    u = f"( {w} - 1 )"
    d.nns[u] = P.app("nnm1nn0", nn)
    return u, P("npcand", P("nncnd", nn), P.a1(d.K, "ax-1cn"),
                f=f"( {d.K} -> ( {u} + 1 ) = {w} )")


def dj0(d):
    P = d.P
    t = P("eqidd", f=f"( {d.K} -> 0 = 0 )")
    return P("olcd", P("3jca", t, t, t), f=f"( {d.K} -> ( 0 = ( 2 NCPair 0 "
             ") \\/ ( 0 = 0 /\\ 0 = 0 /\\ 0 = 0 ) ) )")


def _sw23(c):
    P = c.P

    def zero(d):
        P = d.P
        w0 = d.h("w = 0")
        tin = stksuc(d, "x", "w")
        e = P("eqtrd", P.cong(d.K, SQ(X2, "w"), [w0]), sq0(d, X2))
        tin = P("eqtrd", tin, d.calc(rd(P.imp(tin)[1][1]["B"]), [e]))
        x2z = stkz0(d, X2, P.rw(stkz2nd(d), [w0]))
        run = P.app("tmopsw23lem0", d.nn(AX),
                    h=[n for n, _ in M23.hyps(K230)])
        val = PR(AX, "0")
        geq = rwfix(P, P.rw(fvmptx(d, G23, B23), [x2z]), n0s(d) + [p00(d)])
        tout = stksuc(d, val, "0")
        f1, f2 = pairfacts(d, AX, "0")
        tout = P.rw(P.rw(tout, [f1, f2]), [sq0(d, "0")])
        hz = M23.haltdm(d, PR("0", BLK(AX, "0")))
        z = zcons(d, AX, "0", "0", z00(d))
        bs = finish_body(d, G23, geq, val, "; 1 2", "( 0 + 1 )", tin, run,
                         tout, hz, z)
        return exintro(d, G23, "; 1 2", "( 0 + 1 )", bs)

    def one(d):
        P = d.P
        ew = P("eqtr4d", d.h("w = 1"), P.a1(d.K, "0p1e1"))
        tin = stksuc(d, "x", "w")
        e = d.calc(SQ(X2, "w"), [[ew], [P.app("tmstksq", d.nn(X2), d.nn("0"))],
                                 [sq0(d, Y2)]])
        tin = P("eqtrd", tin, d.calc(rd(P.imp(tin)[1][1]["B"]), [e]))
        z1 = P.rw(stkz2nd(d), [ew])
        y2z = stkz0(d, Y2, P("mpd", z1, P.app("tmstkz2nd", d.nn(X2),
                                              d.nn("0"))))
        run = P.app("tmopsw23lem1", d.nn(AX), d.nn(BX2), d.nn("0"),
                    d.nn("0"), d.nn("0"), dj0(d), h=H23)
        run = P.rw(run, [rep0(d, "1", "0")])
        val = PR(AX, PR("0", PR(BX2, "0")))
        geq = P.rw(P.rw(fvmptx(d, G23, B23), [y2z]), n0s(d))
        M1 = "( 0 + 1 )"
        M2 = f"( {M1} + 1 )"
        tout = stksuc(d, val, M2)
        f1, f2 = pairfacts(d, AX, PR("0", PR(BX2, "0")))
        tout = P.rw(tout, [f1, f2])
        tout = P.rw(tout, [sqcons(d, "0", PR(BX2, "0"), M1)])
        tout = P.rw(tout, [sqcons(d, BX2, "0", "0")])
        tout = P.rw(tout, [sq0(d, "0")])
        hz = M23.haltdm(d, PR("0", nest([AX, "0", BX2], "0")))
        z = zcons(d, BX2, "0", "0", z00(d))
        z = zcons(d, "0", PR(BX2, "0"), M1, z)
        z = zcons(d, AX, PR("0", PR(BX2, "0")), M2, z)
        bv = f"( {M2} + 1 )"
        bs = finish_body(d, G23, geq, val, "; 1 2", bv, tin, run, tout, hz,
                         z)
        return exintro(d, G23, "; 1 2", bv, bs)

    def two(d):
        P = d.P
        u, eu = wpos2(d, "w", d.h("-. w = 0"))
        sub = P("subeq0ad", d.cc("w"), d.cc("1"),
                f=f"( {d.K} -> ( {u} = 0 <-> w = 1 ) )")
        v, ev = wpos2(d, u, P("mtbird", d.h("-. w = 1"), sub))
        tin = stksuc(d, "x", "w")
        sqx = P.rw(P.app("tmstksq", d.nn(X2), d.nn(u)), [eu])
        sqy = P.rw(P.app("tmstksq", d.nn(Y2), d.nn(v)), [ev])
        R2 = SQ(Y3, v)
        bvC = blkval(d, CY, R2)
        tin = P("eqtrd", tin, d.calc(rd(P.imp(tin)[1][1]["B"]),
                                     [sqx, sqy, bvC]))
        V = PR("2", R2)
        dj = P("orcd", P("eqidd", f=f"( {d.K} -> {V} = {V} )"),
               f=f"( {d.K} -> ( {V} = ( 2 NCPair {R2} ) \\/ ( {V} = 0 /\\ "
               f"{CY} = 0 /\\ {R2} = 0 ) ) )")
        run = P.app("tmopsw23lem1", d.nn(AX), d.nn(BX2), d.nn(CY), d.nn(V),
                    d.nn(R2), dj, h=H23)
        val = PR(AX, PR(CY, PR(BX2, Y3)))
        geq = fvmptx(d, G23, B23)
        tout = stksuc(d, val, "w")
        f1, f2 = pairfacts(d, AX, PR(CY, PR(BX2, Y3)))
        tout = P.rw(tout, [f1, f2])
        tout = P.rw(tout, [P.rw(sqcons(d, CY, PR(BX2, Y3), u), [eu])])
        tout = P.rw(tout, [P.rw(sqcons(d, BX2, Y3, v), [ev])])
        hz = M23.haltdm(d, PR("0", nest([AX, CY, BX2], R2)))
        z1 = P.rw(stkz2nd(d), [P("eqcomd", eu)])
        z2 = P("mpd", z1, P.app("tmstkz2nd", d.nn(X2), d.nn(u)))
        z2 = P.rw(z2, [P("eqcomd", ev)])
        z3 = P("mpd", z2, P.app("tmstkz2nd", d.nn(Y2), d.nn(v)))
        z = P.rw(zcons(d, BX2, Y3, v, z3), [ev])
        z = P.rw(zcons(d, CY, PR(BX2, Y3), u, z), [eu])
        z = zcons(d, AX, PR(CY, PR(BX2, Y3)), "w", z)
        bs = finish_body(d, G23, geq, val, "; 1 2", W1, tin, run, tout, hz,
                         z)
        return exintro(d, G23, "; 1 2", W1, bs)

    return c.split("w = 0", zero, lambda d: d.split("w = 1", one, two))


P = Pf(M23.hyps())
ahproof2(P, G23, _sw23)
thm("tmopsw23lem2",
    "Lemma for ~ tmopswap23 :  a machine with these transitions exchanges "
    "the second and third entries of stacks with at least one entry "
    "written.",
    AH("D", G23), P)
opf("tmopsw23f", G23, B23, "The exchange of the second and third entries "
    "maps stacks to stacks.")
final("tmopswap23", MSW23, M23, "tmopsw23lem2", G23,
      lambda P: P("tmopsw23f"),
      "There is a Turing machine that exchanges the second and third "
      "entries of a stack.  With ~ tmopswap this gives the operation ROT3 "
      "of ~ df-stkrec , see ~ tmoprot3co .  The machine is the one of "
      "~ tmopsw23tm , which runs the core of the machine for SWAP after the "
      "top block.")


# ROT3 is SWAP after SW23.

GROT = ("( c e. NN0 |-> ( ( NC1st ` ( NC2nd ` ( NC2nd ` c ) ) ) NCPair ( ( "
        "NC1st ` c ) NCPair ( ( NC1st ` ( NC2nd ` c ) ) NCPair ( NC2nd ` ( "
        "NC2nd ` ( NC2nd ` c ) ) ) ) ) ) )")
BROT = GROT[len("( c e. NN0 |-> "):-len(" )")]
P = Pf()
SY = subst(BSWAP, "c", "y")
TT = subst(SY, "y", B23)
c = Ctx(P, "c e. NN0")
c.nns["c"] = P("id", f="( c e. NN0 -> c e. NN0 )")
h1 = P("adantl", c.nn(B23), f=f"( ( T. /\\ c e. NN0 ) -> {B23} e. NN0 )")
h2 = P("a1i", P("eqid", f=f"{G23} = {G23}"), f=f"( T. -> {G23} = {G23} )")
cb = P("cbvmptv", P.cong("c = y", BSWAP, [P("id", f="( c = y -> c = y )")]),
       f=f"{GSWAP} = ( y e. NN0 |-> {SY} )")
h3 = P("a1i", cb, f=f"( T. -> {GSWAP} = ( y e. NN0 |-> {SY} ) )")
h4 = P.cong(f"y = {B23}", SY, [P("id", f=f"( y = {B23} -> y = {B23} )")])
co = P("mptru", P("fmptco", h1, h2, h3, h4,
                  f=f"( T. -> ( {GSWAP} o. {G23} ) = ( c e. NN0 |-> {TT} ) )"))
A_, B_, C_, R_ = N1("c"), N1(N2("c")), N1(N2(N2("c"))), N2(N2(N2("c")))
p1 = pairfacts(c, A_, PR(C_, PR(B_, R_)))
p2 = pairfacts(c, C_, PR(B_, R_))
e = c.calc(TT, [list(p1), list(p2)])
m = P("mpteq2ia", e, f=f"( c e. NN0 |-> {TT} ) = {GROT}")
P("eqtr2i", co, m)
thm("tmoprot3co",
    "The operation ROT3 of ~ df-stkrec , which moves the third entry of a "
    "stack to the top, is SWAP after the exchange of the second and third "
    "entries of ~ tmopswap23 .",
    f"{GROT} = ( {GSWAP} o. {G23} )", P)


# Transition tables (state, symbol) -> (state, write, move), simulated with
# a model of df-tmstep on all stacks with up to 4 entries below 5:
# core (states 1 to 10; 3 marks a paired 1):
#   11:2,3,R 12:6,1,R | 21:2,1,R 22:3,2,R | 31:3,1,R 33:4,3,L 32:4,2,L
#   30:4,2,L | 41:5,3,L 42:8,1,L | 51:5,1,L 52:5,2,L 53:1,3,R |
#   61:6,1,R 63:7,3,L 62:7,2,L 60:7,2,L | 71:9,2,R | 81:8,1,L 83:9,2,R |
#   91:9,1,R 93:9,1,R 92:10,2,L | 10,1:10,1,L 10,2:10,2,L 10,3:10,1,L
# SWAP (halt 11):  00:0,2,0 01:1,1,0 02:1,2,0, the core, 10,0:11,0,R.
# SW23 (halt 12):  00:0,2,0 01:0,1,R 02:1,4,R 10:10,0,L, the core,
#   10,4:11,2,L 11,1:11,1,L 11,0:12,0,R.
