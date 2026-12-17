"""The last inclusion of the Church-Turing equivalence:  every partial
recursive function is Turing computable.  The proof engines are copied from
` agent_ctmswap.py ` (machine proofs on coded tapes, class ` Pf ` ) and
` agent_ctmloop.py ` (proofs under a context, renamed ` LPf ` )."""

import itertools
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from port import Db, anchorEnd  # noqa: E402

AUTHOR = "opus"
ANCHOR = "tmoprot3co"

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
    "crab": ["rabbidv"],
    "ccnv": ["cnveqd"],
    "cima": ["imaeq1d", "imaeq2d", "imaeq12d"],
    "cun": ["uneq1d", "uneq2d", "uneq12d"],
    "ccom": ["coeq1d", "coeq2d", "coeq12d"],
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
            try:
                s = self.h(f"{e} e. NN0")
            except Fail:
                par = getattr(self, "parent", None)
                if par is None:
                    raise
                ps = par.nn(e)
                s = P("adantr", ps, f=f"( {self.K} -> {P.cons(ps)} )")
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
        ca = Ctx(self.P, f"( {self.K} /\\ {cond} )")
        ca.parent = self
        a = fa(ca)
        cb = Ctx(self.P, f"( {self.K} /\\ -. {cond} )")
        cb.parent = self
        b = fb(cb)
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



# The contextual engine of agent_ctmloop.py.

def norm(s):
    """Normalizes spacing and strips a leading ` |- ` ."""
    toks = s.replace("&", "/\\").split()
    if toks and toks[0] == "|-":
        toks = toks[1:]
    return " ".join(toks)


class LPf:
    """Collects proof steps and keeps track of the formula of each step."""

    def __init__(self, ctx=None, hyps=()):
        self.db = DB
        self.done = {}
        self.steps = []
        self.hyps = [(n, norm(h)) for n, h in hyps]
        for n, h in self.hyps:
            self.done[n] = self.parse(h)
        self.ctx = norm(ctx) if ctx else None
        self.cache = {}
        self.cnt = 0
        self.dv = set()

    def parse(self, f, kind="wff"):
        return self.db.parse(kind, norm(f).split(), self.db.globals)

    def vars(self, tree):
        """Returns the variables occurring in a syntax tree."""
        label, kids = tree
        if label not in self.db.asserts:
            return {self.db.varOf[label]}
        out = set()
        for k in kids.values():
            out |= self.vars(k)
        return out

    def fm(self, name):
        """Returns the formula of a step."""
        return " ".join(self.db.render(self.done[name]))

    def fresh(self):
        self.cnt += 1
        return f"s{self.cnt}"

    def s(self, ref, hyps="", f=None, sub=None, name=None):
        """Adds a step:  ` ref ` applied to the named earlier steps, with an
        optional result formula and optional substitutions for variables
        of ` ref ` ."""
        db = self.db
        refs = hyps.split() if isinstance(hyps, str) else list(hyps)
        if ref not in db.asserts:
            raise ValueError(f"unknown label {ref}")
        ahyps, stmt = db.asserts[ref]
        amap = {h[2][1]: (h[1], h[2][0]) for h in ahyps if h[0] == "f"}
        ehyps = [h for h in ahyps if h[0] == "e"]
        if len(ehyps) != len(refs):
            raise ValueError(f"{ref} needs {len(ehyps)} hyps, got {refs}")
        bind = {}
        for v, e in (sub or {}).items():
            bind[v] = db.parse(amap[v][1], norm(e).split(), db.globals)
        for h, r in zip(ehyps, refs):
            pat = db.parse("wff", h[2][1:], amap)
            if r not in self.done:
                raise ValueError(f"{ref}: no step {r}")
            if not db.match(pat, self.done[r], bind):
                raise ValueError(
                    f"{ref} hyp {h[1]} `{' '.join(h[2])}` does not match "
                    f"{r} `{self.fm(r)}`")
        pat = db.parse("wff", stmt[1:], amap)
        if f:
            want = self.parse(f)
            if not db.match(pat, want, bind):
                raise ValueError(f"{ref} `{' '.join(stmt)}` does not match "
                                 f"`{norm(f)}`")
        for v in amap:
            if v not in bind and amap[v][1] == "setvar":
                bind[v] = db.parse("setvar", [v], db.globals)
        missing = [v for v in amap if v not in bind]
        if missing:
            raise ValueError(f"{ref}: unbound {missing}")
        tree = db.instantiate(pat, bind)
        name = name or self.fresh()
        self.done[name] = tree
        self.steps.append((name, ref, " ".join(refs), "|- " + self.fm(name)))
        for g in DV.get(ref, ()):
            for i1, v1 in enumerate(g):
                for v2 in g[i1 + 1:]:
                    if v1 not in bind or v2 not in bind:
                        continue
                    for a in self.vars(bind[v1]):
                        for b in self.vars(bind[v2]):
                            if a == b:
                                raise ValueError(
                                    f"{ref}: $d {v1} {v2} violated by {a}")
                            self.dv.add(tuple(sorted((a, b))))
        return name

    def a(self, ref, facts=(), sub=None, name=None):
        """Applies a closed theorem ` ( ( a1 /\\ a2 ) -> c ) ` to facts
        ` ( ctx -> a1 ) ` , ` ( ctx -> a2 ) ` , giving ` ( ctx -> c ) ` .
        With no facts, the theorem (an implication or not) is put under
        the context with ` a1i ` ."""
        db = self.db
        facts = facts.split() if isinstance(facts, str) else list(facts)
        if self.ctx:
            facts = [self.lift(fn) for fn in facts]
        ahyps, stmt = db.asserts[ref]
        amap = {h[2][1]: (h[1], h[2][0]) for h in ahyps if h[0] == "f"}
        if any(h[0] == "e" for h in ahyps):
            raise ValueError(f"{ref} has hypotheses")
        pat = db.parse("wff", stmt[1:], amap)
        bind = {}
        for v, e in (sub or {}).items():
            bind[v] = db.parse(amap[v][1], norm(e).split(), db.globals)
        n = len(facts)
        if n:
            if pat[0] != "wi":
                raise ValueError(f"{ref} is not an implication")
            ant = pat[1]["ph"]
            if n == 1:
                ants = [ant]
            elif n == 2:
                if ant[0] != "wa":
                    raise ValueError(f"{ref}: antecedent not /\\")
                ants = [ant[1]["ph"], ant[1]["ps"]]
            elif n == 3:
                if ant[0] != "w3a":
                    raise ValueError(f"{ref}: antecedent not 3/\\")
                ants = [ant[1]["ph"], ant[1]["ps"], ant[1]["ch"]]
            else:
                raise ValueError("too many facts")
            for p, fn in zip(ants, facts):
                t = self.done[fn]
                if t[0] != "wi":
                    raise ValueError(f"fact {fn} is not an implication")
                if not db.match(p, t[1]["ps"], bind):
                    raise ValueError(
                        f"{ref}: `{' '.join(db.render(p))}` does not match "
                        f"{fn} `{self.fm(fn)}`")
        for v in amap:
            if v not in bind and amap[v][1] == "setvar":
                bind[v] = db.parse("setvar", [v], db.globals)
        missing = [v for v in amap if v not in bind]
        if missing:
            raise ValueError(f"{ref}: unbound {missing}")
        inst = " ".join(db.render(db.instantiate(pat, bind)))
        t = self.s(ref, "", inst)
        if n == 0:
            if self.ctx is None:
                return t
            return self.s("a1i", t, f"( {self.ctx} -> {inst} )", name=name)
        con = " ".join(db.render(db.instantiate(pat[1]["ps"], bind)))
        rule = {1: "syl", 2: "syl2anc", 3: "syl3anc"}[n]
        return self.s(rule, facts + [t], name=name)

    def h(self, target, ctx=None):
        """Proves ` ( ctx -> target ) ` where ` target ` is a conjunct
        (at any depth) of the context."""
        ctx = norm(ctx) if ctx else self.ctx
        target = norm(target)
        key = (ctx, target)
        if key in self.cache:
            return self.cache[key]
        db = self.db
        ct = self.parse(ctx)
        tt = self.parse(target)
        path = self._path(ct, tt)
        if path is None and tt[0] in ("wa", "w3a"):
            parts = [" ".join(db.render(tt[1][k]))
                     for k in ("ph", "ps", "ch") if k in tt[1]]
            names = [self.h(x, ctx) for x in parts]
            r = self.s("jca" if len(names) == 2 else "3jca", names)
            self.cache[key] = r
            return r
        if path is None:
            raise ValueError(f"{target} not in context {ctx}")
        if not path:
            r = self.s("id", "", f"( {ctx} -> {ctx} )")
            self.cache[key] = r
            return r
        cur = None
        node = ct
        for lab, kid in path:
            child = node[1][kid]
            pf = " ".join(db.render(node))
            cf = " ".join(db.render(child))
            rule = {("wa", "ph"): "simpl", ("wa", "ps"): "simpr",
                    ("w3a", "ph"): "simp1", ("w3a", "ps"): "simp2",
                    ("w3a", "ch"): "simp3"}[(lab, kid)]
            st = self.s(rule, "", f"( {pf} -> {cf} )")
            cur = st if cur is None else self.s("syl", [cur, st])
            node = child
        self.cache[key] = cur
        return cur

    def _path(self, node, target):
        if node == target:
            return []
        if node[0] in ("wa", "w3a"):
            for kid in ("ph", "ps", "ch"):
                if kid in node[1]:
                    p = self._path(node[1][kid], target)
                    if p is not None:
                        return [(node[0], kid)] + p
        return None

    def lift(self, name):
        """Turns ` ( C1 -> x ) ` into ` ( ctx -> x ) ` when ` C1 ` is a
        conjunct of the context."""
        t = self.done[name]
        c1 = " ".join(self.db.render(t[1]["ph"]))
        if c1 == self.ctx:
            return name
        return self.s("syl", [self.h(c1), name])


def lthm(label, text, concl, pf):
    """Packs and registers a theorem proved with ` LPf ` ."""
    concl = norm(concl)
    last = pf.steps[-1]
    if norm(last[3]) != concl:
        raise ValueError(f"{label}: last step `{last[3]}` is not `{concl}`")
    hyps = [(n, "|- " + h) for n, h in pf.hyps]
    t = dict(label=label, lean=None, text=text, hyps=hyps,
             concl="|- " + concl,
             steps=[(s[0], s[1], s[2], s[3]) for s in pf.steps],
             dvlines=dvgroups(pf.dv))
    register(label, hyps, "|- " + concl)
    DV[label] = [list(p) for p in pf.dv]
    ALL.append(t)
    return t


def RT(r):
    return f"( t* ` {r} )"


def OR(r, a, b):
    """` ( a = b \\/ a ( t* ` r ) b ) ` ."""
    return f"( {a} = {b} \\/ {a} {RT(r)} {b} )"

def cases(pf, orf, left, right, rimp=False):
    """Case split on the disjunction proved by step orf:  left and right
    get the proof with the context extended by each disjunct and return
    a step proving the goal.  With rimp, right gets the unchanged context
    and returns a step proving the implication from its disjunct."""
    ctx = pf.ctx
    t = pf.done[orf][1]["ps"]
    a = " ".join(pf.db.render(t[1]["ph"]))
    b = " ".join(pf.db.render(t[1]["ps"]))
    pf.ctx = f"( {ctx} /\\ {a} )"
    l = left(pf)
    if not rimp:
        pf.ctx = f"( {ctx} /\\ {b} )"
        r = right(pf)
        pf.ctx = ctx
        return pf.s("mpjaodan", [l, r, orf])
    pf.ctx = ctx
    l = pf.s("ex", l)
    r = right(pf)
    pf.ctx = ctx
    return pf.s("mpjaod", [l, r, orf])


def exel(pf, var, ps, body):
    """Proves ` ( ctx -> ( E. var ps -> goal ) ) ` from body, which gets
    the context extended by ` ps ` and returns a step proving the goal.
    The context must not contain ` var ` ."""
    ctx = pf.ctx
    pf.ctx = f"( {ctx} /\\ {norm(ps)} )"
    g = body(pf)
    pf.ctx = ctx
    return pf.s("exlimdv", pf.s("ex", g), sub={"x": var})



def eqsub(pf, a, b, body):
    """Proves ` ( a = b -> X(a) = X(b) ) ` or the biconditional, where body
    builds the congruence from the step ` ( a = b -> a = b ) ` ."""
    sv = pf.ctx
    pf.ctx = f"{a} = {b}"
    r = body(pf, pf.h(pf.ctx))
    pf.ctx = sv
    return r


def tokrep(s, m):
    return " ".join(m.get(t, t) for t in s.split())


# A congruence engine:  from equalities of subterms under the context,
# proves the equivalence (or equality) of a formula and the formula with
# the subterms replaced.

RULES = {
    "wn": ("notbid", ["ph"]), "wi": ("imbi12d", ["ph", "ps"]),
    "wa": ("anbi12d", ["ph", "ps"]), "w3a": ("3anbi123d", ["ph", "ps", "ch"]),
    "wo": ("orbi12d", ["ph", "ps"]), "wb": ("bibi12d", ["ph", "ps"]),
    "wcel": ("eleq12d", ["A", "B"]), "wceq": ("eqeq12d", ["A", "B"]),
    "wbr": ("breq123d", ["A", "R", "B"]), "cfv": ("fveq12d", ["F", "A"]),
    "co": ("oveq123d", ["F", "A", "B"]), "cop": ("opeq12d", ["A", "B"]),
    "cdm": ("dmeqd", ["A"]), "crn": ("rneqd", ["A"]),
    "cres": ("reseq12d", ["A", "B"]), "cxp": ("xpeq12d", ["A", "B"]),
    "ccom": ("coeq12d", ["A", "B"]), "csn": ("sneqd", ["A"]),
    "cseq": ("seqeq123d", ["M", ".+", "F"]),
    "cif": ("ifbieq12d", ["ph", "A", "B"]),
    "cun": ("uneq12d", ["A", "B"]), "wne": ("neeq12d", ["A", "B"]),
    "cin": ("ineq12d", ["A", "B"]), "wss": ("sseq12d", ["A", "B"]),
    "cfn": None, "cdif": ("difeq12d", ["A", "B"]),
    "ccnv": ("cnveqd", ["A"]), "cima": ("imaeq12d", ["A", "B"]),
}
BINDERS = {"wral": ["x"], "wrex": ["x"], "wal": ["x"], "wex": ["x"],
           "cmpo": ["x", "y"], "crab": ["x"], "cmpt": ["x"], "copab": ["x", "y"],
           "cab": ["x"]}


def _cong(pf, tree, subs):
    db = pf.db
    if not subs:
        return tree, None
    key = " ".join(db.render(tree))
    if key in subs:
        repl, st = subs[key]
        kind = "wff" if pf.done[st][1]["ps"][0] == "wb" else "class"
        return pf.parse(repl, kind), st
    label, kids = tree
    if label not in db.asserts or label == "cv":
        return tree, None
    kinds = {h[2][1]: h[2][0] for h in db.asserts[label][0] if h[0] == "f"}
    bvars = [db.varOf[kids[b][0]] for b in BINDERS.get(label, [])]
    inner = {k: v for k, v in subs.items()
             if not any(b in k.split() or b in v[0].split() for b in bvars)}
    outer_kids = {"wral": ["A"], "wrex": ["A"], "cmpo": ["A"], "crab": ["A"],
                  "cmpt": ["A"]}.get(label, [])
    new, steps = {}, {}
    for v, kid in kids.items():
        if kinds[v] == "setvar":
            new[v] = kid
            continue
        s = subs if (v in outer_kids or not bvars) else inner
        new[v], steps[v] = _cong(pf, kid, s)
    if all(x is None for x in steps.values()):
        return tree, None
    ntree = (label, new)

    def refl(v):
        if steps.get(v):
            return steps[v]
        t = " ".join(db.render(kids[v]))
        if kinds[v] == "wff":
            return pf.s("biidd", "", f"( {pf.ctx} -> ( {t} <-> {t} ) )")
        return pf.s("eqidd", "", f"( {pf.ctx} -> {t} = {t} )")
    old = " ".join(db.render(tree))
    nw = " ".join(db.render(ntree))
    if db.asserts[label][1][0] == "wff":
        f = f"( {pf.ctx} -> ( {old} <-> {nw} ) )"
    else:
        f = f"( {pf.ctx} -> {old} = {nw} )"
    sub = {}
    if label in ("wral", "wrex"):
        sub = {"x": bvars[0]}
        base = "ral" if label == "wral" else "rex"
        if steps.get("A"):
            rule, order = base + "eqbidv", ["A", "ph"]
        else:
            rule, order = base + "bidv", ["ph"]
    elif label in ("wal", "wex"):
        sub = {"x": bvars[0]}
        rule, order = ("albidv" if label == "wal" else "exbidv"), ["ph"]
    elif label == "cmpo":
        sub = {"x": bvars[0], "y": bvars[1]}
        if steps.get("A") or steps.get("B"):
            rule, order = "mpoeq123dv", ["A", "B", "C"]
        else:
            rule, order = "mpoeq3dv", ["C"]
    elif label == "cmpt":
        sub = {"x": bvars[0]}
        if steps.get("A"):
            rule, order = "mpteq12dv", ["A", "B"]
        else:
            rule, order = "mpteq2dv", ["B"]
    elif label == "copab":
        sub = {"x": bvars[0], "y": bvars[1]}
        rule, order = "opabbidv", ["ph"]
    elif label == "cab":
        sub = {"x": bvars[0]}
        rule, order = "abbidv", ["ph"]
    elif label == "crab":
        sub = {"x": bvars[0]}
        rule, order = "rabeqbidv", ["A", "ph"]
    else:
        rule, order = RULES[label]
    return ntree, pf.s(rule, [refl(v) for v in order], f, sub=sub)


def cong(pf, f, subs, kind="wff"):
    """Proves ` ( ctx -> ( f <-> f' ) ) ` (or ` = ` for classes) where
    ` f' ` is ` f ` with the subterms in subs replaced; subs maps a
    subterm to the pair (replacement, step proving ` ( ctx -> subterm =
    replacement ) ` )."""
    tree = pf.parse(f, kind)
    nt, st = _cong(pf, tree, subs)
    if st is None:
        t = norm(f)
        if kind == "wff":
            return pf.s("biidd", "", f"( {pf.ctx} -> ( {t} <-> {t} ) )")
        return pf.s("eqidd", "", f"( {pf.ctx} -> {t} = {t} )")
    return st


def sbst(pf, var, val, f, kind="wff"):
    """Proves ` ( var = val -> ( f <-> f[val/var] ) ) ` ."""
    sv = pf.ctx
    pf.ctx = f"{var} = {val}"
    h = pf.h(pf.ctx)
    st = cong(pf, f, {var: (norm(val), h)}, kind)
    pf.ctx = sv
    return st


def sub2(pf, v1, a1, v2, a2, f):
    """Proves ` ( ( v1 = a1 /\\ v2 = a2 ) -> ( f <-> f' ) ) ` ."""
    sv = pf.ctx
    pf.ctx = f"( {v1} = {a1} /\\ {v2} = {a2} )"
    st = cong(pf, f, {v1: (norm(a1), pf.h(f"{v1} = {a1}")),
                      v2: (norm(a2), pf.h(f"{v2} = {a2}"))})
    pf.ctx = sv
    return st


def rw(pf, f, eqs, kind="wff"):
    """From steps ` ( ctx -> s = t ) ` rewrites f, returning the step
    ` ( ctx -> ( f <-> f' ) ) ` .  The congruence is proved under the
    equalities alone, so bound variables of the context do not matter."""
    eqs = [pf.lift(e) for e in eqs]
    fs = [" ".join(pf.db.render(pf.done[e][1]["ps"])) for e in eqs]
    sv = pf.ctx
    if len(fs) == 1:
        cc, conj = fs[0], eqs[0]
    elif len(fs) == 2:
        cc, conj = f"( {fs[0]} /\\ {fs[1]} )", pf.s("jca", eqs)
    elif len(fs) == 3:
        cc, conj = f"( {fs[0]} /\\ {fs[1]} /\\ {fs[2]} )", pf.s("3jca", eqs)
    else:
        raise ValueError("too many equalities")
    pf.ctx = cc
    subs = {}
    for e in fs:
        t = pf.parse(e)
        if t[0] == "wceq":
            a, b = t[1]["A"], t[1]["B"]
        else:
            a, b = t[1]["ph"], t[1]["ps"]
        subs[" ".join(pf.db.render(a))] = (" ".join(pf.db.render(b)),
                                            pf.h(e))
    st = cong(pf, f, subs, kind)
    pf.ctx = sv
    return pf.s("syl", [conj, st])


def rwi(pf, fact, target_eqs):
    """From ` ( ctx -> P ) ` and equality steps proves ` ( ctx -> P' ) ` ."""
    p = " ".join(pf.db.render(pf.done[fact][1]["ps"]))
    return pf.s("mpbid", [fact, rw(pf, p, target_eqs)])


def ai(pf, st):
    """Puts a closed step under the context."""
    return pf.s("a1i", st, f"( {pf.ctx} -> {pf.fm(st)} )")


def ral_at(pf, fact, val):
    """From ` ( ctx -> A. x e. A P ) ` and ` ( ctx -> V e. A ) ` proves
    ` ( ctx -> P(V) ) ` ."""
    t = pf.done[pf.lift(fact)][1]["ps"]
    x = pf.db.varOf[t[1]["x"][0]]
    A = " ".join(pf.db.render(t[1]["A"]))
    P = " ".join(pf.db.render(t[1]["ph"]))
    V = " ".join(pf.db.render(pf.done[val][1]["ps"][1]["A"]))
    sv = pf.ctx
    pf.ctx = None
    r = pf.s("rspcv", sbst(pf, x, V, P), sub={"B": A, "x": x})
    pf.ctx = sv
    return pf.s("mpd", [pf.lift(fact), pf.s("syl", [val, r])])


def _body3(pf, t):
    """Splits ` E. x e. A E. y e. B P ` ."""
    x = pf.db.varOf[t[1]["x"][0]]
    A = " ".join(pf.db.render(t[1]["A"]))
    t2 = t[1]["ph"]
    y = pf.db.varOf[t2[1]["x"][0]]
    B = " ".join(pf.db.render(t2[1]["A"]))
    P = " ".join(pf.db.render(t2[1]["ph"]))
    return x, A, y, B, P


def rex2el(pf, fact, a, b, body):
    """From ` ( ctx -> E. x e. A E. y e. B P ) ` eliminates the quantifiers
    with new variables a, b:  body gets the context ` ( ( ctx /\\ ( a e. A
    /\\ b e. B ) ) /\\ P(a,b) ) ` and proves the goal."""
    fact = pf.lift(fact)
    x, A, y, B, P = _body3(pf, pf.done[fact][1]["ps"])
    sv = pf.ctx
    if (a, b) == (x, y):
        f2, Pab = fact, P
    else:
        pf.ctx = None
        h1 = sbst(pf, x, a, P)
        Pa = " ".join(pf.db.render(pf.done[h1][1]["ps"][1]["ps"]))
        h2 = sbst(pf, y, b, Pa)
        Pab = " ".join(pf.db.render(pf.done[h2][1]["ps"][1]["ps"]))
        cb = pf.s("cbvrex2vw", [h1, h2], sub={"x": x, "y": y, "z": a,
                                              "w": b, "A": A, "B": B})
        pf.ctx = sv
        f2 = pf.s("sylib", [fact, cb])
    c1 = f"( {sv} /\\ ( {a} e. {A} /\\ {b} e. {B} ) )"
    pf.ctx = f"( {c1} /\\ {Pab} )"
    g = body(pf)
    pf.ctx = c1
    g = pf.s("ex", g)
    pf.ctx = sv
    r = pf.s("rexlimdvva", g, sub={"x": a, "y": b})
    return pf.s("mpd", [f2, r])


def ex2el(pf, fact, a, b, body):
    """From ` ( ctx -> E. x E. y P ) ` eliminates the quantifiers with new
    variables a, b:  body gets ` ( ctx /\\ P(a,b) ) ` ."""
    fact = pf.lift(fact)
    t = pf.done[fact][1]["ps"]
    x = pf.db.varOf[t[1]["x"][0]]
    t2 = t[1]["ph"]
    y = pf.db.varOf[t2[1]["x"][0]]
    P = " ".join(pf.db.render(t2[1]["ph"]))
    sv = pf.ctx
    pf.ctx = None
    h = sub2(pf, x, a, y, b, P)
    Pab = " ".join(pf.db.render(pf.done[h][1]["ps"][1]["ps"]))
    cb = pf.s("cbvex2vw", [h], sub={"x": x, "y": y, "z": a, "w": b})
    pf.ctx = sv
    f2 = pf.s("sylib", [fact, cb])
    pf.ctx = f"( {sv} /\\ {Pab} )"
    g = body(pf)
    pf.ctx = sv
    g = pf.s("ex", g)
    r = pf.s("exlimdvv", g, sub={"x": a, "y": b})
    return pf.s("mpd", [f2, r])



# ---------------------------------------------------------------------------
# Step 1:  all seven operations of stack programs, and every stack program.

GINC = "( c e. NN0 |-> ( ( ( NC1st ` c ) + 1 ) NCPair ( NC2nd ` c ) ) )"
GDEC = ("( c e. NN0 |-> ( if ( ( NC1st ` c ) = 0 , 0 , ( ( NC1st ` c ) - 1 "
        ") ) NCPair ( NC2nd ` c ) ) )")
GPUSH = "( c e. NN0 |-> ( 0 NCPair c ) )"
GDUP = "( c e. NN0 |-> ( ( NC1st ` c ) NCPair c ) )"
GSWAP = ("( c e. NN0 |-> ( ( NC1st ` ( NC2nd ` c ) ) NCPair ( ( NC1st ` c ) "
         "NCPair ( NC2nd ` ( NC2nd ` c ) ) ) ) )")
G23 = ("( c e. NN0 |-> ( ( NC1st ` c ) NCPair ( ( NC1st ` ( NC2nd ` ( NC2nd "
       "` c ) ) ) NCPair ( ( NC1st ` ( NC2nd ` c ) ) NCPair ( NC2nd ` ( NC2nd "
       "` ( NC2nd ` c ) ) ) ) ) ) )")
GROT = ("( c e. NN0 |-> ( ( NC1st ` ( NC2nd ` ( NC2nd ` c ) ) ) NCPair ( ( "
        "NC1st ` c ) NCPair ( ( NC1st ` ( NC2nd ` c ) ) NCPair ( NC2nd ` ( "
        "NC2nd ` ( NC2nd ` c ) ) ) ) ) ) )")


def EXR(g):
    return f"E. d d TMReal {g}"


P = Pf()
s1 = P("tmrealco", f=f"( ( a TMReal F /\\ b TMReal G ) -> {EXR('( G o. F )')} )")
s2 = P("exlimivv", s1, f=f"( E. a E. b ( a TMReal F /\\ b TMReal G ) -> "
       f"{EXR('( G o. F )')} )")
s3 = P("exdistrv", f="( E. a E. b ( a TMReal F /\\ b TMReal G ) <-> "
       "( E. a a TMReal F /\\ E. b b TMReal G ) )")
s4 = P("sylbir", s3, s2)
c1 = P("cbvexvw", P("breq1", f="( d = a -> ( d TMReal F <-> a TMReal F ) )"),
       f="( E. d d TMReal F <-> E. a a TMReal F )")
c2 = P("cbvexvw", P("breq1", f="( d = b -> ( d TMReal G <-> b TMReal G ) )"),
       f="( E. d d TMReal G <-> E. b b TMReal G )")
c3 = P("anbi12i", c1, c2)
P("sylbi", c3, s4)
thm("tmfinco", "The functions on stacks carried out by Turing machines are "
    "closed under composition, see ~ tmrealco , in the form with "
    "existential quantifiers.",
    f"( ( {EXR('F')} /\\ {EXR('G')} ) -> {EXR('( G o. F )')} )", P)

P = Pf()
s = P("mp2an", P("tmopswap23"), P("tmopswap"), P("tmfinco", f=f"( ( {EXR(G23)} "
      f"/\\ {EXR(GSWAP)} ) -> {EXR(f'( {GSWAP} o. {G23} )')} )"))
b = P("exbii", P("breq2i", P("tmoprot3co"), f=f"( d TMReal {GROT} <-> d TMReal "
                 f"( {GSWAP} o. {G23} ) )"), f=f"( {EXR(GROT)} <-> "
      f"{EXR(f'( {GSWAP} o. {G23} )')} )")
P("mpbir", s, b)
thm("tmfinrot", "There is a Turing machine that carries out the operation "
    "ROT3 of stack programs, see ~ df-stkrec :  the composition of the "
    "machines of ~ tmopswap23 and ~ tmopswap , see ~ tmoprot3co .",
    EXR(GROT), P)

HOPS = (f"( ( {EXR(GINC)} /\\ {EXR(GDEC)} /\\ {EXR(GPUSH)} ) /\\ ( ( "
        f"{EXR('NC2nd')} /\\ {EXR(GDUP)} ) /\\ ( {EXR(GSWAP)} /\\ "
        f"{EXR(GROT)} ) ) )")
P = Pf()
a = P("3pm3.2i", P("tmopinc"), P("tmopdec"), P("tmoppush"))
b = P("pm3.2i", P("tmoppop"), P("tmopdup"))
c = P("pm3.2i", P("tmopswap"), P("tmfinrot"))
P("pm3.2i", a, P("pm3.2i", b, c))
thm("tmfinops", "Each of the seven operations of stack programs, see "
    "~ df-stkrec , is carried out by a Turing machine.", HOPS, P)

P = Pf()
P("mpan", P("tmfinops"), P("stkrecreal", f=f"( ( {HOPS} /\\ G e. StkRec ) -> "
                                           f"{EXR('G')} )"))
thm("tmfinstk", "Every function computed by a stack program is carried out "
    "by a Turing machine on stacks, see ~ stkrecreal and ~ tmfinops .",
    f"( G e. StkRec -> {EXR('G')} )", P)

TOPF = ("{ <. x , y >. | ( x e. NN0 /\\ ( NC1st ` x ) e. dom F /\\ y = ( ( F "
        "` ( NC1st ` x ) ) NCPair ( NC2nd ` x ) ) ) }")
P = Pf()
P("syl", P("partrecstk", f=f"( F e. PartRec -> {TOPF} e. StkRec )"), P("tmfinstk", f=f"( {TOPF} e. StkRec -> "
                                         f"{EXR(TOPF)} )"))
thm("tmfintop", "For a partial recursive function ` F ` , some Turing "
    "machine carries out on stacks the function that applies ` F ` to the "
    "top entry, see ~ partrecstk and ~ tmfinstk .",
    f"( F e. PartRec -> {EXR(TOPF)} )", P)


# ---------------------------------------------------------------------------
# Step 2:  the input conversion.  The input tape of ~ df-tmfn is the tape of
# the stack ` ( N NCPair 0 ) ` without the final 2 of its block.  The
# machine PRE walks right over the ones (state 0), writes the 2 and walks
# back left (state 1), and steps right onto the first cell (state 2).

TPRE = [(0, 0, 1, 2, -1), (0, 1, 0, 1, 1), (1, 0, 2, 0, 1),
        (1, 1, 1, 1, -1)]
MPRE = Mach(TPRE, 2)


def T0(n):
    return f"( i e. ZZ |-> if ( i e. ( 0 ..^ {n} ) , 1 , 0 ) )"


def ONES(n):
    return REP("1", n, "0")


def STK1(n):
    return f"( ( {n} NCPair 0 ) TMStk 1 )"


INPRE = CF("0", PR("0", ONES("N")))
OUTPRE = CF("2", PR("0", BLK("N", "0")))
P = Pf(MPRE.hyps())
c = Ctx(P, "N e. NN0")
L1 = ONES("N")
w1 = walkr(c, 0, 1, "0", "0", "N")
st = MPRE.step(c, 0, 0, L1, "0")
st = P.rw(st, [p00(c)])
r = rstep(P, w1, st)
w2 = walkl(c, 1, 1, 1, "0", PR("2", "0"), "N")
r = rtr(P, r, w2)
r = P.rw(r, n0s(c))
R2 = REP("1", "N", PR("2", "0"))
st = MPRE.step(c, 1, 0, "0", R2)
st = P.rw(st, [p00(c)])
r = rstep(P, r, st)
r = P.rw(r, [P("eqcomd", blkval(c, "N", "0"))])
hd = MPRE.haltdm(c, PR("0", BLK("N", "0")))
P("jca", r, hd)
thm("tmfinprelem",
    "Lemma for ~ tmfinpre :  a machine with these transitions, started in "
    "state 0 on the coded tape with ` N ` ones from the head, halts in "
    "state 2 on the coded tape of the block of ` N ` .",
    f"( N e. NN0 -> ( {REACH('D', INPRE, OUTPRE)} /\\ -. {OUTPRE} e. dom "
    f"( TMStep ` D ) ) )", P)

# The tape of the stack ( N NCPair 0 ) with one entry written.
P = Pf()
c = Ctx(P, "N e. NN0")
C0 = PR("N", "0")
t = stksuc(c, C0, "0")
x, y = pairfacts(c, "N", "0")
t = P.rw(t, [x, y])
t = P.rw(t, [P.a1(c.K, "tmstkseq0", f=f"{SQ('0', '0')} = 0")])
t = P.rw(t, [P.a1(c.K, "0p1e1")])
thm("tmfinstk1", "The tape of the stack ` ( N NCPair 0 ) ` with one entry "
    "written is the coded tape of the block of ` N ` .",
    f"( N e. NN0 -> {STK1('N')} = {DEC(PR('0', BLK('N', '0')))} )", P)

MPRET = machine("tmfinpretm", TPRE, 2, "The machine PRE of ~ tmfinpre is "
                "a Turing machine.")
DPRE = MPRET["D"]


def PREOUT(n, d="D"):
    return (f"( {REACH(d, f'<. 0 , {T0(n)} >.', f'<. 2 , {STK1(n)} >.')} "
            f"/\\ -. <. 2 , {STK1(n)} >. e. dom ( TMStep ` {d} ) )")


P = Pf()
F = mfacts(P, MPRET)
names = [n for n, _ in MPRE.hyps()]
s = P("tmfinprelem", *[F[n] for n in names],
      f=f"( N e. NN0 -> ( {REACH(DPRE, INPRE, OUTPRE)} /\\ -. {OUTPRE} e. "
      f"dom ( TMStep ` {DPRE} ) ) )")
c = Ctx(P, "N e. NN0")
e1 = P("tmdecones", f=f"( N e. NN0 -> {DEC(PR('0', ONES('N')))} = {T0('N')} )")
e2 = P("eqcomd", P("tmfinstk1", f=f"( N e. NN0 -> {STK1('N')} = "
                   f"{DEC(PR('0', BLK('N', '0')))} )"))
P.rw(s, [e1, e2])
thm("tmfinpre", "The input conversion:  the machine PRE of ~ tmfinpretm , "
    "started on the input tape of ~ df-tmfn with ` N ` ones, halts on the "
    "tape of the stack ` ( N NCPair 0 ) ` with one entry written, which is "
    "the same tape with a 2 after the ones.", f"( N e. NN0 -> "
    f"{PREOUT('N', DPRE)} )", P)


# ---------------------------------------------------------------------------
# Step 3:  the output.  The tape of a stack ` ( A NCPair 0 ) ` has ` A `
# cells with the symbol 1.

def wk(e, s):
    """Weakens ` ( K' -> X ) ` to ` ( ( K' /\\ ... ) -> X ) ` for the context
    of ` e ` by ~ adantr ."""
    return e.P("adantr", s, f=f"( {e.K} -> {e.P.cons(s)} )")


def nnne0(e, x):
    """` ( K -> x e. NN ) ` from ` -. x = 0 ` in the context."""
    P = e.P
    ne = P("sylibr", e.h(f"-. {x} = 0"),
           P("df-ne", f=f"( {x} =/= 0 <-> -. {x} = 0 )"))
    return P("sylibr", P("jca", e.nn(x), ne),
             P("elnnne0", f=f"( {x} e. NN <-> ( {x} e. NN0 /\\ {x} =/= 0 ) )"))


def inst(P, K, var, val, body, fact, mem):
    """From ` ( K -> A. var e. B body ) ` and ` ( K -> val e. B ) ` get
    ` ( K -> body ( val ) ) ` ."""
    hz = P.cong(f"{var} = {val}", body,
                [P("id", f=f"( {var} = {val} -> {var} = {val} )")])
    return P("rspcdva", hz, fact, mem)


def RNTH(s, j, y, x):
    return (f"( {REP(s, j, y)} NCNth {x} ) = if ( {x} < {j} , {s} , ( {y} "
            f"NCNth ( {x} - {j} ) ) )")


PHR = "( S e. NN0 /\\ Y e. NN0 )"
P = Pf()


def _b(c):
    P = c.P
    K2 = f"( {c.K} /\\ z e. NN0 )"
    d = Ctx(P, K2)
    e1 = rep0(d, "S", "Y")
    lhs = P.cong(K2, f"( {REP('S', '0', 'Y')} NCNth z )", [e1])
    sub = P("subid1d", d.cc("z"))
    lhs = P("eqtrd", lhs, P.cong(K2, "( Y NCNth z )", [P("eqcomd", sub)]))
    it = P("iffalsed", P.app("nn0nlt0", d.nn("z")),
           f=f"( {K2} -> if ( z < 0 , S , ( Y NCNth ( z - 0 ) ) ) = "
           f"( Y NCNth ( z - 0 ) ) )")
    r = P("eqtr4d", lhs, it)
    return P("ralrimiva", r, f=f"( {c.K} -> A. z e. NN0 {RNTH('S', '0', 'Y', 'z')} )")


def _s(c, ih):
    P = c.P
    K3 = f"( {c.K} /\\ w e. NN0 )"
    d = Ctx(P, K3)
    X = REP("S", "m", "Y")
    m1 = "( m + 1 )"
    e1 = repsuc(d, "S", "m", "Y")
    lhs = P.cong(K3, f"( {REP('S', m1, 'Y')} NCNth w )", [e1])
    tgt = (f"( ( S NCPair {X} ) NCNth w ) = if ( w < {m1} , S , ( Y NCNth "
           f"( w - {m1} ) ) )")

    def zc(e):
        P = e.P
        wz = e.h("w = 0")
        a = P.app("ncnthcons0", e.nn("S"), e.nn(X))
        a = P.rwr(a, f"( ( S NCPair {X} ) NCNth w ) = S", [wz])
        gt = P("nngt0d", P.app("nn0p1nn", e.nn("m")))
        gt = P.rwr(gt, f"w < {m1}", [wz])
        it = P("iftrued", gt, f=f"( {e.K} -> if ( w < {m1} , S , ( Y NCNth "
               f"( w - {m1} ) ) ) = S )")
        return P("eqtr4d", a, it)

    def nzc(e):
        P = e.P
        nn = nnne0(e, "w")
        W1 = "( w - 1 )"
        e.nns[W1] = P.app("nnm1nn0", nn)
        b = P.app("tmdeclemconsnn", e.nn("S"), e.nn(X), nn)
        body = f"( {X} NCNth z ) = if ( z < m , S , ( Y NCNth ( z - m ) ) )"
        ihw = inst(P, e.K, "z", W1, body,
                   e.h(f"A. z e. NN0 {RNTH('S', 'm', 'Y', 'z')}"), e.nn(W1))
        lt = P("ltsubaddd", e.re("w"), e.re("1"), e.re("m"),
               f=f"( {e.K} -> ( ( w - 1 ) < m <-> w < ( m + 1 ) ) )")
        s1 = P("subsub4d", e.cc("w"), e.cc("1"), e.cc("m"),
               f=f"( {e.K} -> ( ( w - 1 ) - m ) = ( w - ( 1 + m ) ) )")
        s2 = P("addcomd", e.cc("1"), e.cc("m"),
               f=f"( {e.K} -> ( 1 + m ) = ( m + 1 ) )")
        s12 = P("eqtrd", s1, P.cong(e.K, "( w - ( 1 + m ) )", [s2]))
        ifr = P.cong(e.K, "if ( ( w - 1 ) < m , S , ( Y NCNth ( ( w - 1 ) "
                     "- m ) ) )", [lt, s12])
        return P("eqtrd", P("eqtrd", b, ihw), ifr)
    res = d.split("w = 0", zc, nzc)
    r = P("eqtrd", lhs, res)
    r = P("ralrimiva", r, f=f"( {c.K} -> A. w e. NN0 {RNTH('S', m1, 'Y', 'w')} )")
    cb = P("cbvralvw", P.cong("w = z", RNTH("S", m1, "Y", "w"),
                              [P("id", f="( w = z -> w = z )")]),
           f=f"( A. w e. NN0 {RNTH('S', m1, 'Y', 'w')} <-> A. z e. NN0 "
           f"{RNTH('S', m1, 'Y', 'z')} )")
    return P("sylib", r, cb)


nind(P, PHR, f"A. z e. NN0 {RNTH('S', 'n', 'Y', 'z')}", "J", _b, _s,
     var="n", var2="m")
thm("tmfinrepnthlem", "Lemma for ~ tmfinrepnth .",
    f"( ( {PHR} /\\ J e. NN0 ) -> A. z e. NN0 {RNTH('S', 'J', 'Y', 'z')} )", P)

KR = f"( ( {PHR} /\\ J e. NN0 ) /\\ I e. NN0 )"
P = Pf()
c = Ctx(P, KR)
a = P.app("tmfinrepnthlem", c.h(f"( {PHR} /\\ J e. NN0 )"))
inst(P, KR, "z", "I", RNTH("S", "J", "Y", "z"), a, c.nn("I"))
thm("tmfinrepnth", "The entries of the code of ` J ` cells with the symbol "
    "` S ` in front of the cells coded by ` Y ` .",
    f"( {KR} -> {RNTH('S', 'J', 'Y', 'I')} )", P)

# The cells of the stack ` 0 ` with ` M ` entries written are ` M ` cells
# with the symbol 2.

P = Pf()


def XS(j):
    return f"{SQJ('0', 'M', j)} = {REP('2', j, '0')}"


def _b(c):
    P = c.P
    a = P.a1(c.K, "tmstkseq0", f=f"{SQJ('0', 'M', '0')} = 0")
    return P("eqtr4d", a, rep0(c, "2", "0"))


def _s(d, x):
    P = d.P
    le = lestep(d, None, "j", "M")
    SJ = SQJ("0", "M", "j")
    d.nns[SJ] = P("mpd", le, P.app("tmstkseqcl", d.nn("0"), d.nn("M"),
                                   d.nn("j")))
    e1 = P.app("tmstkseqsuc", d.nn("0"), d.nn("M"), d.nn("j"))
    submnn(d, "( j + 1 )", "M")
    e2 = P.app("ncnthz", d.nn("( M - ( j + 1 ) )"))
    e3 = P.app("tmblk0", d.nn(SJ))
    v = d.calc(f"( ( 0 NCNth ( M - ( j + 1 ) ) ) TMBlk {SJ} )",
               [[e2], [e3], [x]])
    return P("eqtr4d", P("eqtrd", e1, v), repsuc(d, "2", "j", "0"))


r = nindle(P, "M e. NN0", XS, "M", "M", _b, _s)
walk_final(P, "M e. NN0", r, "M", XS("M"))
thm("tmfinsq0", "The cells from the head of the tape of the stack ` 0 ` "
    "with ` M ` entries written are ` M ` cells with the symbol 2.",
    f"( M e. NN0 -> {XS('M')} )", P)

KQ = "( M e. NN0 /\\ I e. NN0 )"
P = Pf()
c = Ctx(P, KQ)
e1 = P.app("tmfinsq0", c.h("M e. NN0"))
e2 = P.app("tmfinrepnth", c.nn("2"), c.nn("0"), c.nn("M"), c.nn("I"))
v = P("eqtrd", P.cong(KQ, f"( {SQ('0', 'M')} NCNth I )", [e1]), e2)
IFQ = "if ( I < M , 2 , ( 0 NCNth ( I - M ) ) )"


def _t(e):
    P = e.P
    it = P("iftrued", e.h("I < M"), f=f"( {e.K} -> {IFQ} = 2 )")
    return P("eqnetrd", it, P("a1i", P("necomi", P("1ne2")),
                              f=f"( {e.K} -> 2 =/= 1 )"))


def _f(e):
    P = e.P
    it = P("iffalsed", e.h("-. I < M"), f=f"( {e.K} -> {IFQ} = ( 0 NCNth "
           "( I - M ) ) )")
    le = P("nltled", e.re("M"), e.re("I"), e.h("-. I < M"))
    e.nns["( I - M )"] = P("mpbid", le, P.app("nn0sub", e.nn("M"), e.nn("I")))
    z = P.app("ncnthz", e.nn("( I - M )"))
    return P("eqnetrd", P("eqtrd", it, z), P.a1(e.K, "0ne1"))


P("eqnetrd", v, c.split("I < M", _t, _f))
thm("tmfinsq0ne1", "No cell of the tape of the stack ` 0 ` has the symbol "
    "1.", f"( {KQ} -> ( {SQ('0', 'M')} NCNth I ) =/= 1 )", P)

# The block of ` A ` in front of cells without the symbol 1 has ` A ` ones.

RAB = "{ i e. NN0 | ( ( A TMBlk S ) NCNth i ) = 1 }"
HB = "( A e. NN0 /\\ S e. NN0 /\\ A. z e. NN0 ( S NCNth z ) =/= 1 )"
P = Pf()
c = Ctx(P, HB)
K2 = f"( {HB} /\\ w e. NN0 )"
d = Ctx(P, K2)
e1 = blkval(d, "A", "S")
e2 = P.app("tmfinrepnth", d.nn("1"), d.nn(PR("2", "S")), d.nn("A"),
           d.nn("w"))
ent = P("eqtrd", P.cong(K2, "( ( A TMBlk S ) NCNth w )", [e1]), e2)
ENT = "( ( A TMBlk S ) NCNth w )"
IFB = f"if ( w < A , 1 , ( {PR('2', 'S')} NCNth ( w - A ) ) )"


def _t(e):
    P = e.P
    it = P("iftrued", e.h("w < A"), f=f"( {e.K} -> {IFB} = 1 )")
    return P("2thd", P("eqtrd", wk(e, ent), it), e.h("w < A"))


def _f(e):
    P = e.P
    it = P("iffalsed", e.h("-. w < A"), f=f"( {e.K} -> {IFB} = ( "
           f"{PR('2', 'S')} NCNth ( w - A ) ) )")
    le = P("nltled", e.re("A"), e.re("w"), e.h("-. w < A"))
    WA = "( w - A )"
    e.nns[WA] = P("mpbid", le, P.app("nn0sub", e.nn("A"), e.nn("w")))
    CELL = f"( {PR('2', 'S')} NCNth {WA} )"

    def z(g):
        P = g.P
        a = P.app("ncnthcons0", g.nn("2"), g.nn("S"))
        a = P.rwr(a, f"{CELL} = 2", [g.h(f"{WA} = 0")])
        return P("eqnetrd", a, P("a1i", P("necomi", P("1ne2")),
                                 f=f"( {g.K} -> 2 =/= 1 )"))

    def nz(g):
        P = g.P
        nn = nnne0(g, WA)
        IX = f"( {WA} - 1 )"
        g.nns[IX] = P.app("nnm1nn0", nn)
        a = P.app("tmdeclemconsnn", g.nn("2"), g.nn("S"), nn)
        h = inst(P, g.K, "z", IX, "( S NCNth z ) =/= 1",
                 g.h("A. z e. NN0 ( S NCNth z ) =/= 1"), g.nn(IX))
        return P("eqnetrd", a, h)
    ne1 = e.split(f"{WA} = 0", z, nz)
    neq = P("eqnetrd", P("eqtrd", wk(e, ent), it), ne1)
    return P("2falsed", P("neneqd", neq), e.h("-. w < A"))


core = d.split("w < A", _t, _f)
e3 = P("pm5.32da", core)
er = P("elrab", P.cong("i = w", "( ( A TMBlk S ) NCNth i ) = 1",
                       [P("id", f="( i = w -> i = w )")]),
       f=f"( w e. {RAB} <-> ( w e. NN0 /\\ {ENT} = 1 ) )")
e4b = P("biantrurd", P.app("nn0z", c.h("A e. NN0")),
        f=f"( {HB} -> ( w < A <-> ( A e. ZZ /\\ w < A ) ) )")
e4c = P("anbi2d", e4b, f=f"( {HB} -> ( ( w e. NN0 /\\ w < A ) <-> ( w e. "
        "NN0 /\\ ( A e. ZZ /\\ w < A ) ) ) )")
e4f = P("bitri", P("elfzo0z", f="( w e. ( 0 ..^ A ) <-> ( w e. NN0 /\\ A e. "
                   "ZZ /\\ w < A ) )"),
        P("3anass", f="( ( w e. NN0 /\\ A e. ZZ /\\ w < A ) <-> ( w e. NN0 "
          "/\\ ( A e. ZZ /\\ w < A ) ) )"))
e4 = P("bitr4di", e4c, e4f)
e6 = P("bitrid", er, P("bitrd", e3, e4))
e7 = P("eqrdv", e6, f=f"( {HB} -> {RAB} = ( 0 ..^ A ) )")
e8 = P("fveq2d", e7, f=f"( {HB} -> ( # ` {RAB} ) = ( # ` ( 0 ..^ A ) ) )")
P("eqtrd", e8, P.app("hashfzo0", c.h("A e. NN0")))
thm("tmfinblkcnt", "The block of an entry ` A ` in front of cells "
    "without the symbol 1 has ` A ` entries 1.",
    f"( {HB} -> ( # ` {RAB} ) = A )", P)

CNT0 = "( # ` { i e. NN0 | ( 0 NCNth i ) = 1 } )"
P = Pf()
c = Ctx(P, "T.")
a = P.a1("T.", "nconescnt", f=f"( 0 e. NN0 -> ( # ` {{ i e. NN0 | ( "
         f"{ONES('0')} NCNth i ) = 1 }} ) = 0 )")
a = P("mpi", P("0nn0"), a)
a = P.rw(a, [P.a1("T.", "ncones0", f=f"{ONES('0')} = 0")])
P("mptru", a)
thm("tmfincnt0", "The blank cells have no entry 1.", f"{CNT0} = 0", P)


def ONESOF(t):
    return f"( # ` ( `' {t} \" {{ 1 }} ) )"


P = Pf()
c = Ctx(P, "T.")
o = P.app("tmdecout", c.nn("0"))
c0 = P.a1("T.", "tmfincnt0")
v = c.calc(rd(P.imp(o)[1][1]["B"]), [n0s(c), [c0], [P.a1("T.", "00id")]])
P("mptru", P("eqtrd", o, v))
thm("tmfindec0", "The blank tape has no cell with the symbol 1.",
    f"{ONESOF(DEC('0'))} = 0", P)

P = Pf()
c = Ctx(P, HB)
X = PR("0", BLK("A", "S"))
o = P.app("tmdecout", c.nn(X))
x2, y2 = pairfacts(c, "0", BLK("A", "S"))
bc = P("tmfinblkcnt", f=f"( {HB} -> ( # ` {RAB} ) = A )")
v = c.calc(rd(P.imp(o)[1][1]["B"]), [[x2, y2], [P.a1(HB, "tmfincnt0"), bc]])
P("eqtrd", P("eqtrd", o, v), P("addlidd", c.cc("A")))
thm("tmfinblkout", "The coded tape of the block of ` A ` in front of cells "
    "without the symbol 1 has ` A ` cells with the symbol 1.",
    f"( {HB} -> {ONESOF(DEC(X))} = A )", P)


CA = PR("A", "0")
KO = f"( A e. NN0 /\\ K e. NN0 /\\ {ZR(CA, 'K')} )"
P = Pf()
c = Ctx(P, KO)
LHSO = ONESOF(f"( {CA} TMStk K )")


def _z(e):
    P = e.P
    kz = e.h("K = 0")
    t = P.app("tmstk0", e.nn(CA))
    lhs = e.calc(LHSO, [[kz], [t]])
    lhs = P("eqtrd", lhs, P.a1(e.K, "tmfindec0"))
    u0 = P.rwr(P.a1(e.K, "uzid", f="( 0 e. ZZ -> 0 e. ( ZZ>= ` 0 ) )"),
               "( 0 e. ZZ -> 0 e. ( ZZ>= ` K ) )", [kz])
    u0 = P("mpi", P("0z"), u0)
    z0 = inst(P, e.K, "i", "0", f"( {CA} NCNth i ) = 0", e.h(ZR(CA, "K")), u0)
    a0 = P("eqtr3d", P.app("ncnthcons0", e.nn("A"), e.nn("0")), z0)
    return P("eqtr4d", lhs, a0)


def _nz(e):
    P = e.P
    nn = nnne0(e, "K")
    M = "( K - 1 )"
    e.nns[M] = P.app("nnm1nn0", nn)
    e1 = P("npcand", P("nncnd", nn), P.a1(e.K, "ax-1cn"),
           f=f"( {e.K} -> ( {M} + 1 ) = K )")
    t = stksuc(e, CA, M)
    x, y = pairfacts(e, "A", "0")
    t = P.rw(t, [x, y])
    S0 = SQ("0", M)
    lhs = e.calc(LHSO, [[P("eqcomd", e1)], [t]])
    K2 = f"( {e.K} /\\ z e. NN0 )"
    g = Ctx(P, K2)
    g.parent = e
    ne = P.app("tmfinsq0ne1", g.nn(M), g.nn("z"))
    alln = P("ralrimiva", ne, f=f"( {e.K} -> A. z e. NN0 ( {S0} NCNth z ) "
             "=/= 1 )")
    bo = P.app("tmfinblkout", e.nn("A"), e.nn(S0), alln)
    return P("eqtrd", lhs, bo)


c.split("K = 0", _z, _nz)
thm("tmfinout", "The output of a machine that halts on the tape of the "
    "stack ` ( A NCPair 0 ) ` :  the tape has ` A ` cells with the symbol 1, "
    "for any number ` K ` of entries written out.",
    f"( {KO} -> {LHSO} = A )", P)


# ---------------------------------------------------------------------------
# Step 4:  the assembly.

P = Pf()
K1 = "( A e. NN0 /\\ i e. ( ZZ>= ` 1 ) )"
c = Ctx(P, K1)
nn = P("mpbird", c.h("i e. ( ZZ>= ` 1 )"),
       P.a1(K1, "elnnuz", f="( i e. NN <-> i e. ( ZZ>= ` 1 ) )"))
c.nns["( i - 1 )"] = P.app("nnm1nn0", nn)
a = P.app("tmdeclemconsnn", c.nn("A"), c.nn("0"), nn)
a = P("eqtrd", a, P.app("ncnthz", c.nn("( i - 1 )")))
P("ralrimiva", a, f=f"( A e. NN0 -> {ZR(PR('A', '0'), '1')} )")
thm("tmfinz1", "The entries of the stack ` ( A NCPair 0 ) ` from ` 1 ` on "
    "are zero, so its tape with one entry written represents it.",
    f"( A e. NN0 -> {ZR(PR('A', '0'), '1')} )", P)

KT = "( A e. NN0 /\\ K e. ( ZZ>= ` 3 ) )"
P = Pf()
c = Ctx(P, KT)
ku = c.h("K e. ( ZZ>= ` 3 )")
kn = P.app("eluznn", P.a1(KT, "3nn"), ku, f="K e. NN")
lt = P("ltletrd", c.re("1"), P.a1(KT, "3re"), P("nnred", kn),
       P.a1(KT, "1lt3"), P.app("eluzle", ku))
o1 = P("mpbird", P("3jca", c.nn("1"), kn, lt),
       P.a1(KT, "elfzo0", f="( 1 e. ( 0 ..^ K ) <-> ( 1 e. NN0 /\\ K e. NN "
            "/\\ 1 < K ) )"))
o0 = P("mpbird", kn, P.a1(KT, "lbfzo0", f="( 0 e. ( 0 ..^ K ) <-> K e. NN )"))
K2 = f"( {KT} /\\ i e. ZZ )"
ic = P("ifcld", P("adantr", o1, f=f"( {K2} -> 1 e. ( 0 ..^ K ) )"),
       P("adantr", o0, f=f"( {K2} -> 0 e. ( 0 ..^ K ) )"),
       f=f"( {K2} -> if ( i e. ( 0 ..^ A ) , 1 , 0 ) e. ( 0 ..^ K ) )")
fm = P("fmptd", ic, P("eqid", f=f"{T0('A')} = {T0('A')}"),
       f=f"( {KT} -> {T0('A')} : ZZ --> ( 0 ..^ K ) )")
P("elmapdd", P.a1(KT, "ovex", f="( 0 ..^ K ) e. _V"), P.a1(KT, "zex"), fm)
thm("tmfint0", "The input tape of ~ df-tmfn has symbols below ` K ` for "
    "every ` K >_ 3 ` .",
    f"( {KT} -> {T0('A')} e. ( ( 0 ..^ K ) ^m ZZ ) )", P)

# The forward and backward conditions of ~ tmseqex , from agent_ctmloop.py.

X0t = "<. 0 , t >."


def X0(c, m):
    return f"<. 0 , ( {c} TMStk {m} ) >."


def ZER(c, m):
    return ZR(c, m, "i")


TD, TE = TS("D"), TS("E")


def FWD(mm, n):
    HYr = f"( {REACH('D', X0t, 'r')} /\\ -. r e. dom {TD} )"
    HZrs = (f"( {REACH('E', '<. 0 , ( 2nd ` r ) >.', 's')} /\\ "
            f"-. s e. dom {TE} )")
    FINs = f"<. ( ( 1st ` s ) + {n} ) , ( 2nd ` s ) >."
    return (f"A. r A. s ( ( {HYr} /\\ {HZrs} ) -> ( {REACH(mm, X0t, FINs)} "
            f"/\\ -. {FINs} e. dom {TS(mm)} ) )")


def INNER(v, w, u, n):
    return (f"( ( ( {REACH('D', X0t, v)} /\\ -. {v} e. dom {TD} ) /\\ "
            f"( {REACH('E', '<. 0 , ( 2nd ` ' + v + ' ) >.', w)} /\\ "
            f"-. {w} e. dom {TE} ) ) /\\ {u} = <. ( ( 1st ` {w} ) + {n} ) , "
            f"( 2nd ` {w} ) >. )")


def BWD(mm, n):
    return (f"A. u ( ( {REACH(mm, X0t, 'u')} /\\ -. u e. dom {TS(mm)} ) -> "
            f"E. y E. w {INNER('y', 'w', 'u', n)} )")


def PT(mm, n, k):
    return (f"A. t e. ( ( 0 ..^ {k} ) ^m ZZ ) ( {FWD(mm, n)} /\\ "
            f"{BWD(mm, n)} )")


def H3(g):
    return (f"A. a e. NN0 ( ( ( a NCPair 0 ) e. dom {g} <-> a e. dom F ) /\\ "
            f"( a e. dom F -> ( {g} ` ( a NCPair 0 ) ) = ( ( F ` a ) NCPair "
            f"0 ) ) )")


H4 = f"A. a e. NN0 {PREOUT('a', 'D')}"
N3 = "( N + 3 )"
CTX = (f"( ( F e. ( NN0 ^pm NN0 ) /\\ E TMReal G /\\ {H3('G')} ) /\\ "
       f"( {H4} /\\ N e. NN ) /\\ ( M e. TM /\\ {PT('M', 'N', N3)} ) )")
CX = PR("X", "0")
T0X = T0("X")
R0X = f"<. 2 , {STK1('X')} >."


def k3(pf):
    n0 = pf.a("nnnn0", [pf.h("N e. NN")])
    k = pf.s("3jca", [ai(pf, pf.s("3z", "")),
                      pf.s("zaddcld", [pf.a("nnz", [pf.h("N e. NN")]),
                                       ai(pf, pf.s("3z", ""))]),
                      pf.a("nn0addge2", [ai(pf, pf.s("3re", "")), n0])])
    return pf.s("sylibr", [k, pf.s("eluz2", "", sub={"M": "3", "N": N3})])


def xfacts(pf, xn):
    """Facts at the input ` X ` :  the run of PRE, the stack, the tape of
    the composition and the conditions of ~ tmseqex there."""
    pre = ral_at(pf, pf.h(H4), xn)
    h3 = ral_at(pf, pf.h(H3("G")), xn)
    cxn = pf.a("ncpaircl", [xn, pf.a("0nn0")])
    z1 = pf.a("tmfinz1", [xn], sub={"A": "X"})
    t0 = pf.a("tmfint0", [xn, k3(pf)], sub={"A": "X", "K": N3})
    pt = ral_at(pf, pf.h(PT("M", "N", N3)), t0)
    return pre, h3, cxn, z1, pt


C1 = f"( {CTX} /\\ X e. dom F )"
pf = LPf(C1)
ep = pf.a("elpmi", [pf.h("F e. ( NN0 ^pm NN0 )")])
xn = pf.s("sseldd", [pf.s("simprd", ep), pf.h("X e. dom F")])
fx = pf.s("ffvelcdmd", [pf.s("simpld", ep), pf.h("X e. dom F")])
pre, h3, cxn, z1, pt = xfacts(pf, xn)
cdom = pf.s("mpbird", [pf.h("X e. dom F"), pf.s("simpld", h3)])
gv = pf.s("mpd", [pf.h("X e. dom F"), pf.s("simprd", h3)])
dG = pf.a("tmrealdef", [pf.h("E TMReal G"), pf.s("3jca", [cxn, pf.a("1nn0"),
                                                         z1]), cdom],
          sub={"D": "E", "C": CX, "M": "1"})
GC = f"( G ` {CX} )"
FX0 = PR("( F ` X )", "0")
S0 = f"<. q , ( {GC} TMStk k ) >."


def fbody(pf):
    fw = pf.s("simpld", pf.lift(pt))
    sv = pf.ctx
    pf.ctx = None
    ins = tokrep(norm(FWD("M", "N")), {"t": T0X})
    inner = " ".join(pf.db.render(pf.parse(ins)[1]["ph"][1]["ph"]))
    h = sub2(pf, "r", R0X, "s", S0, inner)
    sp = pf.s("spc2gv", h, sub={"V": "_V", "W": "_V", "x": "r", "y": "s"})
    pf.ctx = sv
    sp = pf.s("mpd", [fw, pf.s("syl2anc", [
        ai(pf, pf.s("opex", "", sub={"A": "2", "B": STK1("X")})),
        ai(pf, pf.s("opex", "", sub={"A": "q", "B": f"( {GC} TMStk k )"})),
        sp])])
    o2 = pf.a("op2ndg", [pf.a("2nn0"), pf.a("ovex", sub={
        "A": CX, "B": "1", "F": "TMStk"})])
    r2 = rwi(pf, pf.h(REACH("E", X0(CX, "1"), S0)), [pf.s("eqcomd", o2)])
    an = pf.s("jca", [pf.lift(pre),
                      pf.s("jca", [r2, pf.h(f"-. {S0} e. dom {TE}")])])
    cc = pf.s("mpd", [an, sp])
    o1 = pf.a("op1stg", [pf.h("q e. NN0"), pf.a("ovex", sub={
        "A": GC, "B": "k", "F": "TMStk"})])
    o3 = pf.a("op2ndg", [pf.h("q e. NN0"), pf.a("ovex", sub={
        "A": GC, "B": "k", "F": "TMStk"})])
    cc = rwi(pf, cc, [o1, o3])
    cc = rwi(pf, cc, [pf.lift(gv)])
    zz = rwi(pf, pf.h(ZER(GC, "k")), [pf.lift(gv)])
    out = pf.a("tmfinout", [pf.lift(fx), pf.h("k e. NN0"), zz],
               sub={"A": "( F ` X )", "K": "k"})
    TP = f"( {FX0} TMStk k )"
    FIN = f"<. ( q + N ) , {TP} >."
    qn = pf.a("nn0addcl", [pf.h("q e. NN0"), pf.a("nnnn0", [pf.h("N e. NN")])])
    tc = pf.a("tmstkcl", [pf.a("ncpaircl", [pf.lift(fx), pf.a("0nn0")]),
                          pf.h("k e. NN0")])
    conf = pf.a("opelxpi", [qn, tc])
    o4 = pf.a("op2ndg", [qn, tc])
    cnt = pf.s("eqtrd", [rw_eq(pf, ONESOF(f"( 2nd ` {FIN} )"), [o4]), out])
    cn = pf.s("eqeltrd", [cnt, pf.lift(fx)])
    br = pf.a("tmfnbrhalt", [pf.s("3jca", [pf.h("M e. TM"), pf.lift(xn), conf]),
                             cc, cn], sub={"D": "M", "V": "TM", "N": "X",
                                           "C": FIN})
    return rwi(pf, br, [cnt])


def rw_eq(pf, term, eqs):
    """` ( ctx -> term = term' ) ` from equality steps."""
    return rw(pf, term, eqs, kind="class")


rex2el(pf, dG, "q", "k", fbody)
lthm("tmfinfwd", "Lemma for ~ tmfinlem :  on an input ` X ` in the domain "
     "of ` F ` the composition of PRE and the machine ` E ` halts with the "
     "output ` ( F `` X ) ` .", f"( {C1} -> X ( TMFn ` M ) ( F ` X ) )", pf)

C2 = f"( {CTX} /\\ X ( TMFn ` M ) Y )"
pf = LPf(C2)
mv = pf.a("elex", [pf.h("M e. TM")])
br = pf.a("tmfnbr", [mv], sub={"D": "M", "N": "X", "M": "Y", "V": "_V"})
b = pf.s("mpbid", [pf.h("X ( TMFn ` M ) Y"), br])
xn = pf.s("simpld", pf.s("simpld", b))
exc = pf.s("simprd", b)
pre, h3, cxn, z1, pt = xfacts(pf, xn)
I0 = f"<. 0 , {T0X} >."
RS = f"( {{ {I0} }} u. ( ( t* ` {TS('M')} ) \" {{ {I0} }} ) )"
HC = f"( -. c e. dom {TS('M')} /\\ Y = {ONESOF('( 2nd ` c )')} )"
C3 = f"( ( {C2} /\\ c e. {RS} ) /\\ {HC} )"
pf.ctx = C3
re_ = pf.a("elrtrclun", [ai(pf, pf.s("opex", "", sub={"A": "0", "B": T0X})),
                         ai(pf, pf.s("vex", "", sub={"x": "c"}))],
           sub={"V": "_V", "W": "_V", "R": TS("M")})
reach = pf.s("mpbid", [pf.h(f"c e. {RS}"), re_])
bw = pf.s("simprd", pf.lift(pt))
sv = pf.ctx
pf.ctx = None
ins = tokrep(norm(BWD("M", "N")), {"t": T0X})
inner = " ".join(pf.db.render(pf.parse(ins)[1]["ph"]))
sp = pf.s("spvv", sbst(pf, "u", "c", inner), sub={"x": "u", "y": "c"})
pf.ctx = sv
exyw = pf.s("mpd", [pf.s("jca", [reach, pf.h(f"-. c e. dom {TS('M')}")]),
                    pf.s("syl", [bw, sp])])


def bbody(pf):
    hy = pf.s("jca", [pf.s("jca", [pf.h(REACH("D", I0, "o")),
                                   pf.h(f"-. o e. dom {TD}")]),
                      pf.lift(pre)])
    eq = pf.a("tmreachhalt", [hy], sub={"D": "D"})
    e2 = pf.s("fveq2d", eq, sub={"F": "2nd"})
    o2 = pf.a("op2ndg", [pf.a("2nn0"), pf.a("ovex", sub={
        "A": CX, "B": "1", "F": "TMStk"})])
    e2 = pf.s("eqtrd", [e2, o2])
    r = rwi(pf, pf.h(REACH("E", "<. 0 , ( 2nd ` o ) >.", "p")), [e2])
    U = pf.ctx
    pf.ctx = f"( {U} /\\ -. X e. dom F )"
    ncd = pf.s("mtbird", [pf.h("-. X e. dom F"), pf.s("simpld", pf.lift(h3))])
    nd = pf.a("tmrealndef", [pf.h("E TMReal G"),
                             pf.s("3jca", [pf.lift(cxn), pf.a("1nn0"),
                                           pf.lift(z1)]),
                             pf.s("jca", [ncd, pf.lift(r)])],
              sub={"D": "E", "C": CX, "M": "1", "Y": "p"})
    pf.ctx = U
    nd = pf.s("ex", nd)
    return pf.s("mt3d", [pf.h(f"-. p e. dom {TE}"), nd])


res = ex2el(pf, exyw, "o", "p", bbody)
pf.ctx = f"( {C2} /\\ c e. {RS} )"
res = pf.s("ex", res)
pf.ctx = C2
res = pf.s("rexlimdva", res)
pf.s("mpd", [exc, res])
lthm("tmfinbwd", "Lemma for ~ tmfinlem :  if the composition of PRE and "
     "the machine ` E ` halts on an input ` X ` , then ` X ` is in the "
     "domain of ` F ` .", f"( {C2} -> X e. dom F )", pf)

TM_ = "( TMFn ` M )"
pf = LPf(CTX)
ep = pf.a("elpmi", [pf.h("F e. ( NN0 ^pm NN0 )")])
ff = pf.a("ffun", [pf.s("simpld", ep)])
rf = pf.a("funrel", [ff])
# F C_ ( TMFn ` M ).
pf.ctx = f"( {CTX} /\\ <. v , z >. e. F )"
vz = pf.s("mpbird", [pf.h("<. v , z >. e. F"),
                     ai(pf, pf.s("df-br", "", sub={"A": "v", "B": "z",
                                                    "R": "F"}))])
bd = pf.s("breldm", [pf.s("vex", "", sub={"x": "v"}),
                     pf.s("vex", "", sub={"x": "z"})],
          "( v F z -> v e. dom F )")
vd = pf.s("syl", [vz, bd])
fv = pf.s("mpd", [vz, pf.a("funbrfv", [pf.lift(ff)], sub={"A": "v",
                                                          "B": "z"})])
fw = pf.a("tmfinfwd", [pf.h(CTX), vd], sub={"X": "v"})
fw = rwi(pf, fw, [fv])
fw = pf.s("mpbid", [fw, ai(pf, pf.s("df-br", "", sub={"A": "v", "B": "z",
                                                       "R": TM_}))])
pf.ctx = CTX
fw = pf.s("ex", fw)
ss = pf.s("relssdv", [rf, fw], sub={"x": "v", "y": "z"})
# dom ( TMFn ` M ) C_ dom F.
pf.ctx = f"( {CTX} /\\ v {TM_} z )"
bw = pf.a("tmfinbwd", [pf.h(CTX), pf.h(f"v {TM_} z")], sub={"X": "v",
                                                            "Y": "z"})
pf.ctx = CTX
bw = pf.s("exlimdv", pf.s("ex", bw), sub={"x": "z"})
ed = pf.s("eldm", pf.s("vex", "", sub={"x": "v"}), sub={"B": TM_, "y": "z"})
bw = pf.s("biimtrid", [ed, bw])
ds = pf.s("ssrdv", bw, sub={"x": "v"})
r1 = pf.a("funssres", [ai(pf, pf.s("tmfnfun", "", sub={"D": "M"})), ss])
r2 = pf.a("relssres", [pf.a("funrel", [ai(pf, pf.s("tmfnfun", "",
                                                   sub={"D": "M"}))]), ds])
pf.s("eqtr3d", [r2, r1])
lthm("tmfinlem", "Lemma for ~ partrecsstmcomp :  let ` D ` be a machine "
     "that converts the input tape of ~ df-tmfn for ` a ` into the tape of "
     "the stack ` ( a NCPair 0 ) ` , like PRE of ~ tmfinpre , let ` E ` "
     "carry out on stacks a function ` G ` that applies ` F ` to the top "
     "entry, and let ` M ` be the composition of ` D ` and ` E ` given by "
     "~ tmseqex .  Then ` M ` computes ` F ` .", f"( {CTX} -> {TM_} = F )",
     pf)

HF = f"( F e. ( NN0 ^pm NN0 ) /\\ E TMReal G /\\ {H3('G')} )"
C0 = f"( {HF} /\\ ( D e. TM /\\ {H4} ) )"
EXM = "E. m e. TM ( TMFn ` m ) = F"
pf = LPf(C0)
sq = pf.a("tmseqex", [pf.h("D e. TM"), pf.a("tmrealtm", [pf.h("E TMReal G")],
                                            sub={"D": "E"})],
          sub={"G": "E"})
ALLK = f"A. k e. ( ZZ>= ` n ) E. m e. TM {PT('m', 'n', 'k')}"
pf.ctx = f"( ( {C0} /\\ n e. NN ) /\\ {ALLK} )"
kk = pf.a("uzaddcl", [pf.a("uzid", [pf.a("nnz", [pf.h("n e. NN")])]),
                      pf.a("3nn0")])
em = ral_at(pf, pf.h(ALLK), kk)
sv = pf.ctx
pf.ctx = None
cb = pf.s("cbvrexvw", sbst(pf, "m", "e", PT("m", "n", "( n + 3 )")),
          sub={"x": "m", "y": "e", "A": "TM"})
cb2 = pf.s("cbvrexvw", sbst(pf, "m", "e", "( TMFn ` m ) = F"),
           sub={"x": "m", "y": "e", "A": "TM"})
pf.ctx = sv
em = pf.s("sylib", [em, cb])
pf.ctx = f"( ( {sv} /\\ e e. TM ) /\\ {PT('e', 'n', '( n + 3 )')} )"
lm = pf.a("tmfinlem", [pf.h(HF), pf.s("jca", [pf.h(H4), pf.h("n e. NN")]),
                       pf.s("jca", [pf.h("e e. TM"),
                                    pf.h(PT("e", "n", "( n + 3 )"))])],
          sub={"M": "e", "N": "n"})
pf.ctx = f"( {sv} /\\ e e. TM )"
lm = pf.s("ex", lm)
pf.ctx = sv
r = pf.s("mpd", [em, pf.s("reximdva", lm)])
r = pf.s("sylibr", [r, cb2])
pf.ctx = f"( {C0} /\\ n e. NN )"
r = pf.s("ex", r)
pf.ctx = C0
pf.s("mpd", [sq, pf.s("rexlimdva", r)])
lthm("tmfinex", "Lemma for ~ partrecsstmcomp :  the composition of the "
     "input conversion ` D ` and a machine ` E ` that carries out on stacks "
     "the function ` G ` on the top entry computes ` F ` , see ~ tmfinlem "
     "and ~ tmseqex .", f"( {C0} -> {EXM} )", pf)

H3T = H3(TOPF)
pf = LPf("F e. PartRec")
pm = pf.s("sselid", [pf.s("partrecpm", ""), pf.h("F e. PartRec")])
tp = pf.a("tmfintop", [pf.h("F e. PartRec")])
pf.ctx = "( F e. PartRec /\\ a e. NN0 )"
a0 = pf.a("0nn0")
eld = pf.a("stktopeldm", [pf.h("a e. NN0"), a0], sub={"A": "a", "R": "0", "F": "F"})
pf.ctx = "( ( F e. PartRec /\\ a e. NN0 ) /\\ a e. dom F )"
fv = pf.a("stktopfv", [pf.lift(pm), pf.h("a e. dom F"), pf.a("0nn0")],
          sub={"A": "a", "R": "0"})
pf.ctx = "( F e. PartRec /\\ a e. NN0 )"
fv = pf.s("ex", fv)
h3 = pf.s("jca", [eld, fv])
pre = pf.a("tmfinpre", [pf.h("a e. NN0")], sub={"N": "a"})
pf.ctx = "F e. PartRec"
h3 = pf.s("ralrimiva", h3)
h4 = pf.s("ralrimiva", pre)
ptm = ai(pf, pf.s("tmfinpretm", ""))
pf.ctx = f"( F e. PartRec /\\ d TMReal {TOPF} )"
ex = pf.a("tmfinex", [pf.s("3jca", [pf.lift(pm), pf.h(f"d TMReal {TOPF}"),
                                    pf.lift(h3)]),
                      pf.s("jca", [pf.lift(ptm), pf.lift(h4)])],
          sub={"E": "d", "G": TOPF, "D": DPRE})
pf.ctx = "F e. PartRec"
ex = pf.s("exlimdv", pf.s("ex", ex), sub={"x": "d"})
ex = pf.s("mpd", [tp, ex])
sv = pf.ctx
pf.ctx = None
cb = pf.s("cbvrexvw", sbst(pf, "m", "d", "( TMFn ` m ) = F"),
          sub={"x": "m", "y": "d", "A": "TM"})
eqc = pf.s("rexbii", pf.s("eqcom", "", sub={"A": "( TMFn ` d )", "B": "F"}),
           sub={"x": "d", "A": "TM"})
cb = pf.s("bitri", [cb, eqc])
el = pf.s("eltmcomp", "", sub={"F": "F"})
pf.ctx = sv
pf.s("sylibr", [pf.s("sylib", [ex, cb]), el])
lthm("tmfincomp", "Every partial recursive function is Turing computable:  "
     "the machine PRE of ~ tmfinpre followed by a machine for the stack "
     "program of ~ partrecstk computes it.",
     "( F e. PartRec -> F e. TMComp )", pf)


# ---------------------------------------------------------------------------
# Step 5:  the targets.

P = Pf()
P("ssriv", P("tmfincomp", f="( f e. PartRec -> f e. TMComp )"),
  f="PartRec C_ TMComp")
thm("partrecsstmcomp", "Every partial recursive function is Turing "
    "computable.  This is the other half of the equivalence of Turing "
    "machines and partial recursive functions, see ~ tmcompsspartrec .  The "
    "proof turns a partial recursive function into a stack program "
    "( ~ partrecstk ), the stack program into a Turing machine on stacks "
    "( ~ tmfinstk ), and puts the input conversion of ~ tmfinpre in front "
    "of it ( ~ tmfincomp ).", "PartRec C_ TMComp", P)

P = Pf()
P("eqssi", P("tmcompsspartrec"), P("partrecsstmcomp"))
thm("tmcompeq", "Turing's side of the Church-Turing equivalence:  a "
    "partial function on the nonnegative integers is Turing computable if "
    "and only if it is partial recursive.  See ~ tmcompsspartrec and "
    "~ partrecsstmcomp .", "TMComp = PartRec", P)

P = Pf()
P("pm3.2i", P("lamdefeq"), P("tmcompeq"))
thm("churchturing", "The Church-Turing equivalence:  the three models of "
    "computation, partial recursive functions, the lambda calculus and "
    "Turing machines, compute the same partial functions on the "
    "nonnegative integers.  See ~ lamdefeq and ~ tmcompeq .",
    "( LamDef = PartRec /\\ TMComp = PartRec )", P)
