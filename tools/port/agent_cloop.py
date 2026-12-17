"""Every function in Kleene normal form is lambda definable:  closed terms
for total lambda definable functions, closedness and lifting, a numeral
call gadget with a variable at the head, a search loop built by self
application, its convergence, and its divergence by complete developments.

The proof engine is copied from ` agent_cprl.py ` .
"""
import itertools
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from port import Db, anchorEnd  # noqa: E402

AUTHOR = "opus"
ANCHOR = "lamdefsspartrec"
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
    "wral": ["ralbidv", "raleqdv", "raleqbidv"],
    "wex": ["exbidv"],
    "wal": ["albidv"],
    "wrex": ["rexbidv"],
    "csn": ["sneqd"],
    "cxp": ["xpeq1d", "xpeq2d"],
    "cseq": ["seqeq3d", "seqeq2d"],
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


FULLDV = set()


AUTOL = {"lcompcd", "klnfsslamdef"}
# Disjoint variable pairs of the loop theorems, as required by the proofs.
AUTODV = {'klnfsslamdef': [('h', 'i'), ('h', 'j'), ('h', 'k'), ('h', 'm'),
                  ('h', 'n'), ('h', 'o'), ('h', 's'), ('h', 'u'),
                  ('h', 'v'), ('h', 'x'), ('i', 'j'), ('i', 'k'),
                  ('i', 'm'), ('i', 'n'), ('i', 'o'), ('i', 's'),
                  ('i', 'u'), ('i', 'v'), ('i', 'x'), ('j', 'k'),
                  ('j', 'm'), ('j', 'n'), ('j', 'o'), ('j', 's'),
                  ('j', 'u'), ('j', 'v'), ('k', 'm'), ('k', 'n'),
                  ('k', 'o'), ('k', 's'), ('k', 'u'), ('k', 'v'),
                  ('m', 'n'), ('m', 'o'), ('m', 's'), ('m', 'u'),
                  ('m', 'v'), ('n', 'o'), ('n', 's'), ('n', 'u'),
                  ('n', 'v'), ('o', 's'), ('o', 'u'), ('o', 'v'),
                  ('o', 'x'), ('s', 'u'), ('s', 'v'), ('s', 'x'),
                  ('u', 'v')],
 'lcompcd': [('E', 'l'), ('E', 'n'), ('F', 'l'), ('F', 'n'),
             ('l', 'n')],
 'lloopbeta': [('E', 'k'), ('E', 'u'), ('G', 'k'), ('G', 'u'),
               ('P', 'k'), ('P', 'u'), ('Q', 'k'), ('Q', 'u'),
               ('R', 'k'), ('R', 'u'), ('Y', 'k'), ('Y', 'u'),
               ('k', 'u')],
 'lloopcall': [('F', 'f'), ('P', 'a'), ('P', 'f'), ('Q', 'a'),
               ('Q', 'f'), ('X', 'a'), ('X', 'f'), ('a', 'f')],
 'lloopcd1': [('E', 'a'), ('E', 'k'), ('E', 'u'), ('G', 'a'),
              ('G', 'k'), ('G', 'u'), ('P', 'a'), ('P', 'k'),
              ('P', 'u'), ('Q', 'a'), ('Q', 'k'), ('Q', 'u'),
              ('R', 'a'), ('R', 'k'), ('R', 'u'), ('a', 'ph'),
              ('k', 'u')],
 'lloopcd2': [('E', 'a'), ('E', 'k'), ('E', 'u'), ('G', 'a'),
              ('G', 'k'), ('G', 'u'), ('P', 'a'), ('P', 'k'),
              ('P', 'u'), ('Q', 'a'), ('Q', 'k'), ('Q', 'u'),
              ('R', 'a'), ('R', 'k'), ('R', 'u'), ('Y', 'a'),
              ('Y', 'k'), ('Y', 'u'), ('a', 'ph'), ('k', 'u')],
 'lloopcdw': [('E', 'a'), ('G', 'a'), ('P', 'a'), ('Q', 'a'),
              ('R', 'a'), ('a', 'ph')],
 'lloopconv': [('C', 'k'), ('C', 'u'), ('E', 'f'), ('E', 'k'),
               ('E', 'u'), ('G', 'f'), ('G', 'k'), ('G', 'u'),
               ('P', 'a'), ('P', 'f'), ('P', 'k'), ('P', 'u'),
               ('Q', 'a'), ('Q', 'f'), ('Q', 'k'), ('Q', 'u'),
               ('R', 'k'), ('R', 'u'), ('X', 'a'), ('X', 'f'),
               ('X', 'k'), ('X', 'u'), ('a', 'f'), ('k', 'u')],
 'lloopconvit': [('E', 'f'), ('E', 'k'), ('E', 'n'), ('E', 'u'),
                 ('E', 'x'), ('E', 'y'), ('G', 'f'), ('G', 'k'),
                 ('G', 'n'), ('G', 'u'), ('G', 'x'), ('G', 'y'),
                 ('H', 'j'), ('H', 'k'), ('H', 'n'), ('H', 'u'),
                 ('K', 'a'), ('K', 'f'), ('K', 'j'), ('K', 'k'),
                 ('K', 'n'), ('K', 'u'), ('K', 'x'), ('K', 'y'),
                 ('O', 'n'), ('P', 'a'), ('P', 'f'), ('P', 'k'),
                 ('P', 'u'), ('P', 'x'), ('P', 'y'), ('Q', 'a'),
                 ('Q', 'f'), ('Q', 'k'), ('Q', 'u'), ('Q', 'x'),
                 ('Q', 'y'), ('R', 'f'), ('R', 'k'), ('R', 'n'),
                 ('R', 'u'), ('R', 'x'), ('R', 'y'), ('S', 'a'),
                 ('S', 'f'), ('S', 'j'), ('S', 'k'), ('S', 'n'),
                 ('S', 'u'), ('S', 'v'), ('S', 'w'), ('S', 'x'),
                 ('S', 'y'), ('S', 'z'), ('X', 'a'), ('X', 'f'),
                 ('X', 'j'), ('X', 'k'), ('X', 'n'), ('X', 'u'),
                 ('X', 'x'), ('X', 'y'), ('a', 'f'), ('a', 'u'),
                 ('a', 'v'), ('a', 'w'), ('a', 'y'), ('a', 'z'),
                 ('f', 'u'), ('f', 'v'), ('f', 'w'), ('f', 'y'),
                 ('f', 'z'), ('j', 'u'), ('j', 'v'), ('j', 'y'),
                 ('k', 'u'), ('k', 'v'), ('k', 'w'), ('k', 'y'),
                 ('k', 'z'), ('n', 'u'), ('n', 'v'), ('n', 'w'),
                 ('n', 'y'), ('n', 'z'), ('ph', 'x'), ('ph', 'y'),
                 ('u', 'v'), ('u', 'w'), ('u', 'x'), ('u', 'y'),
                 ('u', 'z'), ('v', 'w'), ('v', 'x'), ('v', 'y'),
                 ('v', 'z'), ('w', 'z'), ('x', 'y')],
 'lloopdiv': [('E', 'e'), ('E', 'g'), ('E', 'k'), ('E', 'm'),
              ('E', 'n'), ('E', 'r'), ('E', 't'), ('E', 'u'),
              ('E', 'x'), ('G', 'g'), ('G', 'k'), ('G', 'm'),
              ('G', 'n'), ('G', 'r'), ('G', 't'), ('G', 'u'),
              ('G', 'x'), ('H', 'a'), ('H', 'e'), ('H', 'g'),
              ('H', 'i'), ('H', 'j'), ('H', 'k'), ('H', 'm'),
              ('H', 'n'), ('H', 'r'), ('H', 't'), ('H', 'u'),
              ('M', 'k'), ('M', 'm'), ('M', 'x'), ('P', 'a'),
              ('P', 'e'), ('P', 'f'), ('P', 'g'), ('P', 'i'),
              ('P', 'k'), ('P', 'm'), ('P', 'r'), ('P', 't'),
              ('P', 'u'), ('P', 'v'), ('P', 'x'), ('Q', 'a'),
              ('Q', 'e'), ('Q', 'f'), ('Q', 'g'), ('Q', 'i'),
              ('Q', 'k'), ('Q', 'm'), ('Q', 'r'), ('Q', 't'),
              ('Q', 'u'), ('Q', 'v'), ('Q', 'x'), ('R', 'k'),
              ('R', 'm'), ('R', 'r'), ('R', 't'), ('R', 'u'),
              ('R', 'x'), ('S', 'a'), ('S', 'e'), ('S', 'f'),
              ('S', 'g'), ('S', 'i'), ('S', 'j'), ('S', 'k'),
              ('S', 'm'), ('S', 'n'), ('S', 'r'), ('S', 't'),
              ('S', 'u'), ('S', 'v'), ('X', 'a'), ('X', 'e'),
              ('X', 'f'), ('X', 'g'), ('X', 'i'), ('X', 'j'),
              ('X', 'k'), ('X', 'm'), ('X', 'n'), ('X', 'r'),
              ('X', 't'), ('X', 'u'), ('Y', 'k'), ('Y', 'm'),
              ('Y', 't'), ('Y', 'x'), ('a', 'e'), ('a', 'f'),
              ('a', 'g'), ('a', 'i'), ('a', 'k'), ('a', 'm'),
              ('a', 'n'), ('a', 'ph'), ('a', 'r'), ('a', 't'),
              ('a', 'u'), ('a', 'v'), ('e', 'f'), ('e', 'g'),
              ('e', 'i'), ('e', 'k'), ('e', 'm'), ('e', 'n'),
              ('e', 'ph'), ('e', 'r'), ('e', 't'), ('e', 'u'),
              ('e', 'v'), ('e', 'x'), ('f', 'g'), ('f', 'i'),
              ('f', 'u'), ('f', 'v'), ('g', 'i'), ('g', 'k'),
              ('g', 'm'), ('g', 'n'), ('g', 'ph'), ('g', 'r'),
              ('g', 't'), ('g', 'u'), ('g', 'v'), ('g', 'x'),
              ('i', 'j'), ('i', 'k'), ('i', 'm'), ('i', 'n'),
              ('i', 'ph'), ('i', 'r'), ('i', 't'), ('i', 'u'),
              ('i', 'v'), ('i', 'x'), ('j', 'u'), ('j', 'v'),
              ('k', 'm'), ('k', 'r'), ('k', 't'), ('k', 'u'),
              ('k', 'v'), ('k', 'x'), ('m', 'n'), ('m', 'ph'),
              ('m', 'r'), ('m', 't'), ('m', 'u'), ('m', 'v'),
              ('m', 'x'), ('n', 'r'), ('n', 't'), ('n', 'u'),
              ('n', 'v'), ('ph', 'r'), ('ph', 't'), ('ph', 'x'),
              ('r', 't'), ('r', 'u'), ('r', 'v'), ('r', 'x'),
              ('t', 'u'), ('t', 'v'), ('t', 'x'), ('u', 'v'),
              ('u', 'x'), ('v', 'x')],
 'lloopdivlem': [('H', 'a'), ('H', 'd'), ('H', 'e'), ('H', 'g'),
                 ('H', 'i'), ('H', 'j'), ('H', 'k'), ('H', 'm'),
                 ('H', 'n'), ('H', 'p'), ('H', 'q'), ('H', 'r'),
                 ('H', 't'), ('H', 'u'), ('H', 'w'), ('H', 'x'),
                 ('H', 'y'), ('H', 'z'), ('N', 'e'), ('N', 'g'),
                 ('N', 'i'), ('N', 'm'), ('N', 'r'), ('N', 't'),
                 ('N', 'x'), ('P', 'a'), ('P', 'd'), ('P', 'e'),
                 ('P', 'f'), ('P', 'g'), ('P', 'h'), ('P', 'i'),
                 ('P', 'k'), ('P', 'm'), ('P', 'p'), ('P', 'q'),
                 ('P', 'r'), ('P', 't'), ('P', 'u'), ('P', 'v'),
                 ('P', 'w'), ('P', 'x'), ('P', 'y'), ('P', 'z'),
                 ('Q', 'a'), ('Q', 'd'), ('Q', 'e'), ('Q', 'f'),
                 ('Q', 'g'), ('Q', 'h'), ('Q', 'i'), ('Q', 'k'),
                 ('Q', 'm'), ('Q', 'p'), ('Q', 'q'), ('Q', 'r'),
                 ('Q', 't'), ('Q', 'u'), ('Q', 'v'), ('Q', 'w'),
                 ('Q', 'x'), ('Q', 'y'), ('Q', 'z'), ('S', 'a'),
                 ('S', 'd'), ('S', 'e'), ('S', 'f'), ('S', 'g'),
                 ('S', 'i'), ('S', 'j'), ('S', 'k'), ('S', 'm'),
                 ('S', 'n'), ('S', 'p'), ('S', 'q'), ('S', 'r'),
                 ('S', 't'), ('S', 'u'), ('S', 'v'), ('S', 'w'),
                 ('S', 'x'), ('S', 'y'), ('S', 'z'), ('X', 'a'),
                 ('X', 'd'), ('X', 'e'), ('X', 'f'), ('X', 'g'),
                 ('X', 'i'), ('X', 'j'), ('X', 'k'), ('X', 'm'),
                 ('X', 'n'), ('X', 'p'), ('X', 'q'), ('X', 'r'),
                 ('X', 't'), ('X', 'u'), ('X', 'w'), ('X', 'x'),
                 ('X', 'y'), ('X', 'z'), ('a', 'd'), ('a', 'e'),
                 ('a', 'f'), ('a', 'g'), ('a', 'h'), ('a', 'i'),
                 ('a', 'k'), ('a', 'm'), ('a', 'n'), ('a', 'p'),
                 ('a', 'ph'), ('a', 'q'), ('a', 'r'), ('a', 't'),
                 ('a', 'u'), ('a', 'v'), ('a', 'w'), ('a', 'y'),
                 ('a', 'z'), ('d', 'e'), ('d', 'g'), ('d', 'h'),
                 ('d', 'i'), ('d', 'k'), ('d', 'm'), ('d', 'n'),
                 ('d', 'p'), ('d', 'q'), ('d', 'r'), ('d', 't'),
                 ('d', 'u'), ('d', 'v'), ('d', 'w'), ('d', 'y'),
                 ('d', 'z'), ('e', 'f'), ('e', 'g'), ('e', 'h'),
                 ('e', 'i'), ('e', 'k'), ('e', 'm'), ('e', 'n'),
                 ('e', 'p'), ('e', 'ph'), ('e', 'q'), ('e', 'r'),
                 ('e', 't'), ('e', 'u'), ('e', 'v'), ('e', 'w'),
                 ('e', 'x'), ('e', 'y'), ('e', 'z'), ('f', 'g'),
                 ('f', 'i'), ('f', 'u'), ('f', 'v'), ('f', 'z'),
                 ('g', 'h'), ('g', 'i'), ('g', 'k'), ('g', 'm'),
                 ('g', 'n'), ('g', 'p'), ('g', 'ph'), ('g', 'q'),
                 ('g', 'r'), ('g', 't'), ('g', 'u'), ('g', 'v'),
                 ('g', 'w'), ('g', 'x'), ('g', 'y'), ('g', 'z'),
                 ('h', 'i'), ('h', 'm'), ('h', 'p'), ('h', 'q'),
                 ('h', 'r'), ('h', 't'), ('h', 'u'), ('h', 'v'),
                 ('h', 'w'), ('h', 'y'), ('h', 'z'), ('i', 'j'),
                 ('i', 'k'), ('i', 'm'), ('i', 'n'), ('i', 'p'),
                 ('i', 'ph'), ('i', 'q'), ('i', 'r'), ('i', 't'),
                 ('i', 'u'), ('i', 'v'), ('i', 'w'), ('i', 'x'),
                 ('i', 'y'), ('i', 'z'), ('j', 'u'), ('j', 'v'),
                 ('k', 'm'), ('k', 'p'), ('k', 'q'), ('k', 'r'),
                 ('k', 't'), ('k', 'u'), ('k', 'v'), ('k', 'w'),
                 ('k', 'x'), ('k', 'y'), ('k', 'z'), ('m', 'n'),
                 ('m', 'p'), ('m', 'ph'), ('m', 'q'), ('m', 'r'),
                 ('m', 't'), ('m', 'u'), ('m', 'v'), ('m', 'w'),
                 ('m', 'x'), ('m', 'y'), ('m', 'z'), ('n', 'p'),
                 ('n', 'q'), ('n', 'r'), ('n', 't'), ('n', 'u'),
                 ('n', 'v'), ('n', 'w'), ('n', 'x'), ('n', 'y'),
                 ('n', 'z'), ('p', 'q'), ('p', 'r'), ('p', 't'),
                 ('p', 'u'), ('p', 'v'), ('p', 'w'), ('p', 'y'),
                 ('p', 'z'), ('ph', 'r'), ('ph', 't'), ('ph', 'x'),
                 ('ph', 'z'), ('q', 'r'), ('q', 't'), ('q', 'u'),
                 ('q', 'v'), ('q', 'w'), ('q', 'y'), ('q', 'z'),
                 ('r', 't'), ('r', 'u'), ('r', 'v'), ('r', 'w'),
                 ('r', 'x'), ('r', 'y'), ('r', 'z'), ('t', 'u'),
                 ('t', 'v'), ('t', 'w'), ('t', 'x'), ('t', 'y'),
                 ('t', 'z'), ('u', 'v'), ('u', 'w'), ('u', 'x'),
                 ('u', 'y'), ('u', 'z'), ('v', 'w'), ('v', 'x'),
                 ('v', 'y'), ('v', 'z'), ('w', 'y'), ('w', 'z'),
                 ('x', 'y'), ('x', 'z'), ('y', 'z')],
 'lloopdivst': [('H', 'j'), ('H', 'k'), ('H', 'n'), ('H', 'u'),
                ('P', 'a'), ('P', 'f'), ('P', 'k'), ('P', 'u'),
                ('P', 'v'), ('Q', 'a'), ('Q', 'f'), ('Q', 'k'),
                ('Q', 'u'), ('Q', 'v'), ('S', 'a'), ('S', 'f'),
                ('S', 'j'), ('S', 'k'), ('S', 'n'), ('S', 'u'),
                ('S', 'v'), ('S', 'w'), ('S', 'z'), ('X', 'a'),
                ('X', 'f'), ('X', 'j'), ('X', 'k'), ('X', 'n'),
                ('X', 'u'), ('a', 'e'), ('a', 'f'), ('a', 'g'),
                ('a', 'i'), ('a', 'ph'), ('a', 'r'), ('a', 't'),
                ('a', 'u'), ('a', 'v'), ('a', 'w'), ('a', 'z'),
                ('e', 'f'), ('e', 'k'), ('e', 'n'), ('e', 'u'),
                ('e', 'v'), ('f', 'g'), ('f', 'i'), ('f', 'u'),
                ('f', 'v'), ('f', 'w'), ('f', 'z'), ('g', 'k'),
                ('g', 'n'), ('g', 'u'), ('g', 'v'), ('i', 'j'),
                ('i', 'k'), ('i', 'n'), ('i', 'u'), ('j', 'u'),
                ('j', 'v'), ('k', 'r'), ('k', 't'), ('k', 'u'),
                ('k', 'v'), ('k', 'w'), ('k', 'z'), ('n', 'u'),
                ('n', 'v'), ('n', 'w'), ('n', 'z'), ('r', 'u'),
                ('r', 'v'), ('t', 'u'), ('t', 'v'), ('u', 'v'),
                ('u', 'w'), ('u', 'z'), ('v', 'w'), ('v', 'z'),
                ('w', 'z'), ('x', 'y')],
 'lloopdivstep': [('C', 'k'), ('C', 'u'), ('E', 'a'), ('E', 'f'),
                  ('E', 'k'), ('E', 'u'), ('G', 'a'), ('G', 'f'),
                  ('G', 'k'), ('G', 'u'), ('P', 'a'), ('P', 'f'),
                  ('P', 'k'), ('P', 'u'), ('Q', 'a'), ('Q', 'f'),
                  ('Q', 'k'), ('Q', 'u'), ('R', 'a'), ('R', 'k'),
                  ('R', 'u'), ('X', 'a'), ('X', 'f'), ('Y', 'a'),
                  ('Y', 'k'), ('Y', 'u'), ('a', 'f'), ('a', 'ph'),
                  ('k', 'u')],
 'lloopelklnf': [('f', 'h'), ('f', 'i'), ('f', 'j'), ('f', 'k'),
                 ('f', 'm'), ('f', 'n'), ('f', 'o'), ('f', 's'),
                 ('f', 'u'), ('f', 'v'), ('f', 'x'), ('h', 'i'),
                 ('h', 'j'), ('h', 'k'), ('h', 'm'), ('h', 'n'),
                 ('h', 'o'), ('h', 's'), ('h', 'u'), ('h', 'v'),
                 ('h', 'x'), ('i', 'j'), ('i', 'k'), ('i', 'm'),
                 ('i', 'n'), ('i', 'o'), ('i', 's'), ('i', 'u'),
                 ('i', 'v'), ('i', 'x'), ('j', 'k'), ('j', 'm'),
                 ('j', 'n'), ('j', 'o'), ('j', 's'), ('j', 'u'),
                 ('j', 'v'), ('k', 'm'), ('k', 'n'), ('k', 'o'),
                 ('k', 's'), ('k', 'u'), ('k', 'v'), ('m', 'n'),
                 ('m', 'o'), ('m', 's'), ('m', 'u'), ('m', 'v'),
                 ('n', 'o'), ('n', 's'), ('n', 'u'), ('n', 'v'),
                 ('o', 's'), ('o', 'u'), ('o', 'v'), ('o', 'x'),
                 ('s', 'u'), ('s', 'v'), ('s', 'x'), ('u', 'v')],
 'lloopfn': [('E', 'a'), ('E', 'b'), ('E', 'c'), ('E', 'f'),
             ('E', 'k'), ('E', 'l'), ('E', 'm'), ('E', 'n'),
             ('E', 'o'), ('E', 'p'), ('E', 'u'), ('G', 'a'),
             ('G', 'b'), ('G', 'c'), ('G', 'f'), ('G', 'k'),
             ('G', 'l'), ('G', 'm'), ('G', 'n'), ('G', 'o'),
             ('G', 'p'), ('G', 'u'), ('H', 'a'), ('H', 'j'),
             ('H', 'k'), ('H', 'l'), ('H', 'n'), ('H', 'o'),
             ('H', 'p'), ('H', 'q'), ('H', 'u'), ('I', 'a'),
             ('I', 'f'), ('I', 'j'), ('I', 'k'), ('I', 'l'),
             ('I', 'n'), ('I', 'o'), ('I', 'p'), ('I', 'q'),
             ('I', 'u'), ('O', 'l'), ('O', 'n'), ('O', 'p'),
             ('P', 'a'), ('P', 'b'), ('P', 'c'), ('P', 'f'),
             ('P', 'k'), ('P', 'l'), ('P', 'm'), ('P', 'n'),
             ('P', 'o'), ('P', 'p'), ('P', 'u'), ('P', 'v'),
             ('Q', 'a'), ('Q', 'b'), ('Q', 'c'), ('Q', 'f'),
             ('Q', 'k'), ('Q', 'l'), ('Q', 'm'), ('Q', 'n'),
             ('Q', 'o'), ('Q', 'p'), ('Q', 'u'), ('Q', 'v'),
             ('R', 'a'), ('R', 'b'), ('R', 'c'), ('R', 'f'),
             ('R', 'k'), ('R', 'l'), ('R', 'm'), ('R', 'n'),
             ('R', 'o'), ('R', 'p'), ('R', 'u'), ('S', 'a'),
             ('S', 'f'), ('S', 'j'), ('S', 'k'), ('S', 'l'),
             ('S', 'n'), ('S', 'o'), ('S', 'p'), ('S', 'q'),
             ('S', 'u'), ('S', 'v'), ('Z', 'a'), ('Z', 'b'),
             ('Z', 'c'), ('Z', 'k'), ('Z', 'l'), ('Z', 'm'),
             ('Z', 'n'), ('Z', 'o'), ('Z', 'p'), ('Z', 'u'),
             ('a', 'b'), ('a', 'c'), ('a', 'f'), ('a', 'k'),
             ('a', 'l'), ('a', 'n'), ('a', 'p'), ('a', 'ph'),
             ('a', 'u'), ('a', 'v'), ('b', 'c'), ('b', 'f'),
             ('b', 'j'), ('b', 'k'), ('b', 'l'), ('b', 'm'),
             ('b', 'n'), ('b', 'o'), ('b', 'p'), ('b', 'ph'),
             ('b', 'q'), ('b', 'u'), ('c', 'k'), ('c', 'l'),
             ('c', 'm'), ('c', 'n'), ('c', 'o'), ('c', 'p'),
             ('c', 'ph'), ('f', 'l'), ('f', 'p'), ('f', 'u'),
             ('f', 'v'), ('j', 'l'), ('j', 'o'), ('j', 'p'),
             ('j', 'u'), ('j', 'v'), ('k', 'l'), ('k', 'p'),
             ('k', 'u'), ('k', 'v'), ('l', 'n'), ('l', 'o'),
             ('l', 'p'), ('l', 'ph'), ('l', 'q'), ('l', 'u'),
             ('l', 'v'), ('m', 'n'), ('n', 'p'), ('n', 'u'),
             ('n', 'v'), ('o', 'p'), ('o', 'ph'), ('o', 'q'),
             ('o', 'u'), ('o', 'v'), ('p', 'ph'), ('p', 'q'),
             ('p', 'u'), ('p', 'v'), ('q', 'u'), ('q', 'v'),
             ('u', 'v')],
 'lloophalt': [('E', 'f'), ('P', 'a'), ('P', 'f'), ('Q', 'a'),
               ('Q', 'f'), ('R', 'f'), ('X', 'a'), ('X', 'f'),
               ('a', 'f')],
 'lloopiter0': [('S', 'u'), ('S', 'v'), ('S', 'w'), ('S', 'z'),
                ('u', 'v'), ('u', 'w'), ('u', 'z'), ('v', 'w'),
                ('v', 'z'), ('w', 'z')],
 'lloopitercl': [('S', 'u'), ('S', 'v'), ('S', 'w'), ('S', 'z'),
                 ('u', 'v'), ('u', 'w'), ('u', 'z'), ('v', 'w'),
                 ('v', 'z'), ('w', 'z')],
 'lloopitersuc': [('S', 'u'), ('S', 'v'), ('S', 'w'), ('S', 'z'),
                  ('u', 'v'), ('u', 'w'), ('u', 'z'), ('v', 'w'),
                  ('v', 'z'), ('w', 'z')],
 'lloopkl': [('H', 'a'), ('H', 'b'), ('H', 'c'), ('H', 'e'),
             ('H', 'g'), ('H', 'j'), ('H', 'k'), ('H', 'l'),
             ('H', 'm'), ('H', 'n'), ('H', 'o'), ('H', 'r'),
             ('H', 't'), ('H', 'u'), ('H', 'z'), ('I', 'a'),
             ('I', 'b'), ('I', 'c'), ('I', 'e'), ('I', 'f'),
             ('I', 'g'), ('I', 'j'), ('I', 'k'), ('I', 'l'),
             ('I', 'm'), ('I', 'n'), ('I', 'o'), ('I', 'r'),
             ('I', 't'), ('I', 'u'), ('I', 'z'), ('O', 'a'),
             ('O', 'b'), ('O', 'c'), ('O', 'e'), ('O', 'g'),
             ('O', 'k'), ('O', 'l'), ('O', 'm'), ('O', 'n'),
             ('O', 'o'), ('O', 'r'), ('O', 't'), ('O', 'u'),
             ('O', 'z'), ('S', 'a'), ('S', 'b'), ('S', 'c'),
             ('S', 'e'), ('S', 'f'), ('S', 'g'), ('S', 'j'),
             ('S', 'k'), ('S', 'l'), ('S', 'm'), ('S', 'n'),
             ('S', 'o'), ('S', 'r'), ('S', 't'), ('S', 'u'),
             ('S', 'v'), ('S', 'z'), ('a', 'b'), ('a', 'c'),
             ('a', 'e'), ('a', 'f'), ('a', 'g'), ('a', 'k'),
             ('a', 'l'), ('a', 'n'), ('a', 'r'), ('a', 'u'),
             ('a', 'v'), ('a', 'z'), ('b', 'c'), ('b', 'e'),
             ('b', 'f'), ('b', 'g'), ('b', 'k'), ('b', 'l'),
             ('b', 'm'), ('b', 'n'), ('b', 'o'), ('b', 'r'),
             ('b', 'u'), ('b', 'v'), ('b', 'z'), ('c', 'e'),
             ('c', 'g'), ('c', 'k'), ('c', 'l'), ('c', 'm'),
             ('c', 'n'), ('c', 'o'), ('c', 'r'), ('c', 'u'),
             ('c', 'v'), ('c', 'z'), ('e', 'f'), ('e', 'g'),
             ('e', 'j'), ('e', 'k'), ('e', 'l'), ('e', 'm'),
             ('e', 'n'), ('e', 'o'), ('e', 'r'), ('e', 't'),
             ('e', 'u'), ('e', 'v'), ('e', 'z'), ('f', 'g'),
             ('f', 'l'), ('f', 'r'), ('f', 'u'), ('f', 'v'),
             ('g', 'j'), ('g', 'k'), ('g', 'l'), ('g', 'm'),
             ('g', 'n'), ('g', 'o'), ('g', 'r'), ('g', 't'),
             ('g', 'u'), ('g', 'v'), ('g', 'z'), ('j', 'k'),
             ('j', 'l'), ('j', 'n'), ('j', 'o'), ('j', 'r'),
             ('j', 't'), ('j', 'u'), ('j', 'v'), ('j', 'z'),
             ('k', 'l'), ('k', 'm'), ('k', 'n'), ('k', 'o'),
             ('k', 'r'), ('k', 't'), ('k', 'u'), ('k', 'v'),
             ('k', 'z'), ('l', 'm'), ('l', 'n'), ('l', 'o'),
             ('l', 'r'), ('l', 'u'), ('l', 'v'), ('l', 'z'),
             ('m', 'n'), ('m', 'o'), ('m', 'r'), ('m', 't'),
             ('m', 'u'), ('m', 'v'), ('m', 'z'), ('n', 'o'),
             ('n', 'r'), ('n', 't'), ('n', 'u'), ('n', 'v'),
             ('n', 'z'), ('o', 'r'), ('o', 'u'), ('o', 'v'),
             ('o', 'z'), ('r', 't'), ('r', 'u'), ('r', 'v'),
             ('r', 'z'), ('t', 'u'), ('t', 'v'), ('t', 'z'),
             ('u', 'v'), ('u', 'z'), ('v', 'z')],
 'lloopout': [('E', 'f'), ('E', 'k'), ('E', 'u'), ('G', 'k'),
              ('G', 'u'), ('P', 'a'), ('P', 'f'), ('P', 'k'),
              ('P', 'u'), ('Q', 'a'), ('Q', 'f'), ('Q', 'k'),
              ('Q', 'u'), ('R', 'f'), ('R', 'k'), ('R', 'u'),
              ('X', 'a'), ('X', 'f'), ('X', 'k'), ('X', 'u'),
              ('a', 'f'), ('k', 'u')],
 'lloopsel': [('C', 'k'), ('C', 'u'), ('E', 'f'), ('G', 'k'),
              ('G', 'u'), ('G', 'x'), ('G', 'y'), ('P', 'a'),
              ('P', 'f'), ('P', 'k'), ('P', 'u'), ('P', 'x'),
              ('P', 'y'), ('Q', 'a'), ('Q', 'f'), ('Q', 'k'),
              ('Q', 'u'), ('Q', 'x'), ('Q', 'y'), ('R', 'k'),
              ('R', 'u'), ('V', 'k'), ('V', 'u'), ('V', 'x'),
              ('V', 'y'), ('X', 'a'), ('X', 'f'), ('Y', 'k'),
              ('Y', 'u'), ('Y', 'x'), ('Y', 'y'), ('a', 'f'),
              ('k', 'u'), ('k', 'x'), ('k', 'y'), ('u', 'x'),
              ('u', 'y'), ('x', 'y')]}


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
    if label.startswith("lloop") or label in AUTOL:
        dv = [f"$d {a} {b} $." for a, b in AUTODV.get(label, [])]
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


# Substitution and reduction machinery.

M1 = {2: "2m1e1", 3: "3m1e2", 4: "4m1e3", 5: "5m1e4", 1: "1m1e0"}


def sbm(c, t, k, U):
    """Proves ` ( K -> ( k ( LSub ` t ) U ) = t' ) ` structurally.
    Returns ` (t', step) ` ."""
    P = c.P
    kind = t[0]
    nk, nU = c.nn(str(k)), c.nn(R(U))
    cs = clstep(c, t) if kind in ("c", "raw", "app") else None
    if cs is not None:
        return t, P.app("lclsubid", nk, nU, cs)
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
        cu = clstep(c, U)
        if U[0] == "num":
            eqs.append(P.app("lnumlift", c.nn(U[1]), c.nn("0")))
            U2 = U
        elif cu is not None:
            eqs.append(P.app("lcllift", c.nn(R(U)), c.nn("0"), cu))
            U2 = U
        else:
            lm = llm(c, U, 0)
            if lm is not None:
                U2 = lm[0]
                eqs.append(lm[1])
            else:
                U2 = ("lift", U, 0)
        s = P.rw(s, eqs)
        a2, ea = sbm(c, t[1], k + 1, U2)
        return ("abs", a2), P.rw(s, [ea])
    raise Fail(f"sbm: cannot substitute into {R(t)}")


def lookup(c, kind, key):
    """A registered fact of the context or of its parents (weakened)."""
    d = c.__dict__.setdefault(kind, {})
    if key in d:
        return d[key]
    par = getattr(c, "parent", None)
    if par is not None:
        s = lookup(par, kind, key)
        if s is not None:
            d[key] = c.up(s)
            return d[key]
    return None


def clstep(c, t):
    """` ( K -> CLF(t, 0) ) ` when ` t ` is known to be closed, else
    ` None ` ."""
    reg = c.__dict__.setdefault("cls", {})
    key = R(t)
    lk = lookup(c, "cls", key)
    if lk is not None:
        return lk
    P = c.P
    s = None
    if t[0] == "c":
        s = P("simprd", clk(c, t[1]))
    elif t[0] == "num":
        s = P.app("lclnum", c.nn(t[1]), f=CLF(key, "0"))
    elif t[0] == "app":
        a = clstep(c, t[1])
        b = clstep(c, t[2]) if a is not None else None
        if b is not None:
            s = P.app("lclapp", c.nn(R(t[1])), c.nn(R(t[2])), a, b)
    elif t[0] == "abs":
        s = clp2(c, t, 0)
    if s is not None:
        reg[key] = s
    return s


def clp2(c, t, d):
    """` ( K -> CLF(t, d) ) ` by the structure of ` t ` , or ` None ` ."""
    P = c.P
    k = t[0]
    if k == "v":
        if t[1] >= d:
            return None
        return P.app("lclvar", c.nn(str(t[1])), c.nn(str(d)), c.lt(t[1], d),
                     f=CLF(R(t), d))
    if k == "app":
        a = clp2(c, t[1], d)
        b = clp2(c, t[2], d) if a is not None else None
        if b is None:
            return None
        return P.app("lclapp", c.nn(R(t[1])), c.nn(R(t[2])), a, b)
    if k == "abs":
        s = clp2(c, t[1], d + 1)
        if s is None:
            return None
        n1, e1 = str(d + 1), f"( {d} + 1 )"
        eq = P("a1i", P("eqcomi", P(P1[d]), f=f"{n1} = {e1}"),
               f=f"( {c.K} -> {n1} = {e1} )")
        le = P("eqled", c.re(n1), eq)
        s = P.app("lclmono", c.nn(n1), c.nn(e1), le, s)
        return P.app("lclabs", c.nn(R(t[1])), c.nn(str(d)), s)
    s0 = clstep(c, t)
    if s0 is None:
        return None
    if d == 0:
        return s0
    return P.app("lclmono", c.nn("0"), c.nn(str(d)),
                 P.app("nn0ge0", c.nn(str(d))), s0)


def llm(c, t, k):
    """Proves ` ( K -> ( ( LLift ` t ) ` k ) = t' ) ` structurally, or
    returns ` None ` ."""
    P = c.P
    kind = t[0]
    nk = c.nn(str(k))
    if kind == "num":
        return t, P.app("lnumlift", c.nn(t[1]), nk)
    cs = clstep(c, t) if kind in ("c", "raw", "app") else None
    if cs is not None:
        lm = P.app("lclmono", c.nn("0"), nk, P.app("nn0ge0", nk), cs)
        return t, P.app("lcllift", c.nn(R(t)), nk, lm)
    if kind == "v":
        n = t[1]
        if n < k:
            return t, P.app("lliftvarlt", c.nn(str(n)), nk, c.lt(n, k))
        le = c.lt(k, n) if k < n else None
        if le is not None:
            le = c.ltle(le)
        else:
            le = P.app("leidd", c.re(str(n)))
        s = P.app("lliftvarge", c.nn(str(n)), nk, le)
        return v(n + 1), P.rw(s, [P.a1(c.K, P1[n])])
    if kind == "app":
        a = llm(c, t[1], k)
        b = llm(c, t[2], k) if a is not None else None
        if b is None:
            return None
        s = P.app("lliftapp", c.nn(R(t[1])), c.nn(R(t[2])), nk)
        return ("app", a[0], b[0]), P.rw(s, [a[1], b[1]])
    if kind == "abs":
        a = llm(c, t[1], k + 1)
        if a is None:
            return None
        s = P.app("lliftabs", c.nn(R(t[1])), nk)
        s = P.rw(s, [P.a1(c.K, P1[k])])
        return ("abs", a[0]), P.rw(s, [a[1]])
    return None


def regcl(c, X, s=None):
    """Registers the closedness of the term ` X ` (a conjunct of the
    context unless ` s ` is given)."""
    reg = c.__dict__.setdefault("cls", {})
    reg[X] = s if s is not None else c.h(CLF(X, "0"))
    return reg[X]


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




# ---------------------------------------------------------------------------
# Rule induction for one step beta reduction (from ` agent_cbeta.py ` ).

def sub2(phi, X, Y):
    return subst(subst(phi, "x", X), "y", Y)


def pairhyp(P, phi, X, Y):
    """Proves ` ( ( x = X /\\ y = Y ) -> ( phi <-> phi(X,Y) ) ) ` ."""
    ctx = f"( x = {X} /\\ y = {Y} )"
    e1 = P("simpl", f=f"( {ctx} -> x = {X} )")
    e2 = P("simpr", f=f"( {ctx} -> y = {Y} )")
    return P.cong(ctx, phi, [e1, e2])


def pairs(A, B, v=("p", "q", "w")):
    a, b, c = v
    return [(f"( ( LAbs ` {a} ) LApp {b} )", f"( 0 ( LSub ` {a} ) {b} )"),
            (a, b), (f"( LAbs ` {a} )", f"( LAbs ` {b} )"),
            (f"( {a} LApp {c} )", f"( {b} LApp {c} )"),
            (f"( {c} LApp {a} )", f"( {c} LApp {b} )"), (A, B)]


class Rule:
    """Rule induction with ~ lbetaind for the formula ` phi ` in ` x ` and
    ` y ` , with ` p ` , ` q ` , ` w ` for the variables of the rules.  The
    induction hypothesis is used with its bound variables ` k ` and ` u `
    renamed to ` m ` and ` t ` ."""

    def __init__(self, P, phi):
        self.P, self.phi = P, phi
        ps = pairs("A", "B")
        self.f = [sub2(phi, X, Y) for X, Y in ps]
        self.ihr = ren(self.f[1])
        self.K7 = "( p e. NN0 /\\ q e. NN0 )"
        self.K8 = f"( p LBeta q /\\ {self.f[1]} )"
        self.K9 = f"( {self.K8} /\\ w e. NN0 )"
        self.K8r = f"( p LBeta q /\\ {self.ihr} )"
        self.K9r = f"( {self.K8r} /\\ w e. NN0 )"

    def ctx(self, kind, extra=None):
        K = {"beta": self.K7, "abs": self.K8r, "app1": self.K9r,
             "app2": self.K9r}[kind]
        if extra:
            K = f"( {K} /\\ {extra} )"
        c = C2(self.P, K)
        if kind != "beta":
            regpq(c)
        return c

    def fin(self, kind, s):
        """Turns a step under the renamed hypothesis into the rule form."""
        P = self.P
        if kind == "beta":
            return s
        t = wff(self.f[1])
        b = rd(t[1]["ph"][1]["ph"])
        h1 = eqhyp(P, "k", "m", b)
        h2 = eqhyp(P, "u", "t", subst(b, "k", "m"))
        cb = P("cbvral2vw", h1, h2, f=f"( {self.f[1]} <-> {self.ihr} )")
        cb = P("anbi2i", cb, f=f"( {self.K8} <-> {self.K8r} )")
        if kind != "abs":
            cb = P("anbi1i", cb, f=f"( {self.K9} <-> {self.K9r} )")
        return P("sylbi", cb, s)

    def target(self, kind):
        return self.f[{"beta": 0, "abs": 2, "app1": 3, "app2": 4}[kind]]

    def run(self, A, B, s7, s8, s9, s10):
        P = self.P
        s8, s9, s10 = (self.fin(k, x) for k, x in
                       (("abs", s8), ("app1", s9), ("app2", s10)))
        hs = [pairhyp(P, self.phi, X, Y) for X, Y in pairs(A, B)]
        return P("lbetaind", *hs, s7, s8, s9, s10)


def ren(s):
    """Renames the bound variables ` k ` and ` u ` to ` m ` and ` t ` ."""
    return " ".join({"k": "m", "u": "t"}.get(x, x) for x in s.split())


def regpq(c):
    """Registers ` p e. NN0 ` and ` q e. NN0 ` from ` p LBeta q ` ."""
    P = c.P
    hb = c.h("p LBeta q")
    c.reg("p", P("syl", hb, P("lbetacl1", f="( p LBeta q -> p e. NN0 )")))
    c.reg("q", P("syl", hb, P("lbetacl2", f="( p LBeta q -> q e. NN0 )")))
    return c


def appeq(c, s, a, b, x, y):
    """From ` ( K -> ( a LApp b ) = ( x LApp y ) ) ` get the steps
    ` a = x ` and ` b = y ` ."""
    P = c.P
    bi = P.app("lapp11", c.nn(a), c.nn(b), c.nn(x), c.nn(y))
    j = P("mpbid", s, bi)
    return P("simpld", j), P("simprd", j)


def abseq(c, s, a, x):
    P = c.P
    return P("mpbid", s, P.app("labs11", c.nn(a), c.nn(x)))


KUE = "( k e. NN0 /\\ u e. NN0 )"


def SI(t, k="k", u="u"):
    """The formula that substitution at ` k ` of ` u ` fixes ` t ` ."""
    return f"( {k} ( LSub ` {t} ) {u} ) = {t}"


def dvs5(bs, cls_):
    out = [f"$d {bs} $."] if len(bs.split()) > 1 else []
    return out + [f"$d {bs} {x} $." for x in cls_.split()]


def lbetasubinv():
    P = Pf()
    phi = f"A. k e. NN0 A. u e. NN0 ( {SI('x')} -> {SI('y')} )"
    Rl = Rule(P, phi)
    out = []
    # Beta case.
    a, b = "( LAbs ` p )", "q"
    X = f"( {a} LApp {b} )"
    c = Rl.ctx("beta", KUE)
    K2 = f"( {c.K} /\\ {SI(X)} )"
    d = C2(P, K2)
    e1 = P.app("lsubapp", d.nn(a), d.nn(b), d.nn("k"), d.nn("u"))
    e2 = P.app("lsubabs", d.nn("p"), d.nn("k"), d.nn("u"))
    e = P.rw(e1, [e2])
    e = P("eqtr3d", e, d.h(SI(X)))
    sa, sb_ = appeq(d, e, rd(P.imp(e2)[1][1]["B"]),
                    "( k ( LSub ` q ) u )", a, b)
    pa = abseq(d, sa, "( ( k + 1 ) ( LSub ` p ) ( ( LLift ` u ) ` 0 ) )",
               "p")
    ss = P.app("lsubsub", d.nn("p"), d.nn("q"), d.nn("u"), d.nn("0"),
               d.nn("k"), P.app("nn0ge0", d.nn("k")))
    ss = P.rw(ss, [pa, sb_])
    s7 = P("ex", P("eqcomd", ss))
    out.append(P("ralrimivva", s7))
    # Abstraction case.
    c = Rl.ctx("abs", KUE)
    K2 = f"( {c.K} /\\ {SI('( LAbs ` p )')} )"
    d = regpq(C2(P, K2))
    ep = P.app("lsubabs", d.nn("p"), d.nn("k"), d.nn("u"))
    ep = P("eqtr3d", ep, d.h(SI("( LAbs ` p )")))
    LU = "( ( LLift ` u ) ` 0 )"
    pa = abseq(d, ep, f"( ( k + 1 ) ( LSub ` p ) {LU} )", "p")
    ih = d.h(Rl.ihr)
    kp1 = d.nn("( k + 1 )")
    sp = spec(P, ih, [("( k + 1 )", kp1), (LU, d.nn(LU))])
    qb = P("mpd", pa, sp)
    eq = P.app("lsubabs", d.nn("q"), d.nn("k"), d.nn("u"))
    eq = P.rw(eq, [qb])
    out.append(P("ralrimivva", P("ex", eq)))
    # Application cases.
    for kind in ("app1", "app2"):
        c = Rl.ctx(kind, KUE)
        L0, R0 = ("p", "w") if kind == "app1" else ("w", "p")
        X = f"( {L0} LApp {R0} )"
        K2 = f"( {c.K} /\\ {SI(X)} )"
        d = regpq(C2(P, K2))
        e1 = P.app("lsubapp", d.nn(L0), d.nn(R0), d.nn("k"), d.nn("u"))
        e1 = P("eqtr3d", e1, d.h(SI(X)))
        s1, s2 = appeq(d, e1, f"( k ( LSub ` {L0} ) u )",
                       f"( k ( LSub ` {R0} ) u )", L0, R0)
        sp = spec(P, d.h(Rl.ihr), [("k", d.nn("k")), ("u", d.nn("u"))])
        qb = P("mpd", s1 if kind == "app1" else s2, sp)
        L1, R1 = ("q", "w") if kind == "app1" else ("w", "q")
        e3 = P.app("lsubapp", d.nn(L1), d.nn(R1), d.nn("k"), d.nn("u"))
        e3 = P.rw(e3, [qb, s2 if kind == "app1" else s1])
        out.append(P("ralrimivva", P("ex", e3)))
    ind = Rl.run("A", "B", *out)
    K = f"( A LBeta B /\\ {KUE.replace('k', 'K').replace('u', 'U')} /\\ " \
        f"{SI('A', 'K', 'U')} )"
    c = C2(P, K)
    r = P("syl", c.h("A LBeta B"), ind)
    sp = spec(P, r, [("K", c.h("K e. NN0")), ("U", c.h("U e. NN0"))])
    P("mpd", c.h(SI("A", "K", "U")), sp)
    thm("lbetasubinv", "If a substitution leaves a term unchanged, it also "
        "leaves every one step beta reduct unchanged.  Proved by rule "
        "induction with ~ lbetaind ; the beta case uses ~ lsubsub .",
        f"|- ( {K} -> {SI('B', 'K', 'U')} )", P, infra=True,
        dv=dvs5("a b c k m p q t u w x y", "A B K U"))




def regab(P, c, A="A", B="B"):
    """Registers ` A e. NN0 ` and ` B e. NN0 ` from ` A RS B ` in ` c ` ."""
    h = c.h(f"{A} {RS} {B}")
    c.reg(A, P("syl", h, P("lbetascl1", f=f"( {A} {RS} {B} -> {A} e. NN0 )")))
    c.reg(B, P("syl", h, P("lbetascl2", f=f"( {A} {RS} {B} -> {B} e. NN0 )")))


def rsind(P, K, A, B, ph, base, stepfn):
    """Induction along ` A RS B ` (a conjunct of ` K ` ) with ~ rtrclind for
    the formula ` ph ` in ` i ` .  ` base ` proves ` ( K -> ph(A) ) ` ,
    ` stepfn(d) ` proves ` ph(x) ` under ` ( ( K /\\ j LBeta x ) /\\ ph(j) )
    ` .  Returns ` ( K -> ph(B) ) ` ."""
    c = C2(P, K)
    regab(P, c, A, B)
    ps, th = subst(ph, "i", "x"), subst(ph, "i", "j")
    h1 = P.a1(K, "lbetarel")
    h4 = eqhyp(P, "i", A, ph)
    h5 = eqhyp(P, "i", "x", ph)
    h6 = eqhyp(P, "i", "j", ph)
    h7 = eqhyp(P, "x", B, ps)
    K2 = f"( ( {K} /\\ j LBeta x ) /\\ {th} )"
    d = C2(P, K2)
    hjx = d.h("j LBeta x")
    d.reg("j", P("syl", hjx, P("lbetacl1", f="( j LBeta x -> j e. NN0 )")))
    d.reg("x", P("syl", hjx, P("lbetacl2", f="( j LBeta x -> x e. NN0 )")))
    st = stepfn(d)
    h9 = P("ex", P("ex", st))
    r = P("rtrclind", h1, c.nn(A), c.nn(B), h4, h5, h6, h7, base, h9)
    return P("mpd", c.h(f"{A} {RS} {B}"), r)


def lbetassubinv():
    P = Pf()
    KU = "( K e. NN0 /\\ U e. NN0 )"
    K = f"( A {RS} B /\\ {KU} /\\ {SI('A', 'K', 'U')} )"
    ph = SI("i", "K", "U")

    def stepfn(d):
        return P.app("lbetasubinv", d.h("j LBeta x"), d.h("K e. NN0"),
                     d.h("U e. NN0"), d.h(SI("j", "K", "U")))
    c = C2(P, K)
    rsind(P, K, "A", "B", ph, c.h(SI("A", "K", "U")), stepfn)
    thm("lbetassubinv", "If a substitution leaves a term unchanged, it also "
        "leaves every reduct in several steps unchanged, see ~ lbetasubinv "
        ".", f"|- ( {K} -> {SI('B', 'K', 'U')} )", P, infra=True,
        dv=dvs5("i j x", "A B K U"))


def lclbetas():
    P = Pf()
    K = f"( A {RS} B /\\ {CLF('A', 'D')} )"

    def fn(c3):
        P = c3.P
        sp = inst(c3, c3.h(rn(CLF("A", "D"))))
        si = P("mpd", c3.h("D <_ k"), sp)
        return P.app("lbetassubinv", c3.h(f"A {RS} B"), c3.nn("k"),
                     c3.nn("u"), si)
    clgoal(P, K, "B", "D", fn)
    thm("lclbetas", "A reduct of a term that is closed from ` D ` on is "
        "closed from ` D ` on, see ~ lbetassubinv .  " + CLTXT,
        f"|- ( {K} -> {CLF('B', 'D')} )", P, infra=True,
        dv=dvs5("k u m w", "A B D"))


def lclcd():
    P = Pf()
    K = f"( A e. NN0 /\\ {CLF('A', 'D')} )"
    c = C2(P, K)
    rs = P.app("lbetascd", c.nn("A"))
    P.app("lclbetas", rs, c.h(CLF("A", "D")))
    thm("lclcd", "The complete development of a term that is closed from "
        "` D ` on is closed from ` D ` on, see ~ lbetascd and ~ lclbetas .  "
        + CLTXT, f"|- ( {K} -> {CLF('( LCd ` A )', 'D')} )", P, infra=True)


QK = {"wral": ("cbvralvw", "ralbidv", "A."),
      "wrex": ("cbvrexvw", "rexbidv", "E.")}


def _maxrals(t, mp, out):
    if t[0] in QK and rd(t[1]["x"]) in mp:
        out.append(t)
        return
    if isvar(t):
        return
    for k in t[1].values():
        if k[0] in DB.asserts and DB.asserts[k[0]][1][0] == "wff":
            _maxrals(k, mp, out)


def cbvT(P, text, mp):
    """Proves ` ( T. -> ( text <-> text' ) ) ` where ` text' ` renames
    the bound variables of restricted quantifiers by ` mp ` .  Returns
    ` (text', step) ` or ` (text, None) ` ."""
    t = wff(text)
    rals = []
    _maxrals(t, mp, rals)
    if not rals:
        return text, None
    steps = []
    for q in rals:
        cb_, bid, qs = QK[q[0]]
        x = rd(q[1]["x"])
        D = rd(q[1]["A"])
        body = rd(q[1]["ph"])
        y = mp[x]
        b1, s1 = cbvT(P, body, mp)
        h = eqhyp(P, x, y, b1)
        cb = P(cb_, h, f=f"( {qs} {x} e. {D} {b1} <-> "
               f"{qs} {y} e. {D} {subst(b1, x, y)} )")
        cb = P("a1i", cb, f=f"( T. -> {P.f(cb)} )")
        if s1 is not None:
            r = P(bid, s1, f=f"( T. -> ( {qs} {x} e. {D} {body} <-> "
                  f"{qs} {x} e. {D} {b1} ) )")
            cb = P("bitrd", r, cb)
        steps.append(cb)
    s = P.cong("T.", text, steps)
    return rd(P.imp(s)[1][1]["ps"]), s


def renstep(P, s, mp):
    """From ` ( K -> F ) ` get ` ( K -> F' ) ` with renamed bound
    variables."""
    F2, b = cbvT(P, P.cons(s), mp)
    return P("sylib", s, P("mptru", b))


def renctx(P, s, K, mp):
    """From ` ( K' -> X ) ` with ` K' ` the renaming of ` K ` get
    ` ( K -> X ) ` ."""
    K2, b = cbvT(P, K, mp)
    assert P.ctx(s) == K2, (P.ctx(s), K2)
    return P("sylbi", P("mptru", b), s)


def QV(t, c, k="k"):
    """Substitution of the next variable at every index from ` c ` on
    fixes ` t ` ."""
    return (f"A. {k} e. NN0 ( {c} <_ {k} -> ( {k} ( LSub ` {t} ) "
            f"( LVar ` ( {k} + 1 ) ) ) = {t} )")


def PHL(t):
    return f"A. c e. NN0 ( {QV(t, 'c')} -> ( ( LLift ` {t} ) ` c ) = {t} )"


MPL = {"c": "d", "k": "j"}


def qinst(c, q, kv, lev):
    """From ` ( K -> QV(t, c, k) ) ` (a step) get the equation at ` kv `
    with ` lev ` proving the bound."""
    P = c.P
    t = P.imp(q)[1]
    bv = rd(t[1]["x"])
    sp = spec(P, q, [(kv, c.nn(kv))])
    return P("mpd", lev, sp)


def lllem():
    P = Pf()
    out = []
    # Variable case.
    Kv = f"( ( n e. NN0 /\\ c e. NN0 ) /\\ {QV('( LVar ` n )', 'c')} )"
    c = C2(P, Kv)
    V = "( LVar ` n )"
    goal = f"( ( LLift ` {V} ) ` c ) = {V}"

    def fa(ca):
        return P.app("lliftvarlt", ca.nn("n"), ca.nn("c"), ca.h("n < c"))

    def fb(cb):
        le = cb.nlt(cb.h("-. n < c"))
        e = qinst(cb, cb.h(QV(V, "c")), "n", le)
        e2 = P.app("lsubvareq", cb.nn("n"), cb.nn("( LVar ` ( n + 1 ) )"))
        e = P("eqtr3d", e2, e)
        e = P("mpbid", e, P.app("lvar11", cb.nn("( n + 1 )"), cb.nn("n")))
        ne = P("neneqd", P("necomd", P("ltned", cb.re("n"), cb.ltp1("n"))))
        return P("pm2.21dd", e, ne, f=f"( {cb.K} -> {goal} )")
    s = c.split("n < c", fa, fb)
    s = P("ex", s)
    s = P("ralrimiva", s, f=f"( n e. NN0 -> {PHL(V)} )")
    out.append(s)
    # Application case.
    chr_, thr = cbvT(P, PHL("a"), MPL)[0], cbvT(P, PHL("b"), MPL)[0]
    AB = "( a LApp b )"
    K8r = f"( ( a e. NN0 /\\ b e. NN0 ) /\\ ( {chr_} /\\ {thr} ) )"
    Kc = f"( ( {K8r} /\\ c e. NN0 ) /\\ {QV(AB, 'c')} )"
    c = C2(P, Kc)
    parts = []
    for x, ih in (("a", chr_), ("b", thr)):
        Kj = f"( ( {Kc} /\\ i e. NN0 ) /\\ c <_ i )"
        d = C2(P, Kj)
        e = qinst(d, d.h(QV(AB, "c")), "i", d.h("c <_ i"))
        e1 = P.app("lsubapp", d.nn("a"), d.nn("b"), d.nn("i"),
                   d.nn("( LVar ` ( i + 1 ) )"))
        e = P("eqtr3d", e1, e)
        sa, sb_ = appeq(d, e, "( i ( LSub ` a ) ( LVar ` ( i + 1 ) ) )",
                        "( i ( LSub ` b ) ( LVar ` ( i + 1 ) ) )", "a", "b")
        q = P("ralrimiva", P("ex", sa if x == "a" else sb_),
              f=f"( {Kc} -> {QV(x, 'c', 'i')} )")
        q = renstep(P, q, {"i": "j"})
        sp = spec(P, c.h(ih), [("c", c.nn("c"))])
        parts.append(P("mpd", q, sp))
    e = P.app("lliftapp", c.nn("a"), c.nn("b"), c.nn("c"))
    e = P.rw(e, parts)
    s = P("ralrimiva", P("ex", e), f=f"( {K8r} -> {PHL(AB)} )")
    s = renctx(P, s, f"( ( a e. NN0 /\\ b e. NN0 ) /\\ ( {PHL('a')} "
               f"/\\ {PHL('b')} ) )", MPL)
    out.append(P("ex", s))
    # Abstraction case.
    LA = "( LAbs ` a )"
    K9r = f"( a e. NN0 /\\ {chr_} )"
    Kc = f"( ( {K9r} /\\ c e. NN0 ) /\\ {QV(LA, 'c')} )"
    c = C2(P, Kc)
    c1 = "( c + 1 )"
    Kj = f"( ( {Kc} /\\ i e. NN0 ) /\\ {c1} <_ i )"
    d = C2(P, Kj)
    lt1 = d.tr(d.P("nn0ge0d", d.nn("c")), d.ltp1("c"))
    lt1 = d.tr(lt1, d.h(f"{c1} <_ i"))
    d.pred("i", lt1)
    jm = "( i - 1 )"
    le = P("mpbid", d.h(f"{c1} <_ i"), P.app("leaddsub", d.re("c"),
                                             d.re("1"), d.re("i")))
    e = qinst(d, d.h(QV(LA, "c")), jm, le)
    e1 = P.app("lsubabs", d.nn("a"), d.nn(jm),
               d.nn(f"( LVar ` ( {jm} + 1 ) )"))
    e = P("eqtr3d", e1, e)
    e = abseq(d, e, f"( ( {jm} + 1 ) ( LSub ` a ) ( ( LLift ` ( LVar ` "
              f"( {jm} + 1 ) ) ) ` 0 ) )", "a")
    jj = P("npcand", d.cc("i"), d.cc("1"))
    lv = P.app("lliftvarge", d.nn(f"( {jm} + 1 )"), d.nn("0"),
               P("nn0ge0d", d.nn(f"( {jm} + 1 )")))
    e = P.rw(e, [lv])
    e = P.rw(e, [jj])
    q = P("ralrimiva", P("ex", e), f=f"( {Kc} -> {QV('a', c1, 'i')} )")
    q = renstep(P, q, {"i": "j"})
    sp = spec(P, c.h(chr_), [(c1, c.nn(c1))])
    ea = P("mpd", q, sp)
    e = P.app("lliftabs", c.nn("a"), c.nn("c"))
    e = P.rw(e, [ea])
    s = P("ralrimiva", P("ex", e), f=f"( {K9r} -> {PHL(LA)} )")
    s = renctx(P, s, f"( a e. NN0 /\\ {PHL('a')} )", MPL)
    out.append(P("ex", s))
    hs = [eqhyp(P, "x", X, PHL("x")) for X in
          ("( LVar ` n )", "a", "b", AB, LA, "T")]
    ind = P("ltermind", *hs, *out)
    thm("lllem", "Lemma for ~ lcllift :  if substituting the next "
        "variable at every index from ` c ` on does not change ` T ` , "
        "then lifting at ` c ` does not change ` T ` .  Proved by "
        "induction on terms with ~ ltermind .",
        f"|- ( T e. NN0 -> {PHL('T')} )", P, infra=True,
        dv=dvs5("a b c d i j k n x", "T"))


def lcllift():
    P = Pf()
    K = f"( ( T e. NN0 /\\ C e. NN0 ) /\\ {CLF('T', 'C')} )"
    Kr = cbvT(P, K, {"k": "m", "u": "w"})[0]
    c = C2(P, Kr)
    L = P.app("lllem", c.nn("T"), f=PHL("T"))
    sp = spec(P, L, [("C", c.nn("C"))])
    Kk = f"( ( {Kr} /\\ k e. NN0 ) /\\ C <_ k )"
    d = C2(P, Kk)
    q = d.h(rn(CLF("T", "C")))
    sp2 = spec(P, q, [("k", d.nn("k")), ("( LVar ` ( k + 1 ) )",
                                          d.nn("( LVar ` ( k + 1 ) )"))])
    e = P("mpd", d.h("C <_ k"), sp2)
    qq = P("ralrimiva", P("ex", e), f=f"( {Kr} -> {QV('T', 'C')} )")
    s = P("mpd", qq, sp)
    renctx(P, s, K, {"k": "m", "u": "w"})
    thm("lcllift", "Lifting at ` C ` does not change a term that is closed "
        "from ` C ` on.  " + CLTXT,
        f"|- ( {K} -> ( ( LLift ` T ) ` C ) = T )", P, infra=True,
        dv=dvs5("c k u m w", "T C"))


def exi(P, C, var, dom, val, body, vs, bs):
    """From ` ( C -> val e. dom ) ` and ` ( C -> body(val) ) ` get
    ` ( C -> E. var e. dom body ) ` ."""
    h = eqhyp(P, var, val, body)
    r = P("rspcev", h, f=f"( ( {val} e. {dom} /\\ {subst(body, var, val)} ) "
          f"-> E. {var} e. {dom} {body} )")
    return P("syl", P("jca", vs, bs), r)


def CLS(t):
    return CLF(t, f"( {t} + 1 )")


def lclself():
    P = Pf()
    out = []
    V = "( LVar ` n )"
    c = C2(P, "n e. NN0")
    le = P.app("lvarle", c.nn("n"))
    lt = c.tr(le, c.ltp1(V))
    out.append(P.app("lclvar", c.nn("n"), c.nn(f"( {V} + 1 )"), lt,
                     f=CLS(V)))
    AB = "( a LApp b )"
    K = f"( ( a e. NN0 /\\ b e. NN0 ) /\\ ( {CLS('a')} /\\ {CLS('b')} ) )"
    c = C2(P, K)
    parts = []
    for x, lem in (("a", "lapplt1"), ("b", "lapplt2")):
        lt = P.app(lem, c.nn("a"), c.nn("b"))
        le = c.add1(c.ltle(lt))
        parts.append(P.app("lclmono", c.nn(f"( {x} + 1 )"),
                           c.nn(f"( {AB} + 1 )"), le, c.h(CLS(x))))
    s = P.app("lclapp", c.nn("a"), c.nn("b"), *parts)
    out.append(P("ex", s))
    LA = "( LAbs ` a )"
    K = f"( a e. NN0 /\\ {CLS('a')} )"
    c = C2(P, K)
    lt = P.app("labsgt", c.nn("a"))
    le = c.add1(c.ltle(lt))
    le = c.tr(le, c.lep1(f"( {LA} + 1 )"))
    m = P.app("lclmono", c.nn("( a + 1 )"), c.nn(f"( ( {LA} + 1 ) + 1 )"),
              le, c.h(CLS("a")))
    s = P.app("lclabs", c.nn("a"), c.nn(f"( {LA} + 1 )"), m)
    out.append(P("ex", s))
    hs = [eqhyp(P, "x", X, CLS("x")) for X in
          (V, "a", "b", AB, LA, "T")]
    P("ltermind", *hs, *out)
    thm("lclself", "Every term ` T ` is closed from ` ( T + 1 ) ` on:  its "
        "free variables have indices below ` T ` .  Proved by induction on "
        "terms with ~ ltermind .  " + CLTXT,
        f"|- ( T e. NN0 -> {CLS('T')} )", P, infra=True,
        dv=dvs5("a b k n u x", "T"))


def lclsub0():
    P = Pf()
    K = (f"( ( T e. NN0 /\\ U e. NN0 /\\ D e. NN0 ) /\\ "
         f"( {CLF('T', '( D + 1 )')} /\\ {CLF('U', '0')} ) )")
    X = "( 0 ( LSub ` T ) U )"

    def fn(c3):
        P = c3.P
        k1 = "( k + 1 )"
        LU = "( ( LLift ` u ) ` 0 )"
        le = c3.add1(c3.h("D <_ k"))
        sp = spec(P, c3.h(rn(CLF("T", "( D + 1 )"))),
                  [(k1, c3.nn(k1)), (LU, c3.nn(LU))])
        e1 = P("mpd", le, sp)
        sp = spec(P, c3.h(rn(CLF("U", "0"))),
                  [("k", c3.nn("k")), ("u", c3.nn("u"))])
        e2 = P("mpd", P("nn0ge0d", c3.nn("k")), sp)
        ss = P.app("lsubsub", c3.nn("T"), c3.nn("U"), c3.nn("u"),
                   c3.nn("0"), c3.nn("k"), P("nn0ge0d", c3.nn("k")))
        ss = P.rw(ss, [e1, e2])
        return P("eqcomd", ss)
    clgoal(P, K, X, "D", fn)
    thm("lclsub0", "Substituting a closed term for the variable 0 in a "
        "term closed from ` ( D + 1 ) ` on gives a term closed from ` D ` "
        "on, see ~ lsubsub .  " + CLTXT,
        f"|- ( {K} -> {CLF(X, 'D')} )", P, infra=True)


def RF(t, F="F", n="n"):
    return (f"A. {n} e. NN0 ( {t} LApp ( LNum ` {n} ) ) {RS} "
            f"( LNum ` ( {F} ` {n} ) )")


def PHI(x):
    return (f"A. t e. NN0 ( ( {CLF('t', x)} /\\ {RF('t')} ) -> "
            f"E. s e. NN0 ( {CLF('s', '0')} /\\ {RF('s')} ) )")


MPC = {"t": "p", "k": "m", "u": "w", "n": "i", "s": "q"}
MPCR = {"q": "s", "m": "k", "w": "u", "i": "n"}


def lamdefcllem():
    P = Pf()
    ph = "F : NN0 --> NN0"
    hs = [eqhyp(P, "x", X, PHI("x")) for X in ("0", "y", "( y + 1 )", "D")]
    body = f"( {CLF('s', '0')} /\\ {RF('s')} )"
    K0 = f"( ( {ph} /\\ t e. NN0 ) /\\ ( {CLF('t', '0')} /\\ {RF('t')} ) )"
    c = C2(P, K0)
    b = exi(P, K0, "s", "NN0", "t", body, c.nn("t"),
            c.h(f"( {CLF('t', '0')} /\\ {RF('t')} )"))
    base = P("ralrimiva", P("ex", b), f=f"( {ph} -> {PHI('0')} )")
    IHr = cbvT(P, PHI("y"), MPC)[0]
    Ks = f"( ( {ph} /\\ y e. NN0 ) /\\ {IHr} )"
    y1 = "( y + 1 )"
    Kt = (f"( ( {Ks} /\\ t e. NN0 ) /\\ ( {CLF('t', y1)} /\\ "
          f"{RF('t')} ) )")
    c = C2(P, Kt)
    N0_ = "( LNum ` 0 )"
    t1 = f"( 0 ( LSub ` t ) {N0_} )"
    cl0 = P.app("lclnum", c.nn("0"), f=CLF(N0_, "0"))
    cl1 = P.app("lclsub0", c.nn("t"), c.nn(N0_), c.nn("y"),
                c.h(CLF("t", y1)), cl0)
    Kv = f"( {Kt} /\\ v e. NN0 )"
    d = C2(P, Kv)
    Fv = "( F ` v )"
    d.reg(Fv, P.app("ffvelcdm", d.h(ph), d.nn("v")))
    Nv = "( LNum ` v )"
    r = spec(P, d.h(RF("t")), [("v", d.nn("v"))])
    r = P.app("lbetassub", r, d.nn("0"), d.nn(N0_))
    e1 = P.app("lsubapp", d.nn("t"), d.nn(Nv), d.nn("0"), d.nn(N0_))
    e2 = P.app("lnumsub", d.nn("v"), d.nn("0"), d.nn(N0_))
    e3 = P.app("lnumsub", d.nn(Fv), d.nn("0"), d.nn(N0_))
    r = P.rw(r, [e1])
    r = P.rw(r, [e2, e3])
    rf = P("ralrimiva", r, f=f"( {Kt} -> {RF(t1, n='v')} )")
    rf = renstep(P, rf, {"v": "i"})
    cl1 = renstep(P, cl1, {"k": "m", "u": "w"})
    sp = spec(P, c.h(IHr), [(t1, c.nn(t1))])
    ex_ = P("mpd", P("jca", cl1, rf), sp)
    ex_ = renstep(P, ex_, MPCR)
    st = P("ralrimiva", P("ex", ex_), f=f"( {Ks} -> {PHI(y1)} )")
    st = renctx(P, st, f"( ( {ph} /\\ y e. NN0 ) /\\ {PHI('y')} )", MPC)
    P("nn0indd", *hs, base, st)
    thm("lamdefcllem", "Lemma for ~ lamdefcl :  a term closed from ` D ` "
        "on that computes ` F ` can be replaced by a closed one.  Proved by "
        "induction on ` D ` , substituting the numeral of zero for the "
        "variable 0, see ~ lclsub0 .  " + CLTXT,
        f"|- ( ( {ph} /\\ D e. NN0 ) -> {PHI('D')} )", P, infra=True,
        dv=dvs5("i k m n p q s t u v w x y", "D F"))


def lamdefcl():
    P = Pf()
    K = "( F : NN0 --> NN0 /\\ F e. LamDef )"
    c = C2(P, K)
    ex_ = P.app("lamdefred", c.h("F : NN0 --> NN0"), c.h("F e. LamDef"),
                f=f"E. t e. NN0 {RF('t')}")
    ex_ = renstep(P, ex_, {"t": "v"})
    Kv = f"( ( {K} /\\ v e. NN0 ) /\\ {RF('v')} )"
    d = C2(P, Kv)
    cs = P.app("lclself", d.nn("v"), f=CLS("v"))
    L = P.app("lamdefcllem", d.h("F : NN0 --> NN0"), d.nn("( v + 1 )"),
              f=PHI("( v + 1 )"))
    sp = spec(P, L, [("v", d.nn("v"))])
    e = P("mpd", P("jca", cs, d.h(RF("v"))), sp)
    e = renstep(P, e, {"s": "t"})
    G = f"E. t e. NN0 ( {CLF('t', '0')} /\\ {RF('t')} )"
    r = P("rexlimdva", P("ex", e), f=f"( {K} -> ( E. v e. NN0 {RF('v')} "
          f"-> {G} ) )")
    P("mpd", ex_, r)
    thm("lamdefcl", "A total lambda definable function is computed by a "
        "closed term, see ~ lamdefred , ~ lclself and ~ lamdefcllem .  "
        + CLTXT, f"|- ( {K} -> {G} )", P, infra=True,
        dv=dvs5("k n s t u v", "F"))


def CDS(A, k):
    return (f"( seq 0 ( ( u e. _V , v e. _V |-> ( LCd ` u ) ) , "
            f"( NN0 X. {{ {A} }} ) ) ` {k} )")




def cdnn(c, A, k):
    """` ( K -> CDS(A, k) e. NN0 ) ` ."""
    e = CDS(A, k)
    if e not in c.nns:
        c.reg(e, c.P.app("lcditercl", c.nn(A), c.nn(k)))
    return c.nns[e]


def lbetasnf():
    P = Pf()
    K = f"( ( A {RS} B /\\ A {RS} C ) /\\ -. C e. dom LBeta )"
    c = C2(P, K)
    cr = P.app("lbetacr", c.h(f"A {RS} B"), c.h(f"A {RS} C"),
               f=f"E. d e. NN0 ( B {RS} d /\\ C {RS} d )")
    Kd = f"( ( {K} /\\ d e. NN0 ) /\\ ( B {RS} d /\\ C {RS} d ) )"
    d = C2(P, Kd)
    e = P.app("rtrclndm", P.a1(Kd, "lbetaex"), P.a1(Kd, "lbetarel"),
              d.h(f"C {RS} d"), d.h("-. C e. dom LBeta"))
    r = P("breqtrrd", d.h(f"B {RS} d"), e)
    r = P("rexlimdva", P("ex", r), f=f"( {K} -> ( E. d e. NN0 ( B {RS} d "
          f"/\\ C {RS} d ) -> B {RS} C ) )")
    P("mpd", cr, r)
    thm("lbetasnf", "If a term reduces to ` B ` and to a normal form "
        "` C ` , then ` B ` reduces to ` C ` .  From ~ lbetacr and ~ "
        "rtrclndm .", f"|- ( {K} -> B {RS} C )", P, infra=True,
        dv=dvs5("d", "A B C"))


def lcditermono():
    P = Pf()
    K = f"A {RS} B"
    tm = f"{CDS('A', 'x')} {RS} {CDS('B', 'x')}"
    hs = [eqhyp(P, "x", X, tm) for X in ("0", "y", "( y + 1 )", "K")]
    c = C2(P, K)
    regab(P, c)
    e0a = P.app("lcditer0", c.nn("A"), f=f"{CDS('A', '0')} = A")
    e0b = P.app("lcditer0", c.nn("B"), f=f"{CDS('B', '0')} = B")
    base = P.rwr(c.h(f"A {RS} B"), subst(tm, "x", "0"), [e0a, e0b])
    Ks = f"( ( {K} /\\ y e. NN0 ) /\\ {subst(tm, 'x', 'y')} )"
    d = C2(P, Ks)
    ih = d.h(subst(tm, "x", "y"))
    bi = P("breqi", P("lparsrtrcl"), f=f"( {CDS('A', 'y')} {RP} "
           f"{CDS('B', 'y')} <-> {CDS('A', 'y')} {RS} {CDS('B', 'y')} )")
    m = P("sylibr", ih, bi)
    m = P.app("lparscdmono", m)
    bi2 = P("breqi", P("lparsrtrcl"), f=f"( ( LCd ` {CDS('A', 'y')} ) {RP} "
            f"( LCd ` {CDS('B', 'y')} ) <-> ( LCd ` {CDS('A', 'y')} ) {RS} "
            f"( LCd ` {CDS('B', 'y')} ) )")
    m = P("sylib", m, bi2)
    sa = P.app("lcditersuc", d.nn("y"), f=f"{CDS('A', '( y + 1 )')} = "
               f"( LCd ` {CDS('A', 'y')} )")
    sb_ = P.app("lcditersuc", d.nn("y"), f=f"{CDS('B', '( y + 1 )')} = "
                f"( LCd ` {CDS('B', 'y')} )")
    st = P.rwr(m, subst(tm, "x", "( y + 1 )"), [sa, sb_])
    ind = P("nn0indd", *hs, base, st)
    thm("lcditermono", "Iterated complete development is monotone for "
        "reduction:  if ` A ` reduces to ` B ` , then the ` K ` -th "
        "iterate of the complete development of ` A ` reduces to that of "
        "` B ` .  Proved by induction from ~ lparscdmono .",
        f"|- ( ( {K} /\\ K e. NN0 ) -> {subst(tm, 'x', 'K')} )", P,
        infra=True, dv=dvs5("u v x y", "A B K"))


def lcditershift():
    P = Pf()
    K = "A e. NN0"
    LA = "( LCd ` A )"
    tm = f"{CDS('A', '( x + 1 )')} = {CDS(LA, 'x')}"
    hs = [eqhyp(P, "x", X, tm) for X in ("0", "y", "( y + 1 )", "K")]
    c = C2(P, K)
    c.reg(LA, P.app("lcdcl", c.nn("A")))
    s1 = P.app("lcditersuc", c.nn("0"), f=f"{CDS('A', '( 0 + 1 )')} = "
               f"( LCd ` {CDS('A', '0')} )")
    s1 = P.rw(s1, [P.app("lcditer0", c.nn("A"), f=f"{CDS('A', '0')} = A")])
    s2 = P.app("lcditer0", c.nn(LA), f=f"{CDS(LA, '0')} = {LA}")
    base = P("eqtr4d", s1, s2)
    Ks = f"( ( {K} /\\ y e. NN0 ) /\\ {subst(tm, 'x', 'y')} )"
    d = C2(P, Ks)
    d.reg(LA, P.app("lcdcl", d.nn("A")))
    y1 = "( y + 1 )"
    a = P.app("lcditersuc", d.nn(y1), f=f"{CDS('A', f'( {y1} + 1 )')} = "
              f"( LCd ` {CDS('A', y1)} )")
    a = P.rw(a, [d.h(subst(tm, "x", "y"))])
    b = P.app("lcditersuc", d.nn("y"), f=f"{CDS(LA, y1)} = "
              f"( LCd ` {CDS(LA, 'y')} )")
    st = P("eqtr4d", a, b)
    P("nn0indd", *hs, base, st)
    thm("lcditershift", "The ` ( K + 1 ) ` -th iterate of the complete "
        "development of ` A ` is the ` K ` -th iterate for the complete "
        "development of ` A ` .", f"|- ( ( {K} /\\ K e. NN0 ) -> "
        f"{subst(tm, 'x', 'K')} )", P, infra=True,
        dv=dvs5("u v x y", "A K"))


lbetasnf()
lcditermono()
lcditershift()
lclself()
lclsub0()
lamdefcllem()
lamdefcl()
lbetasubinv()
lbetassubinv()
lclbetas()
lclcd()
lllem()
lcllift()


# ---------------------------------------------------------------------------
# Complete development of explicit terms.

EXTRA["LCd"] = lambda c, A: c.P.app("lcdcl", c.nn(A))

def notabs(c, t):
    """` ( K -> -. E. a e. NN0 R(t) = ( LAbs ` a ) ) ` for a variable or
    an application ` t ` ."""
    P = c.P
    X = R(t)
    Ka = f"( {c.K} /\\ a e. NN0 )"
    d = C2(P, Ka)

    def inh(e):
        return P("adantr", c.nn(e), f=f"( {Ka} -> {e} e. NN0 )")
    if t[0] == "v":
        ne = P.app("lvarneabs", d.nn(str(t[1])), d.nn("a"))
    else:
        ne = P.app("lappneabs", inh(R(t[1])), inh(R(t[2])), d.nn("a"))
    n = P("neneqd", ne)
    return P("nrexdv", n, f=f"( {c.K} -> -. E. a e. NN0 {X} = "
             f"( LAbs ` a ) )")


CDFIX = {}     # rendered term -> label of ` ( LCd ` X ) = X `


def cdm(c, t):
    """Proves ` ( K -> ( LCd ` t ) = t' ) ` structurally, for terms whose
    applications have no abstraction on the left.  Opaque parts give
    ` ( LCd ` X ) ` .  Returns ` (t', step) ` ."""
    P = c.P
    X = R(t)
    if X in CDFIX:
        return t, P.a1(c.K, CDFIX[X])
    lk = lookup(c, "cdf", X)
    if lk is not None:
        return t, lk
    k = t[0]
    if k == "v":
        return t, P.app("lcdvar", c.nn(str(t[1])))
    if k == "num":
        return t, P.app("lcdnf", c.nn(X), P.app("lnumnf", c.nn(t[1])))
    if k == "abs":
        s = P.app("lcdabs", c.nn(R(t[1])))
        a2, e = cdm(c, t[1])
        if e is not None:
            s = P.rw(s, [e])
        return ("abs", a2), s
    if k == "app":
        f = expand(t[1])
        if f[0] == "abs":
            return ("raw", f"( LCd ` {X} )"), None
        s = P.app("lcdapp", c.nn(R(t[1])), c.nn(R(t[2])), notabs(c, f))
        a2, ea = cdm(c, t[1])
        b2, eb = cdm(c, t[2])
        es = [e for e in (ea, eb) if e is not None]
        if es:
            s = P.rw(s, es)
        return ("app", a2, b2), s
    if k == "c":
        t2 = expand(t)
        if t2 is not t:
            a2, s = cdm(c, t2)
            return a2, s
    return ("raw", f"( LCd ` {X} )"), None


def cdfix(name, label, text):
    """Proves ` ( LCd ` X ) = X ` for a literal combinator."""
    P = Pf()
    c = C2(P, "T.")
    t = COMB[name]["tree"]
    t2, s = cdm(c, t)
    assert R(t2) == R(t), (R(t2), R(t))
    P("mptru", s)
    X = R(("c", name))
    thm(label, text, f"|- ( LCd ` {X} ) = {X}", P, infra=True)
    CDFIX[X] = label


# ---------------------------------------------------------------------------
# The call of a term on a numeral with a variable at the head.

CAt = ab(("app", v(1), ab(("app", v(1), ab(("app", v(1),
                                              apl(v(2), v(1), v(0))), 2)))),
         2)
CBt = ab(("app", v(0), num("0")))
defcomb("CALLA", CAt, "lclcalla")
defcomb("CALLB", CBt, "lclcallb")
CA, CB = cmb("CALLA"), cmb("CALLB")


def Yt(e):
    return ab(("app", v(0), num(e)))


def NC(f, x):
    """The call ` ( ( ( x LApp A ) LApp B ) LApp f ) ` ."""
    return apl(x, CA, CB, f)


def lcallstep():
    P = Pf()
    K = "N e. NN0"
    c = C2(P, K)
    r = Red(c, ("app", CA, Yt("N")))
    r.beta()
    r.beta("B")
    r.beta("B")
    S_ = SEQ
    r.at("BRBBR", lambda t: (raw(f"( {S_} ` N )"), P.app(
        "lnumvarred", c.nn("N"), h=[eqseq(P)])))
    s = r.done()
    e1 = P.app("lnumbodysuc", c.nn("N"), h=[eqseq(P)])
    e1 = P("eqcomd", e1)
    s = P.rw(s, [e1])
    e2 = P("eqcomd", lnumv(c, "( N + 1 )"))
    s = P.rw(s, [e2])
    thm("lcallstep", "The term ` A ` = lambda g k . g ( lambda m . k ( SUC m "
        ") ) maps lambda k . k N to lambda k . k ( N + 1 ) , up to "
        "reduction, with the successor written out as in ~ lnumsucred .",
        f"|- ( {K} -> {P.cons(s)} )", P, infra=True,
        dv=["$d x y N $."])


def lnumcall():
    P = Pf()
    K = "( N e. NN0 /\\ F e. NN0 )"
    c = C2(P, K)
    t = ("app", apl(num("N"), CA, CB), raw("F"))
    r = Red(c, t)
    Yb = R(Yt("z"))

    def fix0(c, e):
        return e

    def fixN(c, e):
        return e

    def stepfn(c2, Ym):
        P = c2.P
        red = P.app("lcallstep", c2.nn("i"))
        ei = ycl(c2, Ym, Yb, "i")
        ei1 = ycl(c2, Ym, Yb, "( i + 1 )")
        return P.rwr(red, f"( {R(CA)} LApp ( {Ym} ` i ) ) {RS} "
                     f"( {Ym} ` ( i + 1 ) )", [ei, ei1])
    iterate(r, "L", Yb, fix0, fixN, stepfn)
    r.beta()
    s = r.done()
    thm("lnumcall", "The numeral of ` N ` applied to the terms ` A ` of "
        "~ lcallstep and ` B ` = lambda k . k 0 and then to ` F ` reduces "
        "to ` F ` applied to the numeral of ` N ` .  Proved with ~ "
        "literred .", f"|- ( {K} -> {P.cons(s)} )", P, infra=True,
        dv=["$d i z N $.", "$d i z F $."])


def lnumcall2():
    P = Pf()
    K = f"( ( Y {RS} ( LNum ` N ) /\\ N e. NN0 ) /\\ F e. NN0 )"
    c = C2(P, K)
    regab(P, c, "Y", "( LNum ` N )")
    s = c.h(f"Y {RS} ( LNum ` N )")
    for x in (R(CA), R(CB), "F"):
        s = P.app("lbetasapp1", s, c.nn(x))
    s2 = P.app("lnumcall", c.nn("N"), c.nn("F"))
    s = P.app("lbetastr", s, s2)
    thm("lnumcall2", "A term that reduces to the numeral of ` N ` , applied "
        "to the terms ` A ` and ` B ` of ~ lnumcall and then to ` F ` , "
        "reduces to ` F ` applied to the numeral of ` N ` .",
        f"|- ( {K} -> {P.cons(s)} )", P, infra=True)


clthm("CALLA", "The term ` A ` of ~ lcallstep is closed.")
clthm("CALLB", "The term ` B ` = lambda k . k 0 of ~ lnumcall is closed.")
cdfix("CALLA", "lcdcalla", "The complete development does not change the "
      "term ` A ` of ~ lcallstep , which is a normal form.")
cdfix("CALLB", "lcdcallb", "The complete development does not change the "
      "term ` B ` = lambda k . k 0 of ~ lnumcall .")
lcallstep()
lnumcall()
lnumcall2()


# ---------------------------------------------------------------------------
# The search loop, in deduction form.  ` P ` and ` Q ` stand for the terms
# ` A ` and ` B ` of ~ lnumcall , given by their properties.

CALL = (f"A. a e. NN0 A. f e. NN0 ( ( ( ( LNum ` a ) LApp P ) LApp Q ) "
        f"LApp f ) {RS} ( f LApp ( LNum ` a ) )")
PQTXT = ("Here ` P ` and ` Q ` are closed terms fixed by the complete "
         "development such that the numeral of ` a ` applied to ` P ` , ` Q "
         "` and ` f ` reduces to ` f ` applied to the numeral of ` a ` , "
         "for example the terms of ~ lnumcall .")


class D(C2):
    """A deduction context:  ` K ` is ` ph ` with hypotheses, or
    ` ( parent /\\ extra ) ` ; facts of the parent are weakened."""

    def __init__(self, P, K, parent=None, hyps=None, extra=None):
        C2.__init__(self, P, K)
        self.parent = parent
        self.hy = dict(hyps or {})
        self.extra = extra
        self.hc = {}

    def sub(self, extra):
        return D(self.P, f"( {self.K} /\\ {extra} )", parent=self,
                 extra=extra)

    def up(self, s):
        return self.P("adantr", s, f=f"( {self.K} -> {self.P.cons(s)} )")

    def h(self, conj):
        if conj in self.hc:
            return self.hc[conj]
        if conj in self.hy:
            r = self.hy[conj]
        elif self.extra is not None and find(wff(self.extra),
                                             wff(conj)) is not None:
            r = self.P.hyp(self.K, conj)
        elif self.parent is not None:
            r = self.up(self.parent.h(conj))
        else:
            raise Fail(f"no hypothesis {conj}")
        self.hc[conj] = r
        return r

    def nn(self, e):
        if e in self.nns:
            return self.nns[e]
        if f"{e} e. NN0" in self.hy:
            return self.reg(e, self.hy[f"{e} e. NN0"])
        anc = self.parent
        depth = 1
        while anc is not None:
            if e in anc.nns:
                s = anc.nns[e]
                chain = []
                cur = self
                while cur is not anc:
                    chain.append(cur)
                    cur = cur.parent
                for cx in reversed(chain):
                    s = cx.up(s)
                    cx.nns[e] = s
                return s
            anc = anc.parent
        return C2.nn(self, e)

    def split(self, cond, fa, fb):
        a = fa(self.sub(cond))
        b = fb(self.sub(f"-. {cond}"))
        return self.P("pm2.61dan", a, b)


def LDV(cl):
    cs = [x for x in cl.split() if x in "P Q E G R V".split()]
    os_ = [x for x in cl.split() if x not in cs]
    return dvs5("a f k u m w", " ".join(cs) + " ph") + dvs5("a f",
                                                          " ".join(os_))


def fact(c, f):
    """Proves ` ( K -> f ) ` from the registrations of the context."""
    t = wff(f)
    if t[0] == "wcel" and rd(t[1]["B"]) == "NN0":
        return c.nn(rd(t[1]["A"]))
    if t[0] == "wral" and rd(t[1]["x"]) == "k":
        X = rd(t[1]["ph"][1]["ph"][1]["ps"][1]["B"])
        if f == CLF(X, "0"):
            cs = clstep(c, totree(X))
            if cs is not None:
                return cs
    if t[0] == "wceq" and rd(t[1]["A"]) == LC(rd(t[1]["B"])):
        if rd(t[1]["B"]) in CDFIX:
            return c.P.a1(c.K, CDFIX[rd(t[1]["B"])])
        lk = lookup(c, "cdf", rd(t[1]["B"]))
        if lk is not None:
            return lk
    return c.h(f)


def use(c, label, sub, given=None, f=None):
    """Applies a deduction lemma with hypotheses ` ( ph -> X ) ` ,
    substituting class variables by ` sub ` ."""
    given = given or {}
    steps = []
    for h in DB.asserts[label][0]:
        if h[0] != "e":
            continue
        name = h[1].split(".")[-1]
        if name in given:
            steps.append(given[name])
            continue
        toks = h[2][1:]
        assert toks[:3] == ["(", "ph", "->"], (label, toks)
        body = " ".join(sub.get(x, x) for x in toks[3:-1])
        steps.append(fact(c, body))
    if f is None:
        st = DB.asserts[label][1]
        f = " ".join(c.K if x == "ph" else sub.get(x, x) for x in st[1:])
    return c.P(label, *steps, f=f)


def dthm(label, text, hyps, build, dv, concl=None):
    """A theorem in deduction form with hypotheses ` ( ph -> X ) ` ."""
    P = Pf(hyps=[(n, f"|- ( ph -> {x} )") for n, x in hyps])
    c = D(P, "ph", hyps={x: n for n, x in hyps})
    s = build(c)
    if concl is None:
        concl = f"|- ( ph -> {P.cons(s)} )"
    thm(label, text, concl, P, hyps=[(n, f"|- ( ph -> {x} )")
                                     for n, x in hyps],
        infra=True, dv=dv)


def setpq(c):
    """Registers the properties of ` P ` and ` Q ` ."""
    cdf = c.__dict__.setdefault("cdf", {})
    for X in ("P", "Q"):
        c.nn(X)
        regcl(c, X)
        cdf[X] = c.h(f"( LCd ` {X} ) = {X}")
    return c


HPQ = [("p1", "P e. NN0"), ("p2", CLF("P", "0")), ("p3", "( LCd ` P ) = P"),
       ("q1", "Q e. NN0"), ("q2", CLF("Q", "0")), ("q3", "( LCd ` Q ) = Q"),
       ("ca", CALL)]
HEGR = [("e1", "E e. NN0"), ("e5", CLF("E", "0")), ("g1", "G e. NN0"),
        ("g2", CLF("G", "0")), ("r1", "R e. NN0"), ("r2", CLF("R", "0"))]
HALL = HPQ + HEGR


def NCq(f, x):
    return apl(x, raw("P"), raw("Q"), f)


def Wt(E, G, R_):
    K_ = ab(apl(apl(v(2), v(2)), NCq(G, v(1))))
    return ab(apl(NCq(E, v(0)), K_, NCq(R_, v(0))), 2)


def BIt(E, G, R_, V, Y):
    K_ = ab(apl(V, NCq(G, ("lift", Y, 0))))
    return apl(NCq(E, Y), K_, NCq(R_, Y))


def LC(x):
    return f"( LCd ` {x} )"


WE = Wt(raw("E"), raw("G"), raw("R"))
WS = Wt(raw(LC("E")), raw(LC("G")), raw(LC("R")))


def setcomps(c, depth=2, xs=("E", "G", "R")):
    """Registers closedness of ` E ` , ` G ` , ` R ` and of their iterated
    complete developments."""
    P = c.P
    for X in xs:
        regcl(c, X)
        cur = X
        for _ in range(depth):
            nxt = LC(cur)
            c.nn(nxt)
            regcl(c, nxt, P.app("lclcd", c.nn(cur), clstep(c, raw(cur)),
                                f=CLF(nxt, "0")))
            cur = nxt
    return c


def lloopcdw():
    def build(c):
        setpq(c)
        return cdm(c, WE)[1]
    dthm("lloopcdw", "The complete development of the loop term ` W ` built "
         "from ` E ` , ` G ` and ` R ` is the loop term built from their "
         "complete developments:  every application in it has a variable "
         "at the head.  " + PQTXT, HALL, build, LDV("P Q E G R"))


def cd1(c, W):
    """` ( K -> ( LCd ` ( W LApp W ) ) = ( LAbs ` BODY' ) ) ` ."""
    P = c.P
    body = W[1]
    s = P.app("lcdbeta", c.nn(R(body)), c.nn(R(W)))
    b2, e1 = cdm(c, body)
    e2 = use(c, "lloopcdw", {})
    W2 = WS
    s = P.rw(s, [e1, e2])
    r, e3 = sbm(c, b2, 0, W2)
    return r, P.rw(s, [e3])


def lloopcd1():
    def build(c):
        setcomps(setpq(c), 1)
        return cd1(c, WE)[1]
    dthm("lloopcd1", "The complete development of the self application of "
         "the loop term ` W ` of ~ lloopcdw , for closed ` E ` , ` G ` and "
         "` R ` :  the first beta step of the self application, with all "
         "parts developed.  " + PQTXT, HALL, build, LDV("P Q E G R"))


HYX = [("y1", f"Y {RS} ( LNum ` X )"), ("x1", "X e. NN0")]


def lloopcall():
    def build(c):
        P = c.P
        s = c.h(f"Y {RS} ( LNum ` X )")
        for x in ("P", "Q", "F"):
            s = P.app("lbetasapp1", s, c.nn(x))
        s2 = spec(P, c.h(CALL), [("X", c.nn("X")), ("F", c.nn("F"))])
        return P.app("lbetastr", s, s2)
    dthm("lloopcall", "A term that reduces to the numeral of ` X ` , "
         "applied to ` P ` , ` Q ` and ` F ` , reduces to ` F ` applied to "
         "the numeral of ` X ` .  " + PQTXT,
         [("p1", "P e. NN0"), ("q1", "Q e. NN0"), ("ca", CALL)] + HYX +
         [("f1", "F e. NN0")], build, LDV("P Q X Y F"))


def callred(c, Y, X, F, ys=None):
    """` ( K -> NC(F, Y) RS ( F LApp ( LNum ` X ) ) ) ` ."""
    g = {"y1": ys} if ys is not None else {}
    return use(c, "lloopcall", {"Y": Y, "X": X, "F": F}, g)


def lloopcd2():
    def build(c):
        P = c.P
        setcomps(setpq(c), 2)
        WW = apl(WE, WE)
        a = ("app", WW, raw("Y"))
        s1 = P.app("lcdapp", c.nn(R(WW)), c.nn("Y"), notabs(c, WW))
        r1, e = cd1(c, WE)
        s1 = P.rw(s1, [e])
        Ys = LC("Y")
        s1 = P("fveq2d", s1, f=f"( {c.K} -> ( LCd ` ( LCd ` {R(a)} ) ) = "
               f"( LCd ` ( {R(r1)} LApp {Ys} ) ) )")
        body = r1[1]
        s2 = P.app("lcdbeta", c.nn(R(body)), c.nn(Ys))
        b2, e2 = cdm(c, body)
        Yss = LC(Ys)
        s2 = P.rw(s2, [e2])
        WSW = R(apl(WS, WS))
        regcl(c, LC(WSW), P.app("lclcd", c.nn(WSW), clstep(c, apl(WS, WS)),
                                f=CLF(LC(WSW), "0")))
        r3, e3 = sbm(c, b2, 0, raw(Yss))
        s2 = P.rw(s2, [e3])
        want = BIt(raw(LC(LC("E"))), raw(LC(LC("G"))), raw(LC(LC("R"))),
                   raw(LC(WSW)), raw(Yss))
        assert R(r3) == R(want), (R(r3), R(want))
        return P("eqtrd", s1, s2)
    dthm("lloopcd2", "Two complete developments of the self application "
         "of the loop term ` W ` of ~ lloopcdw applied to ` Y ` :  the "
         "result calls the developed test term on ` Y ` and selects between "
         "the developed self application, applied to the call of the step "
         "term, and the call of the output term.  " + PQTXT,
         HALL + [("y1", "Y e. NN0")], build, LDV("P Q E G R Y"))


def lloopbeta():
    def build(c):
        setcomps(setpq(c), 0)
        r = Red(c, apl(WE, WE, raw("Y")))
        r.beta("L")
        r.beta()
        want = BIt(raw("E"), raw("G"), raw("R"), apl(WE, WE), raw("Y"))
        assert R(r.cur) == R(want), (R(r.cur), R(want))
        return r.done()
    dthm("lloopbeta", "Two beta steps of the self application of the loop "
         "term ` W ` of ~ lloopcdw applied to ` Y ` .  " + PQTXT,
         HALL + [("y1", "Y e. NN0")], build, LDV("P Q E G R Y"))


def BIs(V="V"):
    return BIt(raw("E"), raw("G"), raw("R"), raw(V), raw("Y"))


HSEL = HPQ + [("e1", "E e. NN0"), ("g1", "G e. NN0"), ("g2", CLF("G", "0")),
              ("r1", "R e. NN0"), ("v1", "V e. NN0"), ("v2", CLF("V", "0"))]


def lloopsel():
    def build(c):
        P = c.P
        setpq(c)
        regab(P, c, "Y", HX)
        regcl(c, "G")
        regcl(c, "V")
        c.reg("C", P.app("nnnn0", c.h("C e. NN")))
        t = BIs()
        r = Red(c, t)
        n1 = callred(c, "Y", "X", "E")
        n1 = P.app("lbetastr", n1, c.h(f"( E LApp ( LNum ` X ) ) {RS} "
                                       f"( LNum ` C )"))
        r.step("LL", n1)
        Kt = R(t[1][2])
        Et = R(t[2])
        TS = iterseq(Kt, Et)
        hT = eqid(P, TS)
        b = P.app("lnumbeta2", c.nn("C"), c.nn(Kt), c.nn(Et), h=[hT])
        r.step("", b)
        c1 = "( C - 1 )"
        c.reg(c1, P.app("nnm1nn0", c.h("C e. NN")))
        TC1 = f"( {TS} ` {c1} )"
        c.reg(TC1, P.app("lappitercl", c.nn(c1), c.nn(Kt), c.nn(Et),
                         h=[hT]))
        su = P.app("lappitersuc", c.nn(c1), h=[hT])
        su = P.rw(su, [P("npcand", c.cc("C"), c.cc("1"))])
        r.rw([su])
        r.beta()
        return r.done()
    dthm("lloopsel", "Selection in the loop:  if ` Y ` reduces to the "
         "numeral of ` X ` and the test term ` E ` maps it to a positive "
         "numeral, the body of the loop, see ~ lloopbeta , reduces to "
         "` V ` applied to the call of the step term ` G ` on ` Y ` .  "
         + PQTXT, HSEL + HYX + [("hc1", f"( E LApp ( LNum ` X ) ) {RS} "
                                f"( LNum ` C )"), ("hc2", "C e. NN")],
         build, LDV("P Q E G R V X Y C") +
         ["$d x y C E G P Q R V X Y ph $."])


def lloophalt():
    def build(c):
        P = c.P
        setpq(c)
        regab(P, c, "Y", HX)
        t = BIs()
        r = Red(c, t)
        n1 = callred(c, "Y", "X", "E")
        n1 = P.app("lbetastr", n1, c.h(f"( E LApp ( LNum ` X ) ) {RS} "
                                       f"( LNum ` 0 )"))
        r.step("LL", n1)
        r.lem("", "lfalsered", R(r.cur[1][2]), R(r.cur[2]))
        r.step("", callred(c, "Y", "X", "R"))
        return r.done()
    dthm("lloophalt", "Halting of the loop:  if ` Y ` reduces to the "
         "numeral of ` X ` and the test term ` E ` maps it to the numeral "
         "of zero, the body of the loop of ~ lloopsel reduces to the output "
         "term ` R ` applied to the numeral of ` X ` .  " + PQTXT,
         HSEL + HYX + [("hc1", f"( E LApp ( LNum ` X ) ) {RS} "
                       f"( LNum ` 0 )")], build, LDV("P Q E G R V X Y"))


def COMP(e, F, n="n"):
    return RF(e, F, n)


def lcompcd():
    P = Pf()
    K = f"( ( F : NN0 --> NN0 /\\ E e. NN0 ) /\\ {COMP('E', 'F')} )"
    Kn = f"( {K} /\\ l e. NN0 )"
    c = C2(P, Kn)
    Fn = "( F ` l )"
    c.reg(Fn, P.app("ffvelcdm", c.h("F : NN0 --> NN0"), c.nn("l")))
    r = spec(P, c.h(COMP("E", "F")), [("l", c.nn("l"))])
    a = P.app("lbetasapp1", P.app("lbetascd", c.nn("E")),
              c.nn("( LNum ` l )"))
    s = P.app("lbetasnf", a, r, P.app("lnumnf", c.nn(Fn)))
    s = P("ralrimiva", s, f=f"( {K} -> {COMP(LC('E'), 'F', 'l')} )")
    renstep(P, s, {"l": "n"})
    thm("lcompcd", "If a term computes the total function ` F ` on "
        "numerals, so does its complete development, see ~ lbetasnf .",
        f"|- ( {K} -> {COMP(LC('E'), 'F')} )", P, infra=True)


HX = "( LNum ` X )"


def lloopconv():
    def build(c):
        P = c.P
        setcomps(setpq(c), 0)
        WW = apl(WE, WE)
        clstep(c, WW)
        xr = P.app("lbetasrefl", c.nn(HX))
        b = use(c, "lloopbeta", {"Y": HX})
        sel = use(c, "lloopsel", {"V": R(WW), "Y": HX}, {"y1": xr})
        s = P.app("lbetastr", b, sel)
        n = callred(c, HX, "X", "G", xr)
        n = P.app("lbetastr", n, c.h(f"( G LApp {HX} ) {RS} ( LNum ` D )"))
        n = P.app("lbetasapp2", n, c.nn(R(WW)))
        return P.app("lbetastr", s, n)
    dthm("lloopconv", "One round of the loop:  if the test term maps the "
         "numeral of ` X ` to a positive numeral, the self application of "
         "the loop term applied to the numeral of ` X ` reduces to the self "
         "application applied to the numeral computed by the step term "
         "` G ` .  " + PQTXT, HALL + [("x1", "X e. NN0"),
         ("hc1", f"( E LApp {HX} ) {RS} ( LNum ` C )"), ("hc2", "C e. NN"),
         ("d1", f"( G LApp {HX} ) {RS} ( LNum ` D )")], build,
         LDV("P Q E G R X C D"))


def lloopout():
    def build(c):
        P = c.P
        setcomps(setpq(c), 0)
        WW = apl(WE, WE)
        xr = P.app("lbetasrefl", c.nn(HX))
        b = use(c, "lloopbeta", {"Y": HX})
        h = use(c, "lloophalt", {"V": R(WW), "Y": HX}, {"y1": xr})
        s = P.app("lbetastr", b, h)
        return P.app("lbetastr", s, c.h(f"( R LApp {HX} ) {RS} "
                                        f"( LNum ` D )"))
    dthm("lloopout", "End of the loop:  if the test term maps the numeral "
         "of ` X ` to the numeral of zero, the self application of the "
         "loop term applied to the numeral of ` X ` reduces to the numeral "
         "computed by the output term ` R ` .  " + PQTXT,
         HALL + [("x1", "X e. NN0"),
                 ("hc1", f"( E LApp {HX} ) {RS} ( LNum ` 0 )"),
                 ("d1", f"( R LApp {HX} ) {RS} ( LNum ` D )")], build,
         LDV("P Q E G R X D"))


def cd2red(c, F):
    """` ( K -> F RS ( LCd ` ( LCd ` F ) ) ) ` ."""
    P = c.P
    a = P.app("lbetascd", c.nn(F))
    b = P.app("lbetascd", c.nn(LC(F)))
    return P.app("lbetastr", a, b)


def lloopdivstep():
    def build(c):
        P = c.P
        setcomps(setpq(c), 2)
        nfX = P.app("lnumnf", c.nn("X"))
        Yss = LC(LC("Y"))
        regab(P, c, "Y", HX)
        ynf = P.app("lbetasnf", cd2red(c, "Y"), c.h(f"Y {RS} {HX}"), nfX)
        c.reg("C", P.app("nnnn0", c.h("C e. NN")))
        fr = {}
        for F, Cv in (("E", "C"), ("G", "D")):
            a = P.app("lbetasapp1", cd2red(c, F), c.nn(HX))
            fr[F] = P.app("lbetasnf", a, c.h(f"( {F} LApp {HX} ) {RS} "
                                            f"( LNum ` {Cv} )"),
                          P.app("lnumnf", c.nn(Cv)))
        eq = use(c, "lloopcd2", {})
        WSW = R(apl(WS, WS))
        V = LC(WSW)
        regcl(c, V, P.app("lclcd", c.nn(WSW), clstep(c, apl(WS, WS)),
                          f=CLF(V, "0")))
        Ess, Gss, Rss = LC(LC("E")), LC(LC("G")), LC(LC("R"))
        sel = use(c, "lloopsel", {"E": Ess, "G": Gss, "R": Rss, "V": V,
                                  "Y": Yss}, {"y1": ynf, "hc1": fr["E"]})
        s1 = P("eqbrtrd", eq, sel)
        NCg = R(NCq(raw(Gss), raw(Yss)))
        ap = apl(WS, WS)
        ce = P.app("lcdapp", c.nn(WSW), c.nn(NCg), notabs(c, ap))
        r2 = P.app("lbetasapp2", P.app("lbetascd", c.nn(NCg)), c.nn(V))
        r2 = P("breqtrrd", r2, ce)
        s1 = P.app("lbetastr", s1, r2)
        n = callred(c, Yss, "X", Gss, ynf)
        n = P.app("lbetastr", n, fr["G"])
        return P("jca", s1, n)
    dthm("lloopdivstep", "The divergence step of the loop:  if ` Y ` "
         "reduces to the numeral of ` X ` and the test term maps it to a "
         "positive numeral, then two complete developments of the self "
         "application of the loop term ` W ` applied to ` Y ` reduce to "
         "one complete development of the self application of the "
         "developed loop term applied to a term that reduces to the "
         "numeral computed by the step term.  " + PQTXT,
         HALL + HYX + [("hc1", f"( E LApp {HX} ) {RS} ( LNum ` C )"),
                       ("hc2", "C e. NN"),
                       ("d1", f"( G LApp {HX} ) {RS} ( LNum ` D )"),
                       ("d2", "D e. NN0")], build,
         LDV("P Q E G R X Y C D"))


lloopcdw()
lloopcd1()
lloopcall()
lloopcd2()
lloopbeta()
lloopsel()
lloophalt()
lcompcd()
lloopconv()
lloopout()
lloopdivstep()


# ---------------------------------------------------------------------------
# Divergence by induction on the number of complete developments.

def ITs(A, k, S="S"):
    return (f"( seq 0 ( ( u e. _V , v e. _V |-> ( {S} ` u ) ) , "
            f"( NN0 X. {{ {A} }} ) ) ` {k} )")


def SEQwz(A, S="S"):
    return (f"seq 0 ( ( w e. _V , z e. _V |-> ( {S} ` w ) ) , "
            f"( NN0 X. {{ {A} }} ) )")


def SEQuv(A, S="S"):
    return (f"seq 0 ( ( u e. _V , v e. _V |-> ( {S} ` u ) ) , "
            f"( NN0 X. {{ {A} }} ) )")


def itcv(P, C, A):
    e = P("itercbvwz", f=f"{SEQwz(A)} = {SEQuv(A)}")
    return P("a1i", e, f=f"( {C} -> {SEQwz(A)} = {SEQuv(A)} )")


def ITw(k, A="X"):
    return f"( {SEQwz(A)} ` {k} )"


def wzeq(c, k, A="X"):
    """` ( K -> ITw(k) = ITs(A, k) ) ` ."""
    P = c.P
    return P("fveq1d", itcv(P, c.K, A), f=f"( {c.K} -> {ITw(k, A)} = "
             f"{ITs(A, k)} )")


def lloopiter():
    P = Pf()
    K = "X e. V"
    s = P("priterwz0", f=f"( {K} -> ( {SEQwz('X')} ` 0 ) = X )")
    P.rw(s, [itcv(P, K, "X")])
    thm("lloopiter0", "The iteration of ` S ` from ` X ` , written as in ~ "
        "df-klnf , starts at ` X ` , see ~ priterwz0 .",
        f"|- ( {K} -> {ITs('X', '0')} = X )", P,
        dv=dvs5("u v w z", "S X V"))
    P = Pf()
    K = "K e. NN0"
    s = P("priterwzsuc", f=f"( {K} -> ( {SEQwz('X')} ` ( K + 1 ) ) = "
          f"( S ` ( {SEQwz('X')} ` K ) ) )")
    P.rw(s, [itcv(P, K, "X")])
    thm("lloopitersuc", "The successor step of the iteration of ` S ` "
        "written as in ~ df-klnf , see ~ priterwzsuc .",
        f"|- ( {K} -> {ITs('X', '( K + 1 )')} = ( S ` {ITs('X', 'K')} ) )",
        P, dv=dvs5("u v w z", "S X K"))
    P = Pf()
    K = "( S : NN0 --> NN0 /\\ X e. NN0 /\\ K e. NN0 )"
    s = P("priterwzcl", f=f"( {K} -> ( {SEQwz('X')} ` K ) e. NN0 )")
    P.rw(s, [itcv(P, K, "X")])
    thm("lloopitercl", "The iteration of ` S ` written as in ~ df-klnf "
        "stays in ` NN0 ` , see ~ priterwzcl .",
        f"|- ( {K} -> {ITs('X', 'K')} e. NN0 )", P,
        dv=dvs5("u v w z", "S X K"))


def notnum(c, s, m):
    """From ` ( K -> X = ( A LApp B ) ) ` get
    ` ( K -> -. X = ( LNum ` m ) ) ` ."""
    P = c.P
    t = P.imp(s)[1]
    X = rd(t[1]["A"])
    ab_ = t[1]["B"]
    A_, B_ = rd(ab_[1]["A"]), rd(ab_[1]["B"])
    lv = lnumv(c, m)
    body = rd(P.imp(lv)[1][1]["B"])
    inner = body[len("( LAbs ` "):-2]
    c.reg(inner, P.app("labscl", P.app("lnumbodycl", c.nn(m),
                                       h=[eqseq(P)])))
    ne = P.app("lappneabs", c.nn(A_), c.nn(B_), c.nn(inner))
    ne = P.rwr(ne, f"( {A_} LApp {B_} ) =/= ( LNum ` {m} )", [lv])
    ne = P.rwr(ne, f"{X} =/= ( LNum ` {m} )", [s])
    return P("neneqd", ne)


def AT(e, g, r, t):
    W = Wt(raw(e), raw(g), raw(r))
    return R(apl(W, W, raw(t)))


def FAMf(e, g, r, t, i):
    return (f"( ( {CLF(e, '0')} /\\ {CLF(g, '0')} /\\ {CLF(r, '0')} ) /\\ "
            f"( {COMP(e, 'H')} /\\ {COMP(g, 'S')} ) /\\ {t} {RS} "
            f"( LNum ` {ITs('X', i)} ) )")


def PSI(x):
    return (f"A. i e. NN0 A. e e. NN0 A. g e. NN0 A. r e. NN0 A. t e. NN0 "
            f"( {FAMf('e', 'g', 'r', 't', 'i')} -> A. m e. NN0 -. "
            f"{CDS(AT('e', 'g', 'r', 't'), x)} = ( LNum ` m ) )")


HNH = f"A. j e. NN0 ( H ` {ITs('X', 'j')} ) =/= 0"
HDIV = HPQ + [("h1", "H : NN0 --> NN0"), ("h2", "S : NN0 --> NN0"),
              ("x1", "X e. NN0"), ("h3", HNH)]
MPD = {"i": "p", "e": "q", "g": "w", "r": "y", "t": "d", "m": "h"}
QV5 = ["i", "e", "g", "r", "t"]
DIVDV = dvs5("a d e f g h i j k m n p q t u v w y", "P Q H S X ph") + \
    ["$d r a d e f g h i j k m n p q t u v w y $.",
     "$d r P Q H S X ph $.", "$d z a d e f g h i j k m n p q r t u v w y $."]


def specn(P, c, ral, vals):
    for val in vals:
        t = P.imp(ral)[1]
        v1 = rd(t[1]["x"])
        body = rd(t[1]["ph"])
        h = eqhyp(P, v1, val, body)
        ral = P("rspcdva", h, ral, c.nn(val))
    return ral


def divbody(c, x, inner):
    """Proves ` ( K -> PSI(x) ) ` from ` inner(c7) ` proving
    ` -. CDS(a, x) = ( LNum ` m ) ` under the quantifier contexts."""
    P = c.P
    cs = [c]
    for q in QV5:
        cs.append(cs[-1].sub(f"{q} e. NN0"))
    c6 = cs[-1].sub(FAMf("e", "g", "r", "t", "i"))
    c7 = c6.sub("m e. NN0")
    s = inner(c7)
    a = AT("e", "g", "r", "t")
    s = P("ralrimiva", s, f=f"( {c6.K} -> A. m e. NN0 -. {CDS(a, x)} = "
          f"( LNum ` m ) )")
    s = P("ex", s)
    for q in reversed(QV5):
        s = P("ralrimiva", s)
    return s


HST = [("z1", "z e. NN0"), ("i1", "i e. NN0"), ("e1", "e e. NN0"),
       ("e5", CLF("e", "0")), ("g1", "g e. NN0"), ("g2", CLF("g", "0")),
       ("r1", "r e. NN0"), ("r2", CLF("r", "0")), ("e6", COMP("e", "H")),
       ("g3", COMP("g", "S")), ("t1", f"t {RS} ( LNum ` {ITs('X', 'i')} )"),
       ("m1", "m e. NN0")]


def lloopdivst():
    a = AT("e", "g", "r", "t")
    z1 = "( z + 1 )"
    t1 = R(NCq(raw(LC(LC("g"))), raw(LC(LC("t")))))
    a1 = AT(LC("e"), LC("g"), LC("r"), t1)

    def caseA(cA):
        P = cA.P
        su = P.app("lcditersuc", cA.nn("z"), f=f"{CDS(a, z1)} = "
                   f"( LCd ` {CDS(a, 'z')} )")
        ez = P.cong(cA.K, CDS(a, "z"), [cA.h("z = 0")])
        e0 = P.app("lcditer0", cA.nn(a), f=f"{CDS(a, '0')} = {a}")
        su = P.rw(su, [P("eqtrd", ez, e0)])
        W = Wt(raw("e"), raw("g"), raw("r"))
        cd = P.app("lcdapp", cA.nn(R(apl(W, W))), cA.nn("t"),
                   notabs(cA, apl(W, W)))
        su = P("eqtrd", su, cd)
        n = notnum(cA, su, "m")
        return P("a1d", n, f=f"( {cA.K} -> ( -. {CDS(a1, 'z')} = "
                 f"( LNum ` m ) -> {P.cons(n)} ) )")

    def build(c):
        P = c.P
        setpq(c)
        regab(P, c, "t", f"( LNum ` {ITs('X', 'i')} )")
        X0 = ITw("i")
        wz = wzeq(c, "i")
        c.reg(X0, P.rwr(P.app("lloopitercl", c.h("S : NN0 --> NN0"),
                              c.nn("X"), c.nn("i"),
                              f=f"{ITs('X', 'i')} e. NN0"),
                        f"{X0} e. NN0", [wz]))
        Cv, Dv = f"( H ` {X0} )", f"( S ` {X0} )"
        c.reg(Cv, P.app("ffvelcdm", c.h("H : NN0 --> NN0"), c.nn(X0)))
        c.reg(Dv, P.app("ffvelcdm", c.h("S : NN0 --> NN0"), c.nn(X0)))
        hne = P.rwr(specn(P, c, c.h(HNH), ["i"]), f"{Cv} =/= 0", [wz])
        tw = P.rwr(c.h(f"t {RS} ( LNum ` {ITs('X', 'i')} )"),
                   f"t {RS} ( LNum ` {X0} )", [wz])
        cnn = P("sylibr", P("jca", c.nn(Cv), hne),
                P("elnnne0", f=f"( {Cv} e. NN <-> ( {Cv} e. NN0 /\\ "
                  f"{Cv} =/= 0 ) )"))
        er = specn(P, c, c.h(COMP("e", "H")), [X0])
        gr = specn(P, c, c.h(COMP("g", "S")), [X0])
        for x in ("e", "g", "r"):
            regcl(c, x)
        ds = use(c, "lloopdivstep", {"E": "e", "G": "g", "R": "r",
                                     "Y": "t", "X": X0, "C": Cv, "D": Dv},
                 {"hc1": er, "hc2": cnn, "d1": gr, "y1": tw})
        d1, d2 = P("simpld", ds), P("simprd", ds)
        cls_ = [P.app("lclcd", c.nn(x), clstep(c, raw(x)),
                      f=CLF(LC(x), "0")) for x in ("e", "g", "r")]
        ce = P.app("lcompcd", c.h("H : NN0 --> NN0"), c.nn("e"),
                   c.h(COMP("e", "H")))
        cg = P.app("lcompcd", c.h("S : NN0 --> NN0"), c.nn("g"),
                   c.h(COMP("g", "S")))
        it = P.app("lloopitersuc", c.nn("i"), f=f"{ITs('X', '( i + 1 )')} "
                   f"= ( S ` {ITs('X', 'i')} )")
        it = P("eqtr4d", it, P("fveq2d", wz, f=f"( {c.K} -> ( S ` {X0} ) "
                                f"= ( S ` {ITs('X', 'i')} ) )"))
        d2 = P.rwr(d2, f"{t1} {RS} ( LNum ` {ITs('X', '( i + 1 )')} )",
                   [it])
        fam = P("3jca", P("3jca", *cls_), P("jca", ce, cg), d2)
        assert rd(P.imp(d1)[1][1]["B"])[len("( LCd ` "):-2] == a1

        def caseB(cB):
            P = cB.P
            zn = P("sylibr", P("jca", cB.nn("z"),
                               P("neqned", cB.h("-. z = 0"))),
                   P("elnnne0", f="( z e. NN <-> ( z e. NN0 /\\ "
                     "z =/= 0 ) )"))
            zm = "( z - 1 )"
            cB.reg(zm, P.app("nnm1nn0", zn))
            zz = P("npcand", cB.cc("z"), cB.cc("1"))
            mono = P.app("lcditermono", cB.up(d1), cB.nn(zm),
                         f=f"{CDS(LC(LC(a)), zm)} {RS} {CDS(LC(a1), zm)}")
            La = LC(a)
            zm1 = f"( {zm} + 1 )"
            sh1 = P.app("lcditershift", cB.nn(a), cB.nn(zm1),
                        f=f"{CDS(a, f'( {zm1} + 1 )')} = {CDS(La, zm1)}")
            sh2 = P.app("lcditershift", cB.nn(La), cB.nn(zm),
                        f=f"{CDS(La, zm1)} = {CDS(LC(La), zm)}")
            sh3 = P.app("lcditershift", cB.nn(a1), cB.nn(zm),
                        f=f"{CDS(a1, zm1)} = {CDS(LC(a1), zm)}")
            m2 = P.rwr(mono, f"{CDS(a, f'( {zm1} + 1 )')} {RS} "
                       f"{CDS(a1, zm1)}", [P("eqtrd", sh1, sh2), sh3])
            m2 = P.rw(m2, [zz])
            hyp = f"{CDS(a, z1)} = ( LNum ` m )"
            c8 = cB.sub(hyp)
            m3 = P.rw(c8.up(m2), [c8.h(hyp)])
            nf = P.app("lnumnf", c8.nn("m"))
            e8 = P.app("rtrclndm", P.a1(c8.K, "lbetaex"),
                       P.a1(c8.K, "lbetarel"), m3, nf)
            imp = P("ex", P("eqcomd", e8))
            return P("con3d", imp)
        sp = c.split("z = 0", caseA, caseB)
        return P("jca", fam, sp)
    dthm("lloopdivst", "Step for ~ lloopdivlem :  for a loop term of the "
         "family (built from closed terms ` e ` , ` g ` , ` r ` computing "
         "` H ` and ` S ` , applied to a term ` t ` that reduces to the "
         "` i ` -th iterate of ` S ` from ` X ` , where the search never "
         "halts), the developed data form a member of the family for "
         "` ( i + 1 ) ` , and if its ` z ` -th iterated development is not "
         "the numeral of ` m ` , then the ` ( z + 1 ) ` -th iterated "
         "development of the original term is not.  " + PQTXT,
         HDIV + HST, build, DIVDV)


def lloopdivlem():
    def base(c):
        P = c.P

        def inner(c7):
            a = AT("e", "g", "r", "t")
            e0 = P.app("lcditer0", c7.nn(a), f=f"{CDS(a, '0')} = {a}")
            return notnum(c7, e0, "m")
        setpq(c)
        return divbody(c, "0", inner)
    P = Pf(hyps=[(n, f"|- ( ph -> {x} )") for n, x in HDIV])
    c = D(P, "ph", hyps={x: n for n, x in HDIV})
    hs = [eqhyp(P, "x", X, PSI("x")) for X in ("0", "z", "( z + 1 )", "N")]
    b = base(c)
    IHr = cbvT(P, PSI("z"), MPD)[0]
    cz = c.sub("z e. NN0").sub(IHr)
    t1 = R(NCq(raw(LC(LC("g"))), raw(LC(LC("t")))))

    def inner(c7):
        P = c7.P
        L = use(c7, "lloopdivst", {})
        fam, imp = P("simpld", L), P("simprd", L)
        sp = specn(P, c7, c7.h(IHr), ["( i + 1 )", LC("e"), LC("g"),
                                      LC("r"), t1])
        al = P("mpd", fam, sp)
        nm = specn(P, c7, al, ["m"])
        return P("mpd", nm, imp)
    st = divbody(cz, "( z + 1 )", inner)
    st = renctx(P, st, f"( ( ph /\\ z e. NN0 ) /\\ {PSI('z')} )", MPD)
    P("nn0indd", *hs, b, st)
    thm("lloopdivlem", "Lemma for ~ lloopdiv :  if the search from ` X ` "
        "never halts, then for every ` N ` no ` N ` -th iterate of the "
        "complete development of a loop term of the family of ~ "
        "lloopdivst is a numeral.  Proved by induction on ` N ` with ~ "
        "lloopdivst .  "
        + PQTXT, f"|- ( ( ph /\\ N e. NN0 ) -> {PSI('N')} )", P,
        hyps=[(n, f"|- ( ph -> {x} )") for n, x in HDIV], infra=True,
        dv=DIVDV + ["$d x z N $.", "$d x z ph $.", "$d x z H S X P Q $.",
                    "$d x a d e f g h i j k m n p q r t u v w y $."])


lloopiter()
lloopdivst()
lloopdivlem()


HCOMP = [("e6", COMP("E", "H")), ("g3", COMP("G", "S"))]


def lloopdiv():
    AA = AT("E", "G", "R", "Y")
    RSM = f"{AA} {RS} ( LNum ` M )"

    def build(c):
        P = c.P
        setpq(c)
        regab(P, c, "Y", "( LNum ` X )")
        c2 = c.sub(RSM)
        ex_ = P.app("lbetanfcd", c2.h(RSM), P.app("lnumnf", c2.nn("M")),
                    f=f"E. k e. NN0 {CDS(AA, 'k')} = ( LNum ` M )")
        ex_ = renstep(P, ex_, {"k": "x"})
        eqf = f"{CDS(AA, 'x')} = ( LNum ` M )"
        c3 = c2.sub("x e. NN0").sub(eqf)
        L = P("lloopdivlem", *[c.h(x) for _, x in HDIV],
              f=f"( ( ph /\\ x e. NN0 ) -> {PSI('x')} )")
        L = P("syl", P("jca", P.hyp(c3.K, "ph"), c3.h("x e. NN0")), L)
        it0 = P.app("lloopiter0", c3.nn("X"), f=f"{ITs('X', '0')} = X")
        y0 = P.rwr(c3.h(f"Y {RS} ( LNum ` X )"),
                   f"Y {RS} ( LNum ` {ITs('X', '0')} )", [it0])
        sp = specn(P, c3, L, ["0", "E", "G", "R", "Y"])
        fam = P("3jca", P("3jca", c3.h(CLF("E", "0")), c3.h(CLF("G", "0")),
                          c3.h(CLF("R", "0"))),
                P("jca", c3.h(COMP("E", "H")), c3.h(COMP("G", "S"))), y0)
        al = P("mpd", fam, sp)
        nm = specn(P, c3, al, ["M"])
        s = P("pm2.21dd", c3.h(eqf), nm, f=f"( {c3.K} -> -. {RSM} )")
        s = P("rexlimdva", P("ex", s), f=f"( {c2.K} -> ( E. x e. NN0 "
              f"{eqf} -> -. {RSM} ) )")
        s = P("mpd", ex_, s)
        return P("pm2.01da", s)
    dthm("lloopdiv", "Divergence of the loop:  if the search from ` X ` "
         "never halts, the self application of the loop term built from "
         "closed terms computing ` H ` and ` S ` , applied to a term that "
         "reduces to the numeral of ` X ` , reduces to no numeral.  "
         "From ~ lloopdivlem and ~ lbetanfcd .  " + PQTXT,
         HDIV + HEGR + HCOMP + [("y1", f"Y {RS} ( LNum ` X )"),
                                ("m1", "M e. NN0")], build,
         DIVDV + ["$d x a d e f g h i j k m n p q r t u v w y z $.",
                  "$d x P Q H S X E G R Y M ph $.",
                  "$d a d e f g h i j k m n p q r t u v w y z E G R Y M $."])


def lloopconvit():
    W = Wt(raw("E"), raw("G"), raw("R"))
    WWs = R(apl(W, W))

    def AY(y):
        return f"( {WWs} LApp ( LNum ` {y} ) )"
    KK = "K"
    phi = f"( x <_ K -> {AY('X')} {RS} {AY(ITs('X', 'x'))} )"

    def build(c):
        P = c.P
        setpq(c)
        setcomps(c, 0)
        hs = [eqhyp(P, "x", v_, phi) for v_ in ("0", "y", "( y + 1 )", "K")]
        it0 = P.app("lloopiter0", c.nn("X"), f=f"{ITs('X', '0')} = X")
        rf = P.app("lbetasrefl", c.nn(AY("X")))
        rf = P.rwr(rf, f"{AY('X')} {RS} {AY(ITs('X', '0'))}", [it0])
        base = P("a1d", rf, f=f"( ph -> ( 0 <_ K -> {P.cons(rf)} ) )")
        cs = c.sub("y e. NN0").sub(subst(phi, "x", "y"))
        y1 = "( y + 1 )"
        ct = cs.sub(f"{y1} <_ K")
        lt = P("mpbird", ct.h(f"{y1} <_ K"), P.app("nn0ltp1le", ct.nn("y"),
                                                   ct.nn("K")))
        le = ct.ltle(lt)
        ih = P("mpd", le, ct.h(subst(phi, "x", "y")))
        X0 = ITw("y")
        wz = wzeq(ct, "y")
        ct.reg(X0, P.rwr(P.app("lloopitercl", ct.h("S : NN0 --> NN0"),
                               ct.nn("X"), ct.nn("y"),
                               f=f"{ITs('X', 'y')} e. NN0"),
                         f"{X0} e. NN0", [wz]))
        Cv, Dv = f"( H ` {X0} )", f"( S ` {X0} )"
        ct.reg(Cv, P.app("ffvelcdm", ct.h("H : NN0 --> NN0"), ct.nn(X0)))
        ct.reg(Dv, P.app("ffvelcdm", ct.h("S : NN0 --> NN0"), ct.nn(X0)))
        z_ = P.app("nn0ge0", ct.nn("y"))
        kp = P("sylibr", P("jca", ct.nn("K"), ct.tr(z_, lt)), P(
            "elnnnn0b", f="( K e. NN <-> ( K e. NN0 /\\ 0 < K ) )"))
        yin = P("sylibr", P("3jca", ct.nn("y"), kp, lt), P(
            "elfzo0", f="( y e. ( 0 ..^ K ) <-> ( y e. NN0 /\\ K e. NN /\\ "
            "y < K ) )"))
        ral = ct.h(f"A. j e. ( 0 ..^ K ) ( H ` {ITs('X', 'j')} ) =/= 0")
        h_ = eqhyp(P, "j", "y", f"( H ` {ITs('X', 'j')} ) =/= 0")
        hne = P("rspcdva", h_, ral, yin)
        hne = P.rwr(hne, f"{Cv} =/= 0", [wz])
        cnn = P("sylibr", P("jca", ct.nn(Cv), hne),
                P("elnnne0", f=f"( {Cv} e. NN <-> ( {Cv} e. NN0 /\\ "
                  f"{Cv} =/= 0 ) )"))
        er = specn(P, ct, ct.h(COMP("E", "H")), [X0])
        gr = specn(P, ct, ct.h(COMP("G", "S")), [X0])
        cv = use(ct, "lloopconv", {"X": X0, "C": Cv, "D": Dv},
                 {"hc1": er, "hc2": cnn, "d1": gr})
        it = P.app("lloopitersuc", ct.nn("y"), f=f"{ITs('X', y1)} = "
                   f"( S ` {ITs('X', 'y')} )")
        it = P("eqtr4d", it, P("fveq2d", wz, f=f"( {ct.K} -> {Dv} = "
                                f"( S ` {ITs('X', 'y')} ) )"))
        cv = P.rwr(cv, f"{AY(ITs('X', 'y'))} {RS} {AY(ITs('X', y1))}",
                   [P("eqcomd", wz), it])
        st = P.app("lbetastr", ih, cv)
        st = P("ex", st)
        ind = P("nn0indd", *hs, base, st)
        kk = P("syl2anc", P("id", f="( ph -> ph )"), c.h("K e. NN0"), ind)
        XK = ITw("K")
        wk = wzeq(c, "K")
        r1 = P("mpd", P("leidd", c.re("K")), kk)
        r1 = P.rw(r1, [P("eqcomd", wk)])
        c.reg(XK, P.rwr(P.app("lloopitercl", c.h("S : NN0 --> NN0"),
                              c.nn("X"), c.nn("K"),
                              f=f"{ITs('X', 'K')} e. NN0"),
                        f"{XK} e. NN0", [wk]))
        Ov = f"( O ` {XK} )"
        c.reg(Ov, P.app("ffvelcdm", c.h("O : NN0 --> NN0"), c.nn(XK)))
        h0 = P.rwr(c.h(f"( H ` {ITs('X', 'K')} ) = 0"), f"( H ` {XK} ) = 0",
                   [wk])
        ez = P.rw(specn(P, c, c.h(COMP("E", "H")), [XK]), [h0])
        orr = specn(P, c, c.h(COMP("R", "O")), [XK])
        out = use(c, "lloopout", {"X": XK, "D": Ov}, {"hc1": ez, "d1": orr})
        return P.rw(P.app("lbetastr", r1, out), [wk])
    dthm("lloopconvit", "Convergence of the loop:  if the search from ` X "
         "` halts first at ` K ` , the self application of the loop term "
         "built from closed terms computing ` H ` , ` S ` and ` O ` , "
         "applied to the numeral of ` X ` , reduces to the numeral of the "
         "output at the ` K ` -th iterate.  Proved by induction with ~ "
         "lloopconv and ~ lloopout .  " + PQTXT,
         HPQ + [("h1", "H : NN0 --> NN0"), ("h2", "S : NN0 --> NN0"),
                ("o1", "O : NN0 --> NN0"), ("x1", "X e. NN0")] + HEGR +
         HCOMP + [("r3", COMP("R", "O")), ("k1", "K e. NN0"),
                  ("k2", f"( H ` {ITs('X', 'K')} ) = 0"),
                  ("k3", f"A. j e. ( 0 ..^ K ) ( H ` {ITs('X', 'j')} ) "
                   f"=/= 0")], build,
         dvs5("a f k m n u v w j x y", "P Q H S O X E G R K ph"))


lloopdiv()
lloopconvit()


# ---------------------------------------------------------------------------
# The function computed by the loop.

def ITb(k):
    return ITs("( I ` b )", k)


def CONDl(l, o="o"):
    return (f"( ( H ` {ITb(l)} ) = 0 /\\ A. {o} e. ( 0 ..^ {l} ) "
            f"( H ` {ITb(o)} ) =/= 0 /\\ c = ( O ` {ITb(l)} ) )")


KLSET = (f"{{ <. b , c >. | ( ( b e. NN0 /\\ c e. NN0 ) /\\ E. l e. NN0 "
         f"{CONDl('l')} ) }}")
TT = ab(("app", apl(WE, WE), ("app", raw("Z"), v(0))))
HFN = HPQ + [("h1", "H : NN0 --> NN0"), ("h2", "S : NN0 --> NN0"),
             ("o1", "O : NN0 --> NN0"), ("i1", "I : NN0 --> NN0")] + \
    HEGR + HCOMP + [("r3", COMP("R", "O")), ("z1", "Z e. NN0"),
                    ("z2", CLF("Z", "0")), ("z3", COMP("Z", "I"))]


def lloopfn():
    T = R(TT)
    WWs = R(apl(WE, WE))
    X = "( I ` b )"
    AAZ = f"( {WWs} LApp ( Z LApp ( LNum ` b ) ) )"
    RSc = f"( {T} LApp ( LNum ` b ) ) {RS} ( LNum ` c )"

    def build(cx):
        P = cx.P
        setpq(cx)
        setcomps(cx, 0)
        regcl(cx, "Z")
        Tn = cx.nn(T)
        LF = (f"{{ <. n , m >. | ( ( n e. NN0 /\\ m e. NN0 ) /\\ ( {T} LApp "
              f"( LNum ` n ) ) {RS} ( LNum ` m ) ) }}")
        L1 = P.app("lamfnval", Tn, f=f"( LamFn ` {T} ) = {LF}")
        psi = (f"( ( n e. NN0 /\\ m e. NN0 ) /\\ ( {T} LApp ( LNum ` n ) ) "
               f"{RS} ( LNum ` m ) )")
        ctx_ = "( n = b /\\ m = c )"
        hh = P.cong(ctx_, psi, [P("simpl", f=f"( {ctx_} -> n = b )"),
                                P("simpr", f=f"( {ctx_} -> m = c )")])
        cb_ = P("cbvopabv", hh)
        L1 = P("eqtrd", L1, P("a1i", cb_, f=f"( ph -> {P.f(cb_)} )"))
        cb = cx.sub("( b e. NN0 /\\ c e. NN0 )")
        cb.reg(X, P.app("ffvelcdm", cb.h("I : NN0 --> NN0"), cb.nn("b")))
        zb = specn(P, cb, cb.h(COMP("Z", "I")), ["b"])
        r = Red(cb, ("app", TT, num("b")))
        r.beta()
        tb = r.done()
        assert R(r.cur) == AAZ, R(r.cur)
        zz = P.app("lbetasapp2", zb, cb.nn(WWs))
        tX = P.app("lbetastr", tb, zz)

        # Backward direction.
        cl = cb.sub("l e. NN0").sub(CONDl("l"))
        k3 = renstep(P, cl.h(f"A. o e. ( 0 ..^ l ) ( H ` {ITb('o')} ) "
                             f"=/= 0"), {"o": "j"})
        cv = use(cl, "lloopconvit", {"X": X, "K": "l"}, {"k3": k3})
        tl = lift_to(cl, tX, cb)
        s = P.app("lbetastr", tl, cv)
        s = P.rw(s, [P("eqcomd", cl.h(f"c = ( O ` {ITb('l')} )"))])
        bwd = P("rexlimdva", P("ex", s), f=f"( {cb.K} -> ( E. l e. NN0 "
                f"{CONDl('l')} -> {RSc} ) )")
        # Forward direction.
        cr = cb.sub(RSc)
        HL = f"( H ` {ITb('l')} ) = 0"
        EX = f"E. l e. NN0 {HL}"

        def fb(cn):
            P = cn.P
            s1 = P("sylibr", cn.h(f"-. {EX}"), P("ralnex", f=f"( A. l e. "
                   f"NN0 -. {HL} <-> -. {EX} )"))
            bi = P("ralbii", P("df-ne", f=f"( ( H ` {ITb('l')} ) =/= 0 <-> "
                                         f"-. {HL} )"),
                   f=f"( A. l e. NN0 ( H ` {ITb('l')} ) =/= 0 <-> "
                   f"A. l e. NN0 -. {HL} )")
            s2 = renstep(P, P("sylibr", s1, bi), {"l": "j"})
            dv = use(cn, "lloopdiv", {"X": X, "Y": "( Z LApp ( LNum ` b ) )",
                                      "M": "c"},
                     {"h3": s2, "y1": lift_to(cn, zb, cb)})
            ar = P.app("lbetasnf", lift_to(cn, tb, cb), cn.h(RSc),
                       P.app("lnumnf", cn.nn("c")))
            return P("pm2.21dd", ar, dv, f=f"( {cn.K} -> E. l e. NN0 "
                     f"{CONDl('l')} )")

        def fa(ch):
            P = ch.P
            SP = f"{{ l e. NN0 | {HL} }}"
            ss = P("sseqtri", P("ssrab2", f=f"{SP} C_ NN0"),
                   P("nn0uz"), f=f"{SP} C_ ( ZZ>= ` 0 )")
            ne = P("sylibr", ch.h(EX), P("rabn0", f=f"( {SP} =/= (/) <-> "
                                         f"{EX} )"))
            wo = P.app("uzwo", P("a1i", ss, f=f"( {ch.K} -> {P.f(ss)} )"),
                       ne,
                       f=f"E. p e. {SP} A. q e. {SP} p <_ q")
            AQ = f"A. q e. {SP} p <_ q"
            cp = ch.sub(f"p e. {SP}").sub(AQ)

            def elsp(cc, v_):
                h_ = eqhyp(P, "l", v_, HL)
                return P("elrab", h_, f=f"( {v_} e. {SP} <-> ( {v_} e. NN0 "
                         f"/\\ {subst(HL, 'l', v_)} ) )")
            pp = P("sylib", cp.h(f"p e. {SP}"), elsp(cp, "p"))
            cp.reg("p", P("simpld", pp))
            hp = P("simprd", pp)
            co = cp.sub("o e. ( 0 ..^ p )")
            of = co.h("o e. ( 0 ..^ p )")
            co.reg("o", P.app("elfzonn0", of))
            olt = P.app("elfzolt2", of, f="o < p")
            c9 = co.sub(subst(HL, "l", "o"))
            osp = P("mpbird", P("jca", c9.nn("o"), c9.h(subst(HL, "l", "o"))),
                    P("a1i", elsp(c9, "o"), f=f"( {c9.K} -> "
                      f"{P.f(elsp(c9, 'o'))} )"))
            h_ = eqhyp(P, "q", "o", "p <_ q")
            ple = P("rspcdva", h_, c9.h(AQ), osp)
            nle = P("mpbid", c9.up(olt), P("ltnled", c9.re("o"),
                                                c9.re("p")))
            HLo = subst(HL, "l", "o")
            ono = P("ex", P("pm2.21dd", ple, nle, f=f"( {c9.K} -> -. {HLo} )"))
            ono = P("neqned", P("pm2.01d", ono))
            ral = P("ralrimiva", ono, f=f"( {cp.K} -> A. o e. ( 0 ..^ p ) "
                    f"( H ` {ITb('o')} ) =/= 0 )")
            k3 = renstep(P, ral, {"o": "j"})
            cp.reg(ITb("p"), P.app("lloopitercl", cp.h("S : NN0 --> NN0"),
                                   cp.nn(X), cp.nn("p"),
                                   f=f"{ITb('p')} e. NN0"))
            Ov = f"( O ` {ITb('p')} )"
            cp.reg(Ov, P.app("ffvelcdm", cp.h("O : NN0 --> NN0"),
                             cp.nn(ITb("p"))))
            cv = use(cp, "lloopconvit", {"X": X, "K": "p"},
                     {"k2": hp, "k3": k3})
            tp = P.app("lbetastr", lift_to(cp, tX, cb), cv)
            eqm = P.app("lnumred11", cp.nn("c"), cp.nn(Ov),
                        lift_to(cp, cr.h(RSc), cr), tp)
            cond = P("3jca", hp, ral, eqm)
            e_ = exi(P, cp.K, "l", "NN0", "p", CONDl("l"), cp.nn("p"), cond)
            e_ = P("ex", e_)
            e_ = P("rexlimdva", e_, f=f"( {ch.K} -> ( E. p e. {SP} {AQ} -> "
                   f"E. l e. NN0 {CONDl('l')} ) )")
            return P("mpd", wo, e_)
        fwd = cr.split(EX, fa, fb)
        fwd = P("ex", fwd)
        bi = P("impbid", fwd, bwd)
        bi = P("pm5.32da", bi)
        ob = P("opabbidv", bi, f=f"( ph -> {{ <. b , c >. | ( ( b e. NN0 /\\ "
               f"c e. NN0 ) /\\ {RSc} ) }} = {KLSET} )")
        return P("eqtrd", L1, ob)
    dthm("lloopfn", "The function computed by the term "
         "` T ` = lambda b . ( W W ) ( Z b ) , with the loop term ` W ` of ~ "
         "lloopcdw built from closed terms computing ` H ` , ` S ` and "
         "` O ` and a closed term ` Z ` computing ` I ` , is the function in "
         "Kleene normal form given by ` S ` , ` H ` , ` I ` and ` O ` , see ~ "
         "df-klnf .  Convergence is ~ lloopconvit and divergence ~ lloopdiv "
         ".  " + PQTXT, HFN, build,
         dvs5("b c l o p q", "P Q H S O I E G R Z ph") +
         dvs5("b c l o p q", "a d e f g h i j k m n r t u v w x y z"))


def lift_to(c, s, anc):
    """Weakens a step of the ancestor context ` anc ` to ` c ` ."""
    chain = []
    cur = c
    while cur is not anc:
        chain.append(cur)
        cur = cur.parent
    for cx in reversed(chain):
        s = cx.up(s)
    return s


lloopfn()


# ---------------------------------------------------------------------------
# Kleene normal form.

def FKs(S="S", H="H", I="I", O="O"):
    def it(k):
        return ITs(f"( {I} ` n )", k, S)
    return (f"{{ <. n , m >. | ( ( n e. NN0 /\\ m e. NN0 ) /\\ E. k e. NN0 "
            f"( ( {H} ` {it('k')} ) = 0 /\\ A. j e. ( 0 ..^ k ) ( {H} ` "
            f"{it('j')} ) =/= 0 /\\ m = ( {O} ` {it('k')} ) ) ) }}")


def lloopkl():
    K = ("( ( S e. PrimRec /\\ H e. PrimRec ) /\\ ( I e. PrimRec /\\ "
         "O e. PrimRec ) )")
    P = Pf()
    c = D(P, K, extra=K)
    FK = FKs()
    tots = {}
    for F in ("H", "S", "O", "I"):
        pr = c.h(f"{F} e. PrimRec")
        tots[F] = P.app("primrecf", pr)
        c.hc[f"{F} : NN0 --> NN0"] = tots[F]
        c.hc[f"{F} e. LamDef"] = P.app("primreclamdef", pr)
    levels = []
    cur = c
    for F, var in (("H", "e"), ("S", "g"), ("O", "r"), ("I", "z")):
        ex_ = P.app("lamdefcl", cur.h(f"{F} : NN0 --> NN0"),
                    cur.h(f"{F} e. LamDef"),
                    f=f"E. t e. NN0 ( {CLF('t', '0')} /\\ {RF('t', F)} )")
        ex_ = renstep(P, ex_, {"t": var})
        body = f"( {CLF(var, '0')} /\\ {RF(var, F)} )"
        nxt = cur.sub(f"{var} e. NN0").sub(body)
        levels.append((cur, ex_, var, body))
        cur = nxt
    c4 = cur
    cs = P("lnumcall", f=f"( ( a e. NN0 /\\ f e. NN0 ) -> ( ( ( ( LNum ` a ) "
           f"LApp {R(CA)} ) LApp {R(CB)} ) LApp f ) {RS} ( f LApp "
           f"( LNum ` a ) ) )")
    cs = P("rgen2", cs)
    cs = P("a1i", cs, f=f"( {c4.K} -> {P.f(cs)} )")
    L = use(c4, "lloopfn", {"P": R(CA), "Q": R(CB), "E": "e", "G": "g",
                            "R": "r", "Z": "z"}, {"ca": cs})
    T = rd(P.imp(L)[1][1]["A"])[len("( LamFn ` "):-2]
    psib = (f"( ( b e. NN0 /\\ c e. NN0 ) /\\ E. l e. NN0 {CONDl('l')} )")
    psin = subst(subst(psib, "b", "n"), "c", "m")
    ctx_ = "( b = n /\\ c = m )"
    hh = P.cong(ctx_, psib, [P("simpl", f=f"( {ctx_} -> b = n )"),
                             P("simpr", f=f"( {ctx_} -> c = m )")])
    e1 = P("cbvopabv", hh, f=f"{{ <. b , c >. | {psib} }} = "
           f"{{ <. n , m >. | {psin} }}")
    psik, bi = cbvT(P, psin, {"l": "k", "o": "j"})
    e2 = P("opabbii", P("mptru", bi), f=f"{{ <. n , m >. | {psin} }} = "
           f"{{ <. n , m >. | {psik} }}")
    e12 = P("eqtri", e1, e2)
    assert rd(wff(P.f(e12))[1]["B"]) == FK, (P.f(e12), FK)
    L = P("eqtrd", L, P("a1i", e12, f=f"( {c4.K} -> {P.f(e12)} )"))
    e_ = exi(P, c4.K, "t", "NN0", T, f"{FK} = ( LamFn ` t )", c4.nn(T),
             P("eqcomd", L))
    s = P("sylibr", e_, P("ellamdef", f=f"( {FK} e. LamDef <-> E. t e. NN0 "
                          f"{FK} = ( LamFn ` t ) )"))
    for (outer, ex_, var, body) in reversed(levels):
        s = P("rexlimdva", P("ex", s), f=f"( {outer.K} -> ( E. {var} e. "
              f"NN0 {body} -> {FK} e. LamDef ) )")
        s = P("mpd", ex_, s)
    thm("lloopkl", "Every function in Kleene normal form given by "
        "primitive recursive ` S ` , ` H ` , ` I ` and ` O ` , see ~ "
        "df-klnf , is lambda definable:  it is computed by the term of ~ "
        "lloopfn built from closed terms for the four functions, see ~ "
        "lamdefcl , and the terms of ~ lnumcall .",
        f"|- ( {K} -> {FK} e. LamDef )", P,
        dv=dvs5("a b c e f g j k l m n o p q r t u v w x y z d h i",
                "S H I O"))


def lloopelklnf():
    P = Pf()
    FKl = FKs("s", "h", "i", "o")
    bf = (f"E. s e. PrimRec E. h e. PrimRec E. i e. PrimRec E. o e. "
          f"PrimRec f = {FKl}")
    bx = subst(bf, "f", "x")
    e1 = P("eleq2i", P("df-klnf", f=f"KlNF = {{ f | {bf} }}"),
           f=f"( x e. KlNF <-> x e. {{ f | {bf} }} )")
    e2 = P("elab", P("vex", f="x e. _V"), eqhyp(P, "f", "x", bf),
           f=f"( x e. {{ f | {bf} }} <-> {bx} )")
    P("bitri", e1, e2)
    thm("lloopelklnf", "Membership in the class of functions in Kleene "
        "normal form, unfolding ~ df-klnf .",
        f"|- ( x e. KlNF <-> {bx} )", P,
        dv=["$d f h i j k m n o s u v x $."])


def klnfsslamdef():
    P = Pf()
    FKl = FKs("s", "h", "i", "o")
    Kp = ("( ( s e. PrimRec /\\ h e. PrimRec ) /\\ ( i e. PrimRec /\\ "
          "o e. PrimRec ) )")
    K = f"( {Kp} /\\ x = {FKl} )"
    c = C2(P, K)
    L = P("lloopkl", f=f"( {Kp} -> {FKl} e. LamDef )")
    L = P("syl", c.h(Kp), L)
    s = P("eqeltrd", c.h(f"x = {FKl}"), L)
    s = P("ex", s)
    s = P("ex", s, f=f"( ( s e. PrimRec /\\ h e. PrimRec ) -> ( ( i e. "
          f"PrimRec /\\ o e. PrimRec ) -> ( x = {FKl} -> x e. LamDef ) ) )")
    s = P("rexlimdvv", s)
    s = P("rexlimivv", s)
    bx = (f"E. s e. PrimRec E. h e. PrimRec E. i e. PrimRec E. o e. "
          f"PrimRec x = {FKl}")
    s = P("sylbi", P("lloopelklnf", f=f"( x e. KlNF <-> {bx} )"), s)
    P("ssriv", s, f="KlNF C_ LamDef")
    thm("klnfsslamdef", "Every function in Kleene normal form is lambda "
        "definable, see ~ lloopkl .", "|- KlNF C_ LamDef", P,
        dv=["$d h i j k m n o s u v x $."])


lloopkl()
lloopelklnf()
klnfsslamdef()
