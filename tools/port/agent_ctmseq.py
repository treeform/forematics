"""Turing machines, building blocks for composing machines:  reachability
in the disjunctive form ` ( X = Y \\/ X ( t* ` ( TMStep ` D ) ) Y ) ` ,
extension of machines, invariants for the tape alphabet and the states,
relabeling of states, completion of a machine so that it halts in one
designated state, and sequential composition of machines."""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from port import Db, anchorEnd  # noqa: E402

AUTHOR = "opus"
ANCHOR = "tmcompsspartrec"
SRC = os.environ.get(
    "SRC", os.path.join(os.path.dirname(os.path.dirname(HERE)), "mm",
                        "set.mm"))
_LINES = open(SRC, encoding="utf-8").read().split("\n")
_K = anchorEnd(_LINES, ANCHOR)
_PREFIX = "\n".join(_LINES[:_K + 1])
_STUBS = []
DB = Db(_PREFIX)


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
ALL = []



def norm(s):
    """Normalizes spacing and strips a leading ` |- ` ."""
    toks = s.replace("&", "/\\").split()
    if toks and toks[0] == "|-":
        toks = toks[1:]
    return " ".join(toks)


def m(e):
    """Math mode text for a comment, with backticks doubled."""
    return "` " + norm(e).replace("`", "``") + " `"


def dvgroups(pairs):
    """Covers the required distinct pairs by cliques, greedily, and returns
    the ` $d ` lines."""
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


class Pf:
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


def thm(label, text, concl, pf, extra_dv=()):
    """Packs a theorem from a finished proof whose last step is the
    conclusion and registers it for later theorems."""
    concl = norm(concl)
    last = pf.steps[-1]
    if norm(last[3]) != concl:
        raise ValueError(f"{label}: last step `{last[3]}` is not `{concl}`")
    t = dict(
        label=label, lean=None, text=text,
        hyps=[(n, "|- " + h) for n, h in pf.hyps],
        concl="|- " + concl,
        steps=[(s[0], s[1], s[2], s[3]) for s in pf.steps],
        dvlines=dvgroups(pf.dv) + list(extra_dv),
    )
    ALL.append(t)
    stub = ["${"]
    stub += [f"{label}.{n} $e |- {h} $." for n, h in pf.hyps]
    stub += dvgroups(pf.dv)
    stub.append(f"{label} $p |- {concl} $= ? $.")
    stub.append("$}")
    _STUBS.extend(stub)
    global DB
    DB = Db(_PREFIX + "\n" + "\n".join(_STUBS))
    DV[label] = [list(p) for p in pf.dv]
    # Hypothesis names are qualified in set.mm, so steps may refer to them.
    return t


TP = "{ -u 1 , 0 , 1 }"
NN = "( NN0 X. NN0 )"
OUT = f"( {NN} X. {TP} )"
TAPES = "( NN0 ^m ZZ )"
CONF = f"( NN0 X. {TAPES} )"


def TS(d):
    return f"( TMStep ` {d} )"


def RT(r):
    return f"( t* ` {r} )"


def OR(r, a, b):
    """` ( a = b \\/ a ( t* ` r ) b ) ` ."""
    return f"( {a} = {b} \\/ {a} {RT(r)} {b} )"


def REACH(d, a, b):
    return OR(TS(d), a, b)


HR = "( R e. V /\\ Rel R )"
HS = "( S e. W /\\ Rel S )"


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


# General lemmas on the reflexive-transitive closure in disjunctive form.

C1 = f"( {HR} /\\ {OR('R', 'A', 'B')} /\\ {OR('R', 'B', 'C')} )"
pf = Pf(C1)


def _l(pf):
    e = pf.h("A = B")
    x = pf.s("eqeq1d", e, sub={"C": "C"})
    y = pf.s("breq1d", e, sub={"C": "C", "R": RT("R")})
    z = pf.s("orbi12d", [x, y])
    return pf.s("mpbird", [pf.h(OR("R", "B", "C")), z])


def _r(pf):
    c2 = pf.ctx

    def rl(pf):
        e = pf.h("B = C")
        x = pf.s("breq2d", e, sub={"C": "A", "R": RT("R")})
        y = pf.s("mpbid", [pf.h(f"A {RT('R')} B"), x])
        return pf.s("olcd", y, sub={"ch": "A = C"})

    def rr(pf):
        y = pf.a("rtrcltr", [pf.h(HR), pf.h(f"A {RT('R')} B"),
                             pf.h(f"B {RT('R')} C")])
        return pf.s("olcd", y, sub={"ch": "A = C"})
    return cases(pf, pf.h(OR("R", "B", "C")), rl, rr)


cases(pf, pf.h(OR("R", "A", "B")), _l, _r)
rtrclortr = thm(
    "rtrclortr",
    f"Transitivity of {m(OR('R', 'A', 'B'))} , the relation \"equal or "
    "related by the reflexive-transitive closure\".",
    f"( {C1} -> {OR('R', 'A', 'C')} )", pf)


def or_sub(pf, r, a, z, v):
    """Proves ` ( z = v -> ( OR(r,a,z) <-> OR(r,a,v) ) ) ` ."""
    x = pf.s("eqeq2", "", sub={"A": z, "B": v, "C": a})
    y = pf.s("breq2", "", sub={"A": z, "B": v, "C": a, "R": RT(r)})
    return pf.s("orbi12d", [x, y])


# rtrclorstep
C2 = f"( {HR} /\\ {OR('R', 'A', 'B')} /\\ B R C )"
pf = Pf(C2)


def _l(pf):
    e = pf.h("A = B")
    x = pf.a("rtrclbr1", [pf.h(HR), pf.h("B R C")])
    y = pf.s("breq1d", e, sub={"C": "C", "R": RT("R")})
    return pf.s("mpbird", [x, y])


def _r(pf):
    return pf.a("rtrclstepr", [pf.h(HR), pf.h(f"A {RT('R')} B"),
                               pf.h("B R C")])


cases(pf, pf.h(OR("R", "A", "B")), _l, _r)
thm("rtrclorstep",
    f"Extending {m(OR('R', 'A', 'B'))} by one step of ` R ` gives the "
    "reflexive-transitive closure.",
    f"( {C2} -> A {RT('R')} C )", pf)

# rtrclorinv
INV = "A. x e. P A. y ( x R y -> y e. P )"
C3 = f"( {HR} /\\ {INV} /\\ ( A e. P /\\ {OR('R', 'A', 'B')} ) )"
pf = Pf(C3)


def _l(pf):
    e = pf.s("eleq1d", pf.h("A = B"), sub={"C": "P"})
    return pf.s("mpbid", [pf.h("A e. P"), e])


def _r(pf):
    j = pf.s("jca", [pf.h("A e. P"), pf.h(f"A {RT('R')} B")])
    return pf.a("rtrclinv", [pf.h(HR), pf.h(INV), j])


cases(pf, pf.h(OR("R", "A", "B")), _l, _r)
thm("rtrclorinv",
    "A set ` P ` closed under the steps of ` R ` contains every point "
    f"that is equal to or reached from a point of ` P ` , see "
    "~ rtrclinv .",
    f"( {C3} -> B e. P )", pf)

# rtrclorss
C4 = f"( ( S e. W /\\ Rel S /\\ R C_ S ) /\\ {OR('R', 'A', 'B')} )"
pf = Pf(C4)
x = pf.a("rtrclfvss", [pf.h("( S e. W /\\ Rel S /\\ R C_ S )")])
y = pf.s("ssbrd", x, sub={"C": "A", "D": "B"})
z = pf.s("orim2d", y, sub={"th": "A = B"})
pf.s("mpd", [pf.h(OR("R", "A", "B")), z])
thm("rtrclorss",
    f"{m(OR('R', 'A', 'B'))} is monotone in the relation ` R ` .",
    f"( {C4} -> {OR('S', 'A', 'B')} )", pf)

# rtrclorrn
C5 = f"( {HR} /\\ {OR('R', 'A', 'B')} )"
GOAL5 = "( A = B \\/ B e. ran R )"
pf = Pf(C5)


def _l(pf):
    return pf.s("orcd", pf.h("A = B"), sub={"ch": "B e. ran R"})


def _r(pf):
    c = pf.a("rtrclcaser", [pf.h(HR), pf.h(f"A {RT('R')} B")],
             sub={"x": "z"})

    def rl(pf):
        return pf.s("orcd", pf.h("A = B"), sub={"ch": "B e. ran R"})

    def rr(pf):
        def body(pf):
            rel = pf.s("simprd", pf.h(HR))
            w = pf.a("relelrn", [rel, pf.h("z R B")])
            return pf.s("olcd", w, sub={"ch": "A = B"})
        return exel(pf, "z", f"( A {RT('R')} z /\\ z R B )", body)
    return cases(pf, c, rl, rr, rimp=True)


cases(pf, pf.h(OR("R", "A", "B")), _l, _r)
thm("rtrclorrn",
    "A point equal to or reached from ` A ` is ` A ` itself or in the "
    "range of ` R ` .",
    f"( {C5} -> {GOAL5} )", pf)

# rtrclorimg
AL = "A. x A. y ( x R y -> ( F ` x ) S ( F ` y ) )"
C6 = f"( ( {HR} /\\ {HS} /\\ {AL} ) /\\ {OR('R', 'A', 'B')} )"
FA, FB = "( F ` A )", "( F ` B )"
GOAL6 = OR("S", FA, FB)
pf = Pf(C6)


def _eqcase(pf):
    e = pf.s("fveq2d", pf.h("A = B"), sub={"F": "F"})
    return pf.s("orcd", e, sub={"ch": f"{FA} {RT('S')} {FB}"})


def _r(pf):
    c = pf.a("rtrclcasel", [pf.h(HR), pf.h(f"A {RT('R')} B")],
             sub={"x": "z"})

    def body(pf):
        # The substitution instance of the hypothesis at A and z.
        sv = pf.ctx
        pf.ctx = "( x = A /\\ y = z )"
        hx, hy = pf.h("x = A"), pf.h("y = z")
        b1 = pf.s("breq12d", [hx, hy], sub={"R": "R"})
        f1 = pf.s("fveq2d", hx, sub={"F": "F"})
        f2 = pf.s("fveq2d", hy, sub={"F": "F"})
        b2 = pf.s("breq12d", [f1, f2], sub={"R": "S"})
        eq = pf.s("imbi12d", [b1, b2])
        pf.ctx = sv
        sp = pf.s("spc2gv", eq, sub={"V": "_V", "W": "_V"})
        rel = pf.s("simprd", pf.h(HR))
        ax = pf.a("brrelex1", [rel, pf.h("A R z")])
        zx = pf.a("vex", sub={"x": "z"})
        sp2 = pf.s("syl2anc", [ax, zx, sp])
        s3 = pf.s("mpd", [pf.h(AL), sp2])
        s4 = pf.s("mpd", [pf.h("A R z"), s3])
        fx1 = pf.a("fvex", sub={"F": "F", "A": "A"})
        fx2 = pf.a("fvex", sub={"F": "F", "A": "z"})
        dm = pf.a("breldmg", [fx1, fx2, s4])
        fl = pf.a("elun1", [dm], sub={"C": "ran S"})
        j = pf.s("jca", [pf.h(f"A {RT('R')} B"), fl])
        im = pf.a("rtrclimg", [pf.h(f"( {HR} /\\ {HS} /\\ {AL} )"), j])
        return pf.s("olcd", im, sub={"ch": f"{FA} = {FB}"})

    def rr(pf):
        return exel(pf, "z", f"( A R z /\\ z {RT('R')} B )", body)
    return cases(pf, c, _eqcase, rr, rimp=True)


cases(pf, pf.h(OR("R", "A", "B")), _eqcase, _r)
thm("rtrclorimg",
    "A map ` F ` that sends steps of ` R ` to steps of ` S ` sends "
    f"{m(OR('R', 'A', 'B'))} to the same relation for ` S ` , see "
    "~ rtrclimg .",
    f"( {C6} -> {GOAL6} )", pf)

# rtrclorres
AL7 = "A. x e. P A. y ( x S y -> ( x R y /\\ y e. P ) )"
C7 = f"( ( {HR} /\\ {HS} ) /\\ {AL7} /\\ ( A e. P /\\ {OR('S', 'A', 'B')} ) )"
Q7 = "{ z e. P | " + OR("R", "A", "z") + " }"
GOAL7 = f"( {OR('R', 'A', 'B')} /\\ B e. P )"
pf = Pf(C7)


def elq(pf, v):
    """` ( v e. Q7 <-> ( v e. P /\\ OR(R,A,v) ) ) ` ."""
    sv = pf.ctx
    pf.ctx = None
    e = pf.s("elrab", or_sub(pf, "R", "A", "z", v), sub={"B": "P"})
    pf.ctx = sv
    return e


pf.ctx = f"( ( {C7} /\\ u e. {Q7} ) /\\ u S v )"
u1 = pf.s("sylib", [pf.h(f"u e. {Q7}"), elq(pf, "u")])
uP, uO = pf.s("simpld", u1), pf.s("simprd", u1)
sv = pf.ctx
pf.ctx = "x = u"
hx = pf.h("x = u")
e1 = pf.s("breq1d", hx, sub={"C": "y", "R": "S"})
e2 = pf.s("breq1d", hx, sub={"C": "y", "R": "R"})
e3 = pf.s("anbi1d", e2, sub={"th": "y e. P"})
e4 = pf.s("imbi12d", [e1, e3])
e5 = pf.s("albidv", e4, sub={"x": "y"})
pf.ctx = "y = v"
hy = pf.h("y = v")
g1 = pf.s("breq2d", hy, sub={"C": "u", "R": "S"})
g2 = pf.s("breq2d", hy, sub={"C": "u", "R": "R"})
g3 = pf.s("eleq1d", hy, sub={"C": "P"})
g4 = pf.s("anbi12d", [g2, g3])
g5 = pf.s("imbi12d", [g1, g4])
pf.ctx = sv
r1 = pf.s("rspcv", e5, sub={"B": "P"})
r2 = pf.s("syl", [uP, r1])
r3 = pf.s("mpd", [pf.h(AL7), r2])
sp = pf.s("spvv", g5)
r4 = pf.s("syl", [r3, sp])
r5 = pf.s("mpd", [pf.h("u S v"), r4])
uR, vP = pf.s("simpld", r5), pf.s("simprd", r5)
st = pf.a("rtrclorstep", [pf.h(HR), uO, uR])
vO = pf.s("olcd", st, sub={"ch": "A = v"})
vQ = pf.s("sylanbrc", [vP, vO, elq(pf, "v")])
pf.ctx = f"( {C7} /\\ u e. {Q7} )"
i1 = pf.s("ex", vQ)
i2 = pf.s("alrimiv", i1, sub={"x": "v"})
pf.ctx = C7
inv = pf.s("ralrimiva", i2)
a1 = pf.s("eqid", "", sub={"A": "A"})
a2 = pf.s("orci", a1, sub={"ps": f"A {RT('R')} A"})
a3 = pf.s("a1i", a2, f"( {C7} -> {OR('R', 'A', 'A')} )")
aQ = pf.s("sylanbrc", [pf.h("A e. P"), a3, elq(pf, "A")])
j = pf.s("jca", [aQ, pf.h(OR("S", "A", "B"))])
hs = pf.h(HS)
bQ = pf.a("rtrclorinv", [hs, inv, j],
          sub={"R": "S", "V": "W", "P": Q7, "x": "u", "y": "v"})
b1 = pf.s("sylib", [bQ, elq(pf, "B")])
pf.s("jca", [pf.s("simprd", b1), pf.s("simpld", b1)])
thm("rtrclorres",
    "If every step of ` S ` from a point of ` P ` is a step of ` R ` that "
    "stays in ` P ` , then a point equal to or reached from ` A ` in ` P ` "
    "by the steps of ` S ` is also reached by the steps of ` R ` , and is "
    "in ` P ` .",
    f"( {C7} -> {GOAL7} )", pf)


# Machines:  reachability.

TD, TE = TS("D"), TS("E")
HRD = f"( {TD} e. _V /\\ Rel {TD} )"


def hrd(pf, d="D"):
    """Proves ` ( ctx -> ( ( TMStep ` d ) e. _V /\\ Rel ... ) ) ` ."""
    return pf.a("tmsteprelv", sub={"D": d})


pf = Pf()
a1 = pf.s("fvex", "", sub={"F": "TMStep", "A": "D"})
f0 = pf.s("tmstepfun", "", sub={"D": "D"})
f1 = pf.s("funrel", "", sub={"A": TD})
f2 = pf.s("ax-mp", [f0, f1])
pf.s("pm3.2i", [a1, f2])
thm("tmsteprelv",
    "The step function of any class is a set and a relation.", HRD, pf)

pf = Pf()
e = pf.s("eqid", "", sub={"A": "X"})
pf.s("orci", e, sub={"ps": f"X {RT(TD)} X"})
thm("tmreachrefl",
    f"Reflexivity of {m(REACH('D', 'X', 'Y'))} , the relation \"` Y ` is "
    "reached from ` X ` in zero or more steps of the machine ` D ` \".",
    REACH("D", "X", "X"), pf)

C = f"( {REACH('D', 'X', 'Y')} /\\ {REACH('D', 'Y', 'Z')} )"
pf = Pf(C)
pf.a("rtrclortr", [hrd(pf), pf.h(REACH("D", "X", "Y")),
                   pf.h(REACH("D", "Y", "Z"))])
thm("tmreachtr",
    f"Transitivity of {m(REACH('D', 'X', 'Y'))} .",
    f"( {C} -> {REACH('D', 'X', 'Z')} )", pf)

C = f"( {REACH('D', 'X', 'Y')} /\\ Y {TD} Z )"
pf = Pf(C)
st = pf.a("rtrclorstep", [hrd(pf), pf.h(REACH("D", "X", "Y")),
                          pf.h(f"Y {TD} Z")])
pf.s("olcd", st, sub={"ch": "X = Z"})
thm("tmreachstep",
    "Extending a run of a machine by one step.",
    f"( {C} -> {REACH('D', 'X', 'Z')} )", pf)

C = f"X {TD} Y"
pf = Pf(C)
st = pf.a("rtrclbr1", [hrd(pf), pf.h(C)])
pf.s("olcd", st, sub={"ch": "X = Y"})
thm("tmreach1", "One step of a machine is a run.",
    f"( {C} -> {REACH('D', 'X', 'Y')} )", pf)

HY = f"( {REACH('D', 'X', 'Y')} /\\ -. Y e. dom {TD} )"
HZ = f"( {REACH('D', 'X', 'Z')} /\\ -. Z e. dom {TD} )"
C = f"( {HY} /\\ {HZ} )"
pf = Pf(C)
fv = pf.a("fvex", sub={"F": "TMStep", "A": "D"})
fu = pf.a("tmstepfun", sub={"D": "D"})
pf.a("rtrclfunhalt2", [pf.s("jca", [fv, fu]), pf.h(HY), pf.h(HZ)])
thm("tmreachhalt",
    "A machine is deterministic:  a halting configuration reached from ` X ` "
    "is unique.",
    f"( {C} -> Y = Z )", pf)

INVD = f"A. x e. P A. y ( x {TD} y -> y e. P )"
C = f"( {INVD} /\\ X e. P /\\ {REACH('D', 'X', 'Y')} )"
pf = Pf(C)
j = pf.s("jca", [pf.h("X e. P"), pf.h(REACH("D", "X", "Y"))])
pf.a("rtrclorinv", [hrd(pf), pf.h(INVD), j])
thm("tmreachinv",
    "A set of configurations closed under the steps of a machine contains "
    "every configuration reached from one of its elements.",
    f"( {C} -> Y e. P )", pf)


pf = Pf("D e. V")
d = pf.a("tmstepdm", [pf.h("D e. V")], sub={"e": "e"})
r = pf.a("ssrab2", sub={"x": "e", "A": CONF,
                        "ph": "<. ( 1st ` e ) , ( ( 2nd ` e ) ` 0 ) >. e. "
                        "dom D"})
pf.s("eqsstrd", [d, r])
thm("tmstepdmss",
    "The step function of a machine is defined only on configurations.",
    f"( D e. V -> dom {TD} C_ {CONF} )", pf)

C = f"( D e. TM /\\ X {TD} Y )"
pf = Pf(C)
r = pf.a("tmsteprel", [pf.h("D e. TM")])
b = pf.s("ssbrd", r, sub={"C": "X", "D": "Y"})
b = pf.s("mpd", [pf.h(f"X {TD} Y"), b])
pf.s("sylib", [b, pf.s("brxp", "", sub={"A": "X", "B": "Y", "C": CONF,
                                       "D": CONF})])
thm("tmstepbrcl",
    "Both sides of a step of a machine are configurations.",
    f"( {C} -> ( X e. {CONF} /\\ Y e. {CONF} ) )", pf)

# tmreachcl
pf = Pf(f"( ( D e. TM /\\ x e. {CONF} ) /\\ x {TD} y )")
c = pf.a("tmstepbrcl", [pf.h("D e. TM"), pf.h(f"x {TD} y")])
c = pf.s("simprd", c)
pf.ctx = f"( D e. TM /\\ x e. {CONF} )"
c = pf.s("ex", c)
c = pf.s("alrimiv", c, sub={"x": "y"})
C = f"( D e. TM /\\ X e. {CONF} /\\ {REACH('D', 'X', 'Y')} )"
pf.ctx = "D e. TM"
c = pf.s("ralrimiva", c)
pf.ctx = C
c = pf.lift(c)
pf.a("tmreachinv", [c, pf.h(f"X e. {CONF}"), pf.h(REACH("D", "X", "Y"))])
thm("tmreachcl",
    "A configuration reached from a configuration is a configuration.",
    f"( {C} -> Y e. {CONF} )", pf)

C = REACH("D", "X", "Y")
pf = Pf(C)
pf.a("rtrclorrn", [hrd(pf), pf.h(C)])
thm("tmreachrn",
    "A configuration reached from ` X ` is ` X ` or the result of a step.",
    f"( {C} -> ( X = Y \\/ Y e. ran {TD} ) )", pf)


def KEY(x):
    return f"<. ( 1st ` {x} ) , ( ( 2nd ` {x} ) ` 0 ) >."


def TRX(d, x):
    return f"( {d} ` {KEY(x)} )"


def NXT(t, x):
    """The configuration after transition ` t ` on configuration ` x ` ."""
    return (f"<. ( 1st ` ( 1st ` {t} ) ) , ( i e. ZZ |-> if ( ( i + "
            f"( 2nd ` {t} ) ) = 0 , ( 2nd ` ( 1st ` {t} ) ) , ( ( 2nd ` {x} ) "
            f"` ( i + ( 2nd ` {t} ) ) ) ) ) >.")


def NEXT(d, x):
    return NXT(TRX(d, x), x)


def NXTF(t, f):
    """The configuration after transition ` t ` on a configuration with
    tape ` f ` ."""
    return (f"<. ( 1st ` ( 1st ` {t} ) ) , ( i e. ZZ |-> if ( ( i + "
            f"( 2nd ` {t} ) ) = 0 , ( 2nd ` ( 1st ` {t} ) ) , ( {f} "
            f"` ( i + ( 2nd ` {t} ) ) ) ) ) >.")


def next_cong(pf, eq, x, feq=None, tape=None):
    """From ` ( ctx -> T1 = T2 ) ` proves ` ( ctx -> NXT(T1,x) =
    NXT(T2,x) ) ` ; with feq ` ( ctx -> f1 = f2 ) ` the tapes change too
    and x is ignored."""
    a = pf.s("fveq2d", eq, sub={"F": "1st"})
    b = pf.s("fveq2d", a, sub={"F": "1st"})
    c = pf.s("fveq2d", eq, sub={"F": "2nd"})
    d = pf.s("oveq2d", c, sub={"C": "i", "F": "+"})
    e = pf.s("eqeq1d", d, sub={"C": "0"})
    f = pf.s("fveq2d", a, sub={"F": "2nd"})
    if feq:
        g = pf.s("fveq12d", [feq, d])
    else:
        g = pf.s("fveq2d", d, sub={"F": tape or f"( 2nd ` {x} )"})
    h = pf.s("ifbieq12d", [e, f, g])
    k = pf.s("mpteq2dv", h, sub={"x": "i", "A": "ZZ"})
    return pf.s("opeq12d", [b, k])


def keysub(pf, e, x, d):
    """Proves ` ( e = x -> ( KEY(e) e. dom d <-> KEY(x) e. dom d ) ) ` ."""
    sv = pf.ctx
    pf.ctx = f"{e} = {x}"
    h = pf.h(pf.ctx)
    u1 = pf.s("fveq2d", h, sub={"F": "1st"})
    u2 = pf.s("fveq2d", h, sub={"F": "2nd"})
    u3 = pf.s("fveq1d", u2, sub={"A": "0"})
    u4 = pf.s("opeq12d", [u1, u3])
    r = pf.s("eleq1d", u4, sub={"C": f"dom {d}"})
    pf.ctx = sv
    return r


C = f"( D e. V /\\ X e. {CONF} )"
pf = Pf(C)
fu = pf.a("tmstepfun", sub={"D": "D"})
f1 = pf.a("funbrfv2b", [fu], sub={"A": "X", "B": "Y"})
d1 = pf.a("tmstepdm", [pf.h("D e. V")], sub={"e": "e"})
d2 = pf.s("eleq2d", d1, sub={"C": "X"})
d3 = pf.s("elrab3", keysub(pf, "e", "X", "D"), sub={"B": CONF})
d3 = pf.s("syl", [pf.h(f"X e. {CONF}"), d3])
d4 = pf.s("bitrd", [d2, d3])
pf.ctx = f"( {C} /\\ X e. dom {TD} )"
v1 = pf.a("tmstepfv2", [pf.h("D e. V"), pf.h(f"X e. dom {TD}")])
v2 = pf.s("eqeq1d", v1, sub={"C": "Y"})
v3 = pf.s("eqcom", "", sub={"A": NEXT("D", "X"), "B": "Y"})
v4 = pf.s("bitrdi", [v2, v3])
pf.ctx = C
v5 = pf.s("ex", v4)
v6 = pf.s("pm5.32d", v5)
v7 = pf.s("anbi1d", d4, sub={"th": f"Y = {NEXT('D', 'X')}"})
pf.s("3bitrd", [f1, v6, v7])
thm("tmstepbrv",
    "A step of a machine from a configuration ` X ` in relation form:  "
    "the state and scanned symbol of ` X ` have a transition, and ` Y ` "
    "is the configuration after it.",
    f"( {C} -> ( X {TD} Y <-> ( {KEY('X')} e. dom D /\\ "
    f"Y = {NEXT('D', 'X')} ) ) )", pf)

C = "( E e. TM /\\ D C_ E )"
pf = Pf(f"( {C} /\\ x {TD} y )")
ev = pf.a("elex", [pf.h("E e. TM")])
dv = pf.a("ssexg", [pf.h("D C_ E"), ev])
rel = pf.s("simprd", hrd(pf))
xd = pf.a("releldm", [rel, pf.h(f"x {TD} y")])
xc = pf.s("sseldd", [pf.a("tmstepdmss", [dv]), xd])
b0 = pf.a("tmstepbrv", [dv, xc], sub={"Y": "y"})
b1 = pf.s("mpbid", [pf.h(f"x {TD} y"), b0])
kd, yn = pf.s("simpld", b1), pf.s("simprd", b1)
ke = pf.s("sseldd", [pf.a("dmss", [pf.h("D C_ E")]), kd])
fe = pf.a("tmfun", [pf.h("E e. TM")])
eq = pf.a("funssfv", [fe, pf.h("D C_ E"), kd])
eq = pf.s("eqcomd", eq)
cg = next_cong(pf, eq, "x")
yne = pf.s("eqtrd", [yn, cg])
b2 = pf.a("tmstepbrv", [ev, xc], sub={"Y": "y"})
b3 = pf.s("mpbird", [pf.s("jca", [ke, yne]), b2])
pf.ctx = C
b4 = pf.s("ex", b3)
df1 = pf.s("df-br", "", sub={"A": "x", "B": "y", "R": TD})
df2 = pf.s("df-br", "", sub={"A": "x", "B": "y", "R": TE})
b5 = pf.s("3imtr3g", [b4, df1, df2])
pf.s("relssdv", [pf.s("simprd", hrd(pf)), b5])
thm("tmstepss",
    "A machine contained in a machine ` E ` has fewer steps:  its step "
    "function is contained in that of ` E ` .",
    f"( {C} -> {TD} C_ {TE} )", pf)

C = f"( ( E e. TM /\\ D C_ E ) /\\ ( X e. dom {TD} /\\ X {TE} Y ) )"
pf = Pf(C)
TDX = f"( {TD} ` X )"
f1 = pf.a("funfvbrb", [pf.a("tmstepfun", sub={"D": "D"})], sub={"A": "X"})
f2 = pf.s("mpbid", [pf.h(f"X e. dom {TD}"), f1])
ss = pf.a("tmstepss", [pf.h("E e. TM"), pf.h("D C_ E")])
f3 = pf.s("ssbrd", ss, sub={"C": "X", "D": TDX})
f4 = pf.s("mpd", [f2, f3])
fe = pf.a("tmstepfun", sub={"D": "E"})
g1 = pf.s("mpd", [f4, pf.a("funbrfv", [fe], sub={"A": "X", "B": TDX})])
g2 = pf.s("mpd", [pf.h(f"X {TE} Y"),
                  pf.a("funbrfv", [fe], sub={"A": "X", "B": "Y"})])
g3 = pf.s("eqtr3d", [g1, g2])
g4 = pf.s("breq2d", g3, sub={"C": "X", "R": TD})
pf.s("mpbid", [f2, g4])
thm("tmstepssbr",
    "A step of a machine ` E ` from a configuration where the smaller "
    "machine ` D ` has a transition is a step of ` D ` .",
    f"( {C} -> X {TD} Y )", pf)

C = f"( ( E e. TM /\\ D C_ E ) /\\ {REACH('D', 'X', 'Y')} )"
pf = Pf(C)
ss = pf.a("tmstepss", [pf.h("E e. TM"), pf.h("D C_ E")])
he = hrd(pf, "E")
t = pf.s("3jca", [pf.s("simpld", he), pf.s("simprd", he), ss])
pf.a("rtrclorss", [t, pf.h(REACH("D", "X", "Y"))])
thm("tmreachss",
    "A run of a machine is a run of every machine containing it.",
    f"( {C} -> {REACH('E', 'X', 'Y')} )", pf)

HYP = f"A. x e. P A. y ( x {TE} y -> ( x e. dom {TD} /\\ y e. P ) )"
HYP2 = f"A. x e. P A. y ( x {TE} y -> ( x {TD} y /\\ y e. P ) )"
C = f"( ( E e. TM /\\ D C_ E ) /\\ {HYP} /\\ ( X e. P /\\ " \
    f"{REACH('E', 'X', 'Y')} ) )"
pf = Pf(f"( ( ( E e. TM /\\ D C_ E ) /\\ ( x {TE} y -> ( x e. dom {TD} /\\ "
        f"y e. P ) ) ) /\\ x {TE} y )")
w = pf.s("mpd", [pf.h(f"x {TE} y"),
                 pf.h(f"( x {TE} y -> ( x e. dom {TD} /\\ y e. P ) )")])
xd, yp = pf.s("simpld", w), pf.s("simprd", w)
st = pf.a("tmstepssbr", [pf.h("( E e. TM /\\ D C_ E )"),
                         pf.s("jca", [xd, pf.h(f"x {TE} y")])],
          sub={"X": "x", "Y": "y"})
w = pf.s("jca", [st, yp])
pf.ctx = f"( ( E e. TM /\\ D C_ E ) /\\ ( x {TE} y -> ( x e. dom {TD} /\\ " \
    "y e. P ) ) )"
w = pf.s("ex", w)
pf.ctx = "( E e. TM /\\ D C_ E )"
w = pf.s("ex", w)
w = pf.s("alimdv", w, sub={"x": "y"})
w = pf.s("ralimdv", w, sub={"x": "x", "A": "P"})
pf.ctx = C
w = pf.s("mpd", [pf.h(HYP), pf.lift(w)])
j = pf.s("jca", [hrd(pf), hrd(pf, "E")])
k = pf.s("jca", [pf.h("X e. P"), pf.h(REACH("E", "X", "Y"))])
pf.a("rtrclorres", [j, w, k])
thm("tmreachres",
    "A run of a machine ` E ` from ` X ` that stays in a set ` P ` of "
    "configurations, from which ` E ` steps only where the smaller machine "
    "` D ` has a transition, is a run of ` D ` .",
    f"( {C} -> ( {REACH('D', 'X', 'Y')} /\\ Y e. P ) )", pf)


def tpz(pf):
    """Proves ` ( ctx -> { -u 1 , 0 , 1 } C_ ZZ ) ` ."""
    sv = pf.ctx
    pf.ctx = None
    n1 = pf.s("negex", "", sub={"A": "1"})
    c0 = pf.s("c0ex", "")
    c1 = pf.s("1ex", "")
    t = pf.s("tpss", [n1, c0, c1], sub={"D": "ZZ"})
    z = pf.s("3pm3.2i", [pf.s("neg1z", ""), pf.s("0z", ""), pf.s("1z", "")])
    r = pf.s("mpbi", [z, t])
    pf.ctx = sv
    return r if sv is None else pf.s("a1i", r, f"( {sv} -> {TP} C_ ZZ )")


C = f"( D e. TM /\\ X {TD} Y )"
pf = Pf(C)
xc = pf.s("simpld", pf.a("tmstepbrcl", [pf.h("D e. TM"), pf.h(f"X {TD} Y")]))
dv = pf.a("elex", [pf.h("D e. TM")])
b = pf.s("mpbid", [pf.h(f"X {TD} Y"), pf.a("tmstepbrv", [dv, xc],
                                           sub={"Y": "Y"})])
kd, yn = pf.s("simpld", b), pf.s("simprd", b)
rn = pf.a("fvelrn", [pf.a("tmfun", [pf.h("D e. TM")]), kd])
pf.s("3jca", [xc, rn, yn])
thm("tmstepbrel",
    "A step of a machine from ` X ` to ` Y ` :  ` X ` is a configuration, "
    "the transition used is in the range of the machine and ` Y ` is the "
    "configuration after it.",
    f"( {C} -> ( X e. {CONF} /\\ {TRX('D', 'X')} e. ran D /\\ "
    f"Y = {NEXT('D', 'X')} ) )", pf)

QT = "<. Q , T >."
K0 = "<. Q , ( T ` 0 ) >."
C = f"( D e. V /\\ Q e. NN0 /\\ T e. {TAPES} )"
pf = Pf(C)
qt = pf.a("opelxpi", [pf.h("Q e. NN0"), pf.h(f"T e. {TAPES}")])
b = pf.a("tmstepbrv", [pf.h("D e. V"), qt], sub={"Y": "Y"})
p1 = pf.a("op1stg", [pf.h("Q e. NN0"), pf.h(f"T e. {TAPES}")])
p2 = pf.a("op2ndg", [pf.h("Q e. NN0"), pf.h(f"T e. {TAPES}")])
p3 = pf.s("fveq1d", p2, sub={"A": "0"})
k = pf.s("opeq12d", [p1, p3])
e1 = pf.s("eleq1d", k, sub={"C": "dom D"})
tr = pf.s("fveq2d", k, sub={"F": "D"})
nx = next_cong(pf, tr, None, feq=p2)
e2 = pf.s("eqeq2d", nx, sub={"C": "Y"})
e3 = pf.s("anbi12d", [e1, e2])
pf.s("bitrd", [b, e3])
thm("tmstepbrop",
    f"A step of a machine from a configuration {m(QT)} in relation form, "
    "see ~ tmstepbrv .",
    f"( {C} -> ( {QT} {TD} Y <-> ( {K0} e. dom D /\\ "
    f"Y = {NXTF('( D ` ' + K0 + ' )', 'T')} ) ) )", pf)

# tmstepsym
AT = "( NN0 X. ( A ^m ZZ ) )"
HA = f"( D e. TM /\\ ran D C_ ( ( NN0 X. A ) X. {TP} ) /\\ A C_ NN0 )"
C = f"( {HA} /\\ ( X e. {AT} /\\ X {TD} Y ) )"
pf = Pf(C)
el = pf.a("tmstepbrel", [pf.h("D e. TM"), pf.h(f"X {TD} Y")])
T = TRX("D", "X")
tr = pf.s("sseldd", [pf.h(f"ran D C_ ( ( NN0 X. A ) X. {TP} )"),
                     pf.s("simp2d", el)])
yn = pf.s("simp3d", el)
t1 = pf.a("xp1st", [tr])
t11 = pf.a("xp1st", [t1])
t12 = pf.a("xp2nd", [t1])
t2 = pf.s("sseldd", [tpz(pf), pf.a("xp2nd", [tr])])
x2 = pf.a("elmapi", [pf.a("xp2nd", [pf.h(f"X e. {AT}")])])
pf.ctx = f"( {C} /\\ i e. ZZ )"
iz = pf.h("i e. ZZ")
a = pf.s("zaddcld", [iz, pf.lift(t2)])
v = pf.s("ffvelcdmd", [pf.lift(x2), a])
ic = pf.s("ifcld", [pf.lift(t12), v],
          sub={"ps": f"( i + ( 2nd ` {T} ) ) = 0"})
pf.ctx = C
MPT = (f"( i e. ZZ |-> if ( ( i + ( 2nd ` {T} ) ) = 0 , ( 2nd ` ( 1st ` "
       f"{T} ) ) , ( ( 2nd ` X ) ` ( i + ( 2nd ` {T} ) ) ) ) )")
fm = pf.s("fmptd", [ic, pf.s("eqid", "", sub={"A": MPT})])
av = pf.a("ssexg", [pf.h("A C_ NN0"), pf.a("nn0ex")])
me = pf.a("elmapg", [av, pf.a("zex")], sub={"C": MPT})
mm = pf.s("mpbird", [fm, me])
op = pf.a("opelxpi", [t11, mm])
pf.s("eqeltrd", [yn, op])
thm("tmstepsym",
    "Bounded alphabet:  if every symbol written by a machine is in ` A ` , "
    "a step from a configuration whose tape has all its symbols in ` A ` "
    "leads to such a configuration.",
    f"( {C} -> Y e. {AT} )", pf)

C = f"( {HA} /\\ ( X e. {AT} /\\ {REACH('D', 'X', 'Y')} ) )"
pf = Pf(f"( ( {HA} /\\ x e. {AT} ) /\\ x {TD} y )")
w = pf.a("tmstepsym", [pf.h(HA), pf.s("jca", [pf.h(f"x e. {AT}"),
                                             pf.h(f"x {TD} y")])],
         sub={"X": "x", "Y": "y"})
pf.ctx = f"( {HA} /\\ x e. {AT} )"
w = pf.s("alrimiv", pf.s("ex", w), sub={"x": "y"})
pf.ctx = HA
w = pf.s("ralrimiva", w)
pf.ctx = C
pf.a("tmreachinv", [pf.lift(w), pf.h(f"X e. {AT}"),
                    pf.h(REACH("D", "X", "Y"))])
thm("tmreachsym",
    "Bounded alphabet:  if every symbol written by a machine is in ` A ` , "
    "every configuration reached from a configuration whose tape has all "
    "its symbols in ` A ` is such a configuration.",
    f"( {C} -> Y e. {AT} )", pf)

RU = "<. R , U >."
C = (f"( {HA} /\\ ( Q e. NN0 /\\ T e. ( A ^m ZZ ) ) /\\ "
     f"{REACH('D', QT, RU)} )")
pf = Pf(C)
qt = pf.a("opelxpi", [pf.h("Q e. NN0"), pf.h("T e. ( A ^m ZZ )")])
y = pf.a("tmreachsym", [pf.h(HA), pf.s("jca", [qt, pf.h(REACH("D", QT,
                                                               RU))])])
pf.s("sylib", [y, pf.s("opelxp", "", sub={"A": "R", "B": "U", "C": "NN0",
                                         "D": "( A ^m ZZ )"})])
pf.s("simprd", pf.steps[-1][0])
thm("tmreachsymop",
    "Bounded alphabet for runs written with ordered pairs, see "
    "~ tmreachsym .",
    f"( {C} -> U e. ( A ^m ZZ ) )", pf)

# tmreachst
HSt = f"( D e. TM /\\ ran D C_ ( ( S X. NN0 ) X. {TP} ) )"
C = f"( {HSt} /\\ ( ( 1st ` X ) e. S /\\ {REACH('D', 'X', 'Y')} ) )"
pf = Pf(C)
o = pf.a("tmreachrn", [pf.h(REACH("D", "X", "Y"))])


def _l(pf):
    e = pf.s("fveq2d", pf.h("X = Y"), sub={"F": "1st"})
    e = pf.s("eleq1d", e, sub={"C": "S"})
    return pf.s("mpbid", [pf.h("( 1st ` X ) e. S"), e])


def _r(pf):
    yv = pf.a("elex", [pf.h(f"Y e. ran {TD}")])
    # The context is free of x, so turn membership in the range into an
    # existential and eliminate it.
    sv = pf.ctx
    pf.ctx = None
    er = pf.s("elrng", "", sub={"A": "Y", "B": TD, "V": "_V", "x": "x"})
    pf.ctx = sv
    er = pf.s("syl", [yv, er])
    er = pf.s("mpbid", [pf.h(f"Y e. ran {TD}"), er])

    def body(pf):
        el = pf.a("tmstepbrel", [pf.h("D e. TM"), pf.h(f"x {TD} Y")])
        T = TRX("D", "x")
        tr = pf.s("sseldd", [pf.h(f"ran D C_ ( ( S X. NN0 ) X. {TP} )"),
                             pf.s("simp2d", el)])
        t11 = pf.a("xp1st", [pf.a("xp1st", [tr])])
        yn = pf.s("fveq2d", pf.s("simp3d", el), sub={"F": "1st"})
        sv = pf.ctx
        pf.ctx = None
        a1 = pf.s("fvex", "", sub={"F": "1st", "A": f"( 1st ` {T} )"})
        a2 = pf.s("mptex", pf.s("zex", ""), sub={
            "x": "i", "A": "ZZ",
            "B": f"if ( ( i + ( 2nd ` {T} ) ) = 0 , ( 2nd ` ( 1st ` {T} ) )"
                 f" , ( ( 2nd ` x ) ` ( i + ( 2nd ` {T} ) ) ) )"})
        o1 = pf.s("op1st", [a1, a2])
        pf.ctx = sv
        y1 = pf.s("eqtrdi", [yn, o1])
        return pf.s("eqeltrd", [y1, t11])
    w = exel(pf, "x", f"x {TD} Y", body)
    return pf.s("mpd", [er, w])


cases(pf, o, _l, _r)
thm("tmreachst",
    "Bounded states:  if every state entered by a machine is in ` S ` , "
    "every configuration reached from a configuration with state in ` S ` "
    "has its state in ` S ` .",
    f"( {C} -> ( 1st ` Y ) e. S )", pf)


# Relabeling the states of a machine:  every state is increased by K.

def WP(v):
    return f"<. ( ( 1st ` {v} ) - K ) , ( 2nd ` {v} ) >."


SHD = "{ p e. ( NN0 X. NN0 ) | " + WP("p") + " e. dom D }"


def shv(w):
    return (f"<. <. ( ( 1st ` ( 1st ` {w} ) ) + K ) , ( 2nd ` ( 1st ` {w} ) )"
            f" >. , ( 2nd ` {w} ) >.")


WQ = f"( D ` {WP('q')} )"
SH = f"( q e. {SHD} |-> {shv(WQ)} )"
HSH = f"( D e. TM /\\ K e. NN0 /\\ E = {SH} )"
SHT = ("For a machine ` D ` and ` K e. NN0 ` , ` E ` is the machine "
       "whose transitions are those of ` D ` with all states increased by "
       "` K ` .  ")


def eqsub(pf, a, b, body):
    """Proves ` ( a = b -> X(a) = X(b) ) ` or the biconditional, where body
    builds the congruence from the step ` ( a = b -> a = b ) ` ."""
    sv = pf.ctx
    pf.ctx = f"{a} = {b}"
    r = body(pf, pf.h(pf.ctx))
    pf.ctx = sv
    return r


def wp_cong(pf, e):
    """From ` ( ctx -> a = b ) ` proves ` ( ctx -> WP(a) = WP(b) ) ` ."""
    f1 = pf.s("fveq2d", e, sub={"F": "1st"})
    f1 = pf.s("oveq1d", f1, sub={"C": "K", "F": "-"})
    f2 = pf.s("fveq2d", e, sub={"F": "2nd"})
    return pf.s("opeq12d", [f1, f2])


def shv_cong(pf, e):
    """From ` ( ctx -> w1 = w2 ) ` proves ` ( ctx -> shv(w1) = shv(w2) ) ` ."""
    a = pf.s("fveq2d", e, sub={"F": "1st"})
    b = pf.s("fveq2d", a, sub={"F": "1st"})
    b = pf.s("oveq1d", b, sub={"C": "K", "F": "+"})
    c = pf.s("fveq2d", a, sub={"F": "2nd"})
    d = pf.s("opeq12d", [b, c])
    f = pf.s("fveq2d", e, sub={"F": "2nd"})
    return pf.s("opeq12d", [d, f])


def shd_el(pf, v):
    """` ( v e. SHD <-> ( v e. ( NN0 X. NN0 ) /\\ WP(v) e. dom D ) ) ` ."""
    def body(pf, h):
        return pf.s("eleq1d", wp_cong(pf, h), sub={"C": "dom D"})
    sv = pf.ctx
    pf.ctx = None
    r = pf.s("elrab", eqsub(pf, "p", v, body), sub={"B": "( NN0 X. NN0 )"})
    pf.ctx = sv
    return r


# tmshdmeq
pf = Pf(HSH)
o = pf.s("opex", "", sub={"A": f"<. ( ( 1st ` ( 1st ` {WQ} ) ) + K ) , "
                               f"( 2nd ` ( 1st ` {WQ} ) ) >.",
                          "B": f"( 2nd ` {WQ} )"})
pf.ctx = None
r = pf.s("rgenw", o, sub={"x": "q", "A": SHD})
d = pf.s("ax-mp", [r, pf.s("dmmptg", "", sub={"x": "q", "A": SHD,
                                              "B": shv(WQ), "V": "_V"})])
pf.ctx = HSH
e = pf.s("dmeqd", pf.h(f"E = {SH}"))
pf.s("eqtrdi", [e, d])
thm("tmshdmeq", SHT + "The domain of ` E ` .",
    f"( {HSH} -> dom E = {SHD} )", pf)

# tmshdmel
AS = "<. A , S >."
C = f"( {HSH} /\\ ( A e. NN0 /\\ S e. NN0 ) )"
pf = Pf(C)
d = pf.s("eleq2d", pf.a("tmshdmeq", [pf.h(HSH)]), sub={"C": AS})
asn = pf.a("opelxpi", [pf.h("A e. NN0"), pf.h("S e. NN0")])


def body(pf, h):
    return pf.s("eleq1d", wp_cong(pf, h), sub={"C": "dom D"})


sv = pf.ctx
pf.ctx = None
r = pf.s("elrab3", eqsub(pf, "p", AS, body), sub={"B": "( NN0 X. NN0 )"})
pf.ctx = sv
r = pf.s("syl", [asn, r])
p1 = pf.a("op1stg", [pf.h("A e. NN0"), pf.h("S e. NN0")])
p1 = pf.s("oveq1d", p1, sub={"C": "K", "F": "-"})
p2 = pf.a("op2ndg", [pf.h("A e. NN0"), pf.h("S e. NN0")])
w = pf.s("eleq1d", pf.s("opeq12d", [p1, p2]), sub={"C": "dom D"})
pf.s("3bitrd", [d, r, w])
thm("tmshdmel", SHT + "A pair of a state and a symbol is in the domain "
    "of ` E ` if and only if the pair with the state decreased by ` K ` is "
    "in the domain of ` D ` .",
    f"( {C} -> ( {AS} e. dom E <-> <. ( A - K ) , S >. e. dom D ) )", pf)

QS = "<. Q , S >."
QKS = "<. ( Q + K ) , S >."
C = f"( {HSH} /\\ ( Q e. NN0 /\\ S e. NN0 ) )"
pf = Pf(C)
qk = pf.s("nn0addcld", [pf.h("Q e. NN0"), pf.h("K e. NN0")])
a = pf.a("tmshdmel", [pf.h(HSH), pf.s("jca", [qk, pf.h("S e. NN0")])])
pc = pf.a("pncan", [pf.s("nn0cnd", pf.h("Q e. NN0")),
                    pf.s("nn0cnd", pf.h("K e. NN0"))])
b = pf.s("eleq1d", pf.s("opeq1d", pc, sub={"C": "S"}), sub={"C": "dom D"})
pf.s("bitrd", [a, b])
thm("tmshdmel2", SHT + "A pair is in the domain of ` D ` if and only if "
    "the pair with the state increased by ` K ` is in the domain of ` E ` .",
    f"( {C} -> ( {QKS} e. dom E <-> {QS} e. dom D ) )", pf)

# tmshfv
C = f"( {HSH} /\\ ( Q e. NN0 /\\ S e. NN0 /\\ {QS} e. dom D ) )"
pf = Pf(C)
qk = pf.s("nn0addcld", [pf.h("Q e. NN0"), pf.h("K e. NN0")])
pc = pf.a("pncan", [pf.s("nn0cnd", pf.h("Q e. NN0")),
                    pf.s("nn0cnd", pf.h("K e. NN0"))])
dm = pf.a("tmshdmel2", [pf.h(HSH), pf.s("jca", [pf.h("Q e. NN0"),
                                                pf.h("S e. NN0")])])
dm = pf.s("mpbird", [pf.h(f"{QS} e. dom D"), dm])
dm = pf.s("eleqtrd", [dm, pf.a("tmshdmeq", [pf.h(HSH)])])
def body(pf, h):
    return shv_cong(pf, pf.s("fveq2d", wp_cong(pf, h), sub={"F": "D"}))


sv = pf.ctx
pf.ctx = None
cs = eqsub(pf, "q", QKS, body)
pf.ctx = sv
WK = f"( D ` {WP(QKS)} )"
ox = pf.a("opex", sub={"A": f"<. ( ( 1st ` ( 1st ` {WK} ) ) + K ) , "
                            f"( 2nd ` ( 1st ` {WK} ) ) >.",
                       "B": f"( 2nd ` {WK} )"})
v = pf.s("fvmptd3", [pf.s("eqid", "", sub={"A": SH}), cs, dm, ox])
o1 = pf.a("op1stg", [qk, pf.h("S e. NN0")])
o1 = pf.s("oveq1d", o1, sub={"C": "K", "F": "-"})
o1 = pf.s("eqtrd", [o1, pc])
o2 = pf.a("op2ndg", [qk, pf.h("S e. NN0")])
w = pf.s("fveq2d", pf.s("opeq12d", [o1, o2]), sub={"F": "D"})
w = shv_cong(pf, w)
v = pf.s("eqtrd", [v, w])
e = pf.s("fveq1d", pf.h(f"E = {SH}"), sub={"A": QKS})
v = pf.s("eqtrd", [e, v])
thm("tmshfv", SHT + "The transition of ` E ` at a shifted state.",
    f"( {C} -> ( E ` {QKS} ) = {shv('( D ` ' + QS + ' )')} )", pf)


def shz(pf):
    """In the context ` ( HSH /\\ q e. SHD ) ` returns facts about ` q ` and
    the transition ` W = ( D ` WP(q) ) ` ."""
    r = pf.s("sylib", [pf.h(f"q e. {SHD}"), shd_el(pf, "q")])
    f = dict(qn=pf.s("simpld", r), wd=pf.s("simprd", r))
    tf = pf.a("tmf", [pf.h("D e. TM")])
    f["w"] = pf.s("ffvelcdmd", [tf, f["wd"]])
    w1 = pf.a("xp1st", [f["w"]])
    f["a"] = pf.a("xp1st", [w1])
    f["s"] = pf.a("xp2nd", [w1])
    f["m"] = pf.a("xp2nd", [f["w"]])
    wn = pf.s("sseldd", [pf.a("tmdmss", [pf.h("D e. TM")]), f["wd"]])
    o1 = pf.s("op1st", [pf.s("ovex", "", sub={"A": "( 1st ` q )", "B": "K",
                                             "F": "-"}),
                        pf.s("fvex", "", sub={"F": "2nd", "A": "q"})])
    f["q1"] = pf.s("eqeltrrd", [pf.s("a1i", o1, f"( {pf.ctx} -> "
                                     f"( 1st ` {WP('q')} ) = ( ( 1st ` q ) "
                                     "- K ) )"),
                                pf.a("xp1st", [wn])])
    return f


# tmshtm
HK = "( D e. TM /\\ K e. NN0 )"
pf = Pf(f"( {HK} /\\ q e. {SHD} )")
f = shz(pf)
v = pf.a("opelxpi", [pf.s("nn0addcld", [f["a"], pf.h("K e. NN0")]), f["s"]])
v = pf.a("opelxpi", [v, f["m"]])
pf.ctx = HK
fm = pf.s("fmptd", [v, pf.s("eqid", "", sub={"A": SH})])
pf.ctx = HSH
fm = pf.s("mpbird", [pf.lift(fm), pf.s("feq1d", pf.h(f"E = {SH}"),
                              sub={"A": SHD, "B": OUT})])
sv = pf.ctx
pf.ctx = None
nn = pf.s("xpex", [pf.s("nn0ex", ""), pf.s("nn0ex", "")])
ou = pf.s("xpex", [nn, pf.s("tpex", "", sub={"A": "-u 1", "B": "0",
                                             "C": "1"})])
pf.ctx = sv
j1 = pf.s("jca", [pf.s("a1i", ou, f"( {HSH} -> {OUT} e. _V )"),
                  pf.s("a1i", nn, f"( {HSH} -> {NN} e. _V )")])
ss = pf.a("ssrab2", sub={"x": "p", "A": NN, "ph": f"{WP('p')} e. dom D"})
pm = pf.a("elpm2r", [j1, pf.s("jca", [fm, ss])])
# Finiteness:  the domain is in the image of dom D under a shift map.
G = "( w e. _V |-> <. ( ( 1st ` w ) + K ) , ( 2nd ` w ) >. )"
pf.ctx = f"( {HK} /\\ q e. {SHD} )"
f = shz(pf)
sv = pf.ctx
pf.ctx = None
o = pf.s("opex", "", sub={"A": "( ( 1st ` w ) + K )", "B": "( 2nd ` w )"})
gfn = pf.s("fnmpti", [o, pf.s("eqid", "", sub={"A": G})])


def body(pf, h):
    a = pf.s("fveq2d", h, sub={"F": "1st"})
    a = pf.s("oveq1d", a, sub={"C": "K", "F": "+"})
    b = pf.s("fveq2d", h, sub={"F": "2nd"})
    return pf.s("opeq12d", [a, b])


WPq = WP("q")
gv = pf.s("fvmpt", [eqsub(pf, "w", WPq, body),
                    pf.s("eqid", "", sub={"A": G}),
                    pf.s("opex", "", sub={"A": f"( ( 1st ` {WPq} ) + K )",
                                          "B": f"( 2nd ` {WPq} )"})])
gv = pf.s("ax-mp", [pf.s("opex", "", sub={"A": "( ( 1st ` q ) - K )",
                                         "B": "( 2nd ` q )"}), gv])
oa = pf.s("ovex", "", sub={"A": "( 1st ` q )", "B": "K", "F": "-"})
ob = pf.s("fvex", "", sub={"F": "2nd", "A": "q"})
o1 = pf.s("oveq1i", pf.s("op1st", [oa, ob]), sub={"C": "K", "F": "+"})
o2 = pf.s("op2nd", [oa, ob])
o3 = pf.s("opeq12i", [o1, o2])
gv = pf.s("eqtri", [gv, o3])
pf.ctx = sv
q1 = pf.a("xp1st", [f["qn"]])
nc = pf.a("npcan", [pf.s("nn0cnd", q1), pf.s("nn0cnd", pf.h("K e. NN0"))])
nc = pf.s("opeq1d", nc, sub={"C": "( 2nd ` q )"})
gq = pf.s("eqtrd", [pf.s("a1i", gv, f"( {pf.ctx} -> ( {G} ` {WPq} ) = "
                         f"<. ( ( ( 1st ` q ) - K ) + K ) , ( 2nd ` q ) >. )"),
                    nc])
gq = pf.s("eqtrd", [pf.a("1st2nd2", [f["qn"]]), pf.s("eqcomd", gq)])
im = pf.a("fnfvima", [pf.s("a1i", gfn, f"( {pf.ctx} -> {G} Fn _V )"),
                      pf.a("ssv", sub={"A": "dom D"}), f["wd"]])
qi = pf.s("eqeltrd", [gq, im])
pf.ctx = HK
qi = pf.s("ex", qi)
sub_ = pf.s("ssrdv", qi)
pf.ctx = HSH
sub_ = pf.lift(sub_)
ifi = pf.a("imafi", [pf.a("funmpt", sub={"x": "w", "A": "_V",
                                         "B": "<. ( ( 1st ` w ) + K ) , "
                                              "( 2nd ` w ) >."}),
                     pf.a("dmfi", [pf.s("simprd", pf.s("sylib", [
                         pf.h("D e. TM"),
                         pf.s("eltm", "", sub={"D": "D"})]))])])
dfi = pf.a("ssfi", [ifi, sub_])
mfi = pf.a("mptfi", [dfi], sub={"x": "q", "B": shv(WQ)})
efi = pf.s("mpbird", [mfi, pf.s("eleq1d", pf.h(f"E = {SH}"),
                                sub={"C": "Fin"})])
pf.s("sylanbrc", [pm, efi, pf.s("eltm", "", sub={"D": "E"})])
thm("tmshtm", SHT + "Then ` E ` is a machine.",
    f"( {HSH} -> E e. TM )", pf)

UK = "( ZZ>= ` K )"
pf = Pf(f"( {HK} /\\ q e. {SHD} )")
f = shz(pf)
kz = pf.s("nn0zd", pf.h("K e. NN0"))
u = pf.a("nn0pzuz", [f["q1"], kz])
q1 = pf.a("xp1st", [f["qn"]])
nc = pf.a("npcan", [pf.s("nn0cnd", q1), pf.s("nn0cnd", pf.h("K e. NN0"))])
u = pf.s("eqeltrrd", [nc, u])
v = pf.a("opelxpi", [u, pf.a("xp2nd", [f["qn"]])])
v = pf.s("eqeltrd", [pf.a("1st2nd2", [f["qn"]]), v])
pf.ctx = HK
v = pf.s("ssrdv", pf.s("ex", v))
pf.ctx = HSH
pf.s("eqsstrd", [pf.a("tmshdmeq", [pf.h(HSH)]), pf.lift(v)])
thm("tmshdmss", SHT + "The states in the domain of ` E ` are at least "
    "` K ` .",
    f"( {HSH} -> dom E C_ ( {UK} X. NN0 ) )", pf)

pf = Pf(f"( {HK} /\\ q e. {SHD} )")
f = shz(pf)
u = pf.a("nn0pzuz", [f["a"], pf.s("nn0zd", pf.h("K e. NN0"))])
v = pf.a("opelxpi", [pf.a("opelxpi", [u, f["s"]]), f["m"]])
pf.ctx = HK
v = pf.s("ralrimiva", v)
pf.ctx = HSH
v = pf.lift(v)
r = pf.s("rnmptss", pf.s("eqid", "", sub={"A": SH}),
         sub={"C": f"( ( {UK} X. NN0 ) X. {TP} )"})
r = pf.s("syl", [v, r])
pf.s("eqsstrd", [pf.s("rneqd", pf.h(f"E = {SH}")), r])
thm("tmshrnss", SHT + "The states entered by ` E ` are at least ` K ` .",
    f"( {HSH} -> ran E C_ ( ( {UK} X. NN0 ) X. {TP} ) )", pf)

# tmshstep
QT, RU = "<. Q , T >.", "<. R , U >."
QKT, RKU = "<. ( Q + K ) , T >.", "<. ( R + K ) , U >."
K0 = "<. Q , ( T ` 0 ) >."
QK0 = "<. ( Q + K ) , ( T ` 0 ) >."
HQT = f"( Q e. NN0 /\\ T e. {TAPES} )"
HRU = f"( R e. NN0 /\\ U e. {TAPES} )"
C = f"( {HSH} /\\ {HQT} /\\ {HRU} )"
pf = Pf(C)
dv = pf.a("elex", [pf.h("D e. TM")])
et = pf.a("tmshtm", [pf.h(HSH)])
ev = pf.a("elex", [et])
tf = pf.a("elmapi", [pf.h(f"T e. {TAPES}")])
t0 = pf.s("ffvelcdmd", [tf, pf.a("0z")])
qk = pf.s("nn0addcld", [pf.h("Q e. NN0"), pf.h("K e. NN0")])
a = pf.a("tmstepbrop", [dv, pf.h("Q e. NN0"), pf.h(f"T e. {TAPES}")],
         sub={"Y": RU})
b = pf.a("tmstepbrop", [ev, qk, pf.h(f"T e. {TAPES}")], sub={"Y": RKU})
dm = pf.a("tmshdmel2", [pf.h(HSH), pf.s("jca", [pf.h("Q e. NN0"), t0])])
pf.ctx = f"( {C} /\\ {K0} e. dom D )"
kd = pf.h(f"{K0} e. dom D")
ev2 = pf.a("tmshfv", [pf.h(HSH), pf.s("3jca", [pf.h("Q e. NN0"),
                                              pf.lift(t0), kd])])
nx = next_cong(pf, ev2, None, tape="T")
DK = f"( D ` {K0} )"
A_, W_, M_ = (f"( 1st ` ( 1st ` {DK} ) )", f"( 2nd ` ( 1st ` {DK} ) )",
              f"( 2nd ` {DK} )")
SV = shv(DK)
sv = pf.ctx
pf.ctx = None
ak = pf.s("ovex", "", sub={"A": A_, "B": "K", "F": "+"})
wx = pf.s("fvex", "", sub={"F": "2nd", "A": f"( 1st ` {DK} )"})
mx = pf.s("fvex", "", sub={"F": "2nd", "A": DK})
ox = pf.s("opex", "", sub={"A": f"( {A_} + K )", "B": W_})
c1 = pf.s("op1st", [ox, mx])
c2 = pf.s("eqtri", [pf.s("fveq2i", c1, sub={"F": "1st"}),
                    pf.s("op1st", [ak, wx])])
c3 = pf.s("eqtri", [pf.s("fveq2i", c1, sub={"F": "2nd"}),
                    pf.s("op2nd", [ak, wx])])
c4 = pf.s("op2nd", [ox, mx])
pf.ctx = sv


def ai(st):
    return pf.s("a1i", st, f"( {pf.ctx} -> {pf.fm(st)} )")


c2, c3, c4 = ai(c2), ai(c3), ai(c4)
d = pf.s("oveq2d", c4, sub={"C": "i", "F": "+"})
e = pf.s("eqeq1d", d, sub={"C": "0"})
g = pf.s("fveq2d", d, sub={"F": "T"})
h = pf.s("ifbieq12d", [e, c3, g])
k = pf.s("mpteq2dv", h, sub={"x": "i", "A": "ZZ"})
nE = pf.s("eqtrd", [nx, pf.s("opeq12d", [c2, k])])
TAPE = (f"( i e. ZZ |-> if ( ( i + {M_} ) = 0 , {W_} , ( T ` ( i + {M_} ) )"
        " ) )")
e1 = pf.s("eqeq2d", nE, sub={"C": RKU})
rv = pf.a("elex", [pf.h("R e. NN0")])
uv = pf.a("elex", [pf.h(f"U e. {TAPES}")])
rkv = pf.a("ovex", sub={"A": "R", "B": "K", "F": "+"})
e2 = pf.a("opthg", [rkv, uv], sub={"C": f"( {A_} + K )", "D": TAPE})
tf2 = pf.a("tmf", [pf.h("D e. TM")])
dko = pf.s("ffvelcdmd", [tf2, kd])
an = pf.a("xp1st", [pf.a("xp1st", [dko])])
e3 = pf.a("addcan2", [pf.s("nn0cnd", pf.h("R e. NN0")), pf.s("nn0cnd", an),
                      pf.s("nn0cnd", pf.h("K e. NN0"))])
e3 = pf.s("anbi1d", e3, sub={"th": f"U = {TAPE}"})
e4 = pf.s("3bitrd", [e1, e2, e3])
e5 = pf.a("opthg", [rv, uv], sub={"C": A_, "D": TAPE})
e6 = pf.s("bitr4d", [e5, e4])
pf.ctx = C
e7 = pf.s("pm5.32d", pf.s("ex", e6))
e8 = pf.s("anbi1d", pf.s("bicomd", dm),
          sub={"th": f"{RKU} = {NXTF('( E ` ' + QK0 + ' )', 'T')}"})
e9 = pf.s("3bitrd", [a, e7, e8])
pf.s("bitr4d", [e9, b])
thm("tmshstep", SHT + "A step of ` D ` corresponds to a step of ` E ` "
    "between the configurations with the states increased by ` K ` .",
    f"( {C} -> ( {QT} {TD} {RU} <-> {QKT} {TE} {RKU} ) )", pf)

# tmshdmtm
C = f"( {HSH} /\\ {HQT} )"
pf = Pf(C)
dv = pf.a("elex", [pf.h("D e. TM")])
ev = pf.a("elex", [pf.a("tmshtm", [pf.h(HSH)])])
tf = pf.a("elmapi", [pf.h(f"T e. {TAPES}")])
t0 = pf.s("ffvelcdmd", [tf, pf.a("0z")])
qk = pf.s("nn0addcld", [pf.h("Q e. NN0"), pf.h("K e. NN0")])
a = pf.a("tmstepdmel", [ev, qk, pf.h(f"T e. {TAPES}")])
b = pf.a("tmshdmel2", [pf.h(HSH), pf.s("jca", [pf.h("Q e. NN0"), t0])])
c = pf.a("tmstepdmel", [dv, pf.h("Q e. NN0"), pf.h(f"T e. {TAPES}")])
pf.s("bitr4d", [pf.s("bitrd", [a, b]), c])
thm("tmshdmtm", SHT + "A configuration of ` D ` is halted if and only if "
    "the configuration with the state increased by ` K ` is halted for "
    "` E ` .",
    f"( {C} -> ( {QKT} e. dom {TE} <-> {QT} e. dom {TD} ) )", pf)


def FK(op):
    return f"( c e. _V |-> <. ( ( 1st ` c ) {op} K ) , ( 2nd ` c ) >. )"


def mapfv(pf, op, arg):
    """Closed ` ( arg e. _V -> ( FK ` arg ) = <. ... >. ) ` ."""
    def body(pf, h):
        a = pf.s("fveq2d", h, sub={"F": "1st"})
        a = pf.s("oveq1d", a, sub={"C": "K", "F": op})
        b = pf.s("fveq2d", h, sub={"F": "2nd"})
        return pf.s("opeq12d", [a, b])
    sv = pf.ctx
    pf.ctx = None
    r = pf.s("fvmpt", [eqsub(pf, "c", arg, body),
                       pf.s("eqid", "", sub={"A": FK(op)}),
                       pf.s("opex", "", sub={"A": f"( ( 1st ` {arg} ) {op} K )",
                                             "B": f"( 2nd ` {arg} )"})])
    pf.ctx = sv
    return r


def mapop(pf, op, a, b, an, bt, can):
    """Under the context, ` ( FK ` <. a , b >. ) = <. ( a op K ) , b >. `
    from facts a e. NN0 and b e. tapes."""
    v = pf.s("syl", [pf.a("opex", sub={"A": a, "B": b}),
                     mapfv(pf, op, f"<. {a} , {b} >.")])
    o1 = pf.a("op1stg", [an, bt])
    o1 = pf.s("oveq1d", o1, sub={"C": "K", "F": op})
    if can:
        o1 = pf.s("eqtrd", [o1, can])
    o2 = pf.a("op2ndg", [an, bt])
    return pf.s("eqtrd", [v, pf.s("opeq12d", [o1, o2])])


C = f"( {HSH} /\\ {HQT} /\\ {HRU} )"
pf = Pf(C)
# Forward:  steps of D map to steps of E.
pf.ctx = f"( {HSH} /\\ x {TD} y )"
bc = pf.a("tmstepbrcl", [pf.h("D e. TM"), pf.h(f"x {TD} y")])
xc, yc = pf.s("simpld", bc), pf.s("simprd", bc)
x1, x2 = pf.a("xp1st", [xc]), pf.a("xp2nd", [xc])
y1, y2 = pf.a("xp1st", [yc]), pf.a("xp2nd", [yc])
st = pf.a("tmshstep", [pf.h(HSH), pf.s("jca", [x1, x2]),
                       pf.s("jca", [y1, y2])])
X_ = "<. ( 1st ` x ) , ( 2nd ` x ) >."
Y_ = "<. ( 1st ` y ) , ( 2nd ` y ) >."
ex1, ey1 = pf.a("1st2nd2", [xc]), pf.a("1st2nd2", [yc])
l = pf.s("breq12d", [ex1, ey1], sub={"R": TD})
l = pf.s("mpbid", [pf.h(f"x {TD} y"), l])
l = pf.s("mpbid", [l, st])
fx = pf.s("syl", [pf.a("vex", sub={"x": "x"}), mapfv(pf, "+", "x")])
fy = pf.s("syl", [pf.a("vex", sub={"x": "y"}), mapfv(pf, "+", "y")])
r = pf.s("breq12d", [fx, fy], sub={"R": TE})
r = pf.s("mpbird", [l, r])
pf.ctx = HSH
r = pf.s("alrimiv", pf.s("alrimiv", pf.s("ex", r), sub={"x": "y"}),
         sub={"x": "x"})
pf.ctx = f"( {C} /\\ {REACH('D', QT, RU)} )"
im = pf.a("rtrclorimg", [pf.s("3jca", [hrd(pf), hrd(pf, "E"), pf.lift(r)]),
                         pf.h(REACH("D", QT, RU))])
fq = mapop(pf, "+", "Q", "T", pf.h("Q e. NN0"), pf.h(f"T e. {TAPES}"), None)
fr = mapop(pf, "+", "R", "U", pf.h("R e. NN0"), pf.h(f"U e. {TAPES}"), None)
o = pf.s("orbi12d", [pf.s("eqeq12d", [fq, fr]),
                     pf.s("breq12d", [fq, fr], sub={"R": RT(TE)})])
fwd = pf.s("mpbid", [im, o])
pf.ctx = C
fwd = pf.s("ex", fwd)
# Backward:  steps of E map to steps of D.
pf.ctx = f"( {HSH} /\\ x {TE} y )"
et = pf.a("tmshtm", [pf.h(HSH)])
bc = pf.a("tmstepbrcl", [et, pf.h(f"x {TE} y")])
xc, yc = pf.s("simpld", bc), pf.s("simprd", bc)
x1, x2 = pf.a("xp1st", [xc]), pf.a("xp2nd", [xc])
y1, y2 = pf.a("xp1st", [yc]), pf.a("xp2nd", [yc])
kb = pf.a("tmstepbrv", [pf.a("elex", [et]), xc], sub={"Y": "y"})
kd = pf.s("simpld", pf.s("mpbid", [pf.h(f"x {TE} y"), kb]))
ku = pf.s("sseldd", [pf.a("tmshdmss", [pf.h(HSH)]), kd])
ku = pf.s("simpld", pf.s("sylib", [ku, pf.s("opelxp", "", sub={
    "A": "( 1st ` x )", "B": "( ( 2nd ` x ) ` 0 )", "C": UK, "D": "NN0"})]))
q0 = pf.a("uznn0sub", [ku])
rs = pf.a("tmreachst", [pf.s("jca", [et, pf.a("tmshrnss", [pf.h(HSH)])]),
                        pf.s("jca", [ku, pf.a("tmreach1",
                                              [pf.h(f"x {TE} y")])])])
r0 = pf.a("uznn0sub", [rs])
st = pf.a("tmshstep", [pf.h(HSH), pf.s("jca", [q0, x2]),
                       pf.s("jca", [r0, y2])])
kc = pf.s("nn0cnd", pf.h("K e. NN0"))
nx = pf.a("npcan", [pf.s("nn0cnd", x1), kc])
nx = pf.s("opeq1d", nx, sub={"C": "( 2nd ` x )"})
nx = pf.s("eqtr4d", [nx, pf.a("1st2nd2", [xc])])
ny = pf.a("npcan", [pf.s("nn0cnd", y1), kc])
ny = pf.s("opeq1d", ny, sub={"C": "( 2nd ` y )"})
ny = pf.s("eqtr4d", [ny, pf.a("1st2nd2", [yc])])
b2 = pf.s("breq12d", [nx, ny], sub={"R": TE})
l = pf.s("mpbird", [pf.h(f"x {TE} y"), b2])
l = pf.s("mpbird", [l, st])
gx = pf.s("syl", [pf.a("vex", sub={"x": "x"}), mapfv(pf, "-", "x")])
gy = pf.s("syl", [pf.a("vex", sub={"x": "y"}), mapfv(pf, "-", "y")])
r = pf.s("mpbird", [l, pf.s("breq12d", [gx, gy], sub={"R": TD})])
pf.ctx = HSH
r = pf.s("alrimiv", pf.s("alrimiv", pf.s("ex", r), sub={"x": "y"}),
         sub={"x": "x"})
pf.ctx = f"( {C} /\\ {REACH('E', QKT, RKU)} )"
im = pf.a("rtrclorimg", [pf.s("3jca", [hrd(pf, "E"), hrd(pf), pf.lift(r)]),
                         pf.h(REACH("E", QKT, RKU))])
qk = pf.s("nn0addcld", [pf.h("Q e. NN0"), pf.h("K e. NN0")])
rk = pf.s("nn0addcld", [pf.h("R e. NN0"), pf.h("K e. NN0")])
pq = pf.a("pncan", [pf.s("nn0cnd", pf.h("Q e. NN0")),
                    pf.s("nn0cnd", pf.h("K e. NN0"))])
pr = pf.a("pncan", [pf.s("nn0cnd", pf.h("R e. NN0")),
                    pf.s("nn0cnd", pf.h("K e. NN0"))])
gq = mapop(pf, "-", "( Q + K )", "T", qk, pf.h(f"T e. {TAPES}"), pq)
gr = mapop(pf, "-", "( R + K )", "U", rk, pf.h(f"U e. {TAPES}"), pr)
o = pf.s("orbi12d", [pf.s("eqeq12d", [gq, gr]),
                     pf.s("breq12d", [gq, gr], sub={"R": RT(TD)})])
bwd = pf.s("mpbid", [im, o])
pf.ctx = C
bwd = pf.s("ex", bwd)
pf.s("impbid", [fwd, bwd])
thm("tmshreach", SHT + "A run of ` D ` corresponds to a run of ` E ` "
    "between the configurations with the states increased by ` K ` .",
    f"( {C} -> ( {REACH('D', QT, RU)} <-> {REACH('E', QKT, RKU)} ) )", pf)


# Tapes and unions of machines.

pf = Pf(f"( T e. {TAPES} /\\ i e. ZZ )")
iz = pf.h("i e. ZZ")
a0 = pf.s("addridd", pf.s("zcnd", iz))
e1 = pf.s("eqeq1d", a0, sub={"C": "0"})
e3 = pf.s("fveq2d", a0, sub={"F": "T"})
e2 = pf.a("eqid", sub={"A": "( T ` 0 )"})
i1 = pf.s("ifbieq12d", [e1, e2, e3])
pf.ctx = f"( ( T e. {TAPES} /\\ i e. ZZ ) /\\ i = 0 )"
i2 = pf.s("eqcomd", pf.s("fveq2d", pf.h("i = 0"), sub={"F": "T"}))
pf.ctx = f"( T e. {TAPES} /\\ i e. ZZ )"
i3 = pf.s("ifeq1da", i2, sub={"C": "( T ` i )"})
i4 = pf.a("ifid", sub={"ph": "i = 0", "A": "( T ` i )"})
i5 = pf.s("3eqtrd", [i1, i3, i4])
pf.ctx = f"T e. {TAPES}"
m1 = pf.s("mpteq2dva", i5)
m2 = pf.s("feqmptd", pf.a("elmapi", [pf.h(f"T e. {TAPES}")]),
          sub={"x": "i"})
pf.s("eqtr4d", [m1, m2])
thm("tmtapeid",
    "Writing the scanned symbol and not moving leaves the tape unchanged.",
    f"( T e. {TAPES} -> ( i e. ZZ |-> if ( ( i + 0 ) = 0 , ( T ` 0 ) , "
    "( T ` ( i + 0 ) ) ) ) = T )", pf)


def sets(pf):
    """Proves ` ( ctx -> ( OUT e. _V /\\ ( NN0 X. NN0 ) e. _V ) ) ` ."""
    sv = pf.ctx
    pf.ctx = None
    nn = pf.s("xpex", [pf.s("nn0ex", ""), pf.s("nn0ex", "")])
    ou = pf.s("xpex", [nn, pf.s("tpex", "", sub={"A": "-u 1", "B": "0",
                                                 "C": "1"})])
    r = pf.s("pm3.2i", [ou, nn])
    pf.ctx = sv
    return pf.s("a1i", r, f"( {sv} -> {pf.fm(r)} )")


def tmfin(pf, d):
    """Proves ` ( ctx -> d e. Fin ) ` from ` d e. TM ` in the context."""
    sv = pf.ctx
    pf.ctx = None
    r = pf.s("simprbi", pf.s("eltm", "", sub={"D": d}))
    pf.ctx = sv
    return pf.s("syl", [pf.h(f"{d} e. TM"), r])


C = "( D e. TM /\\ E e. TM /\\ ( dom D i^i dom E ) = (/) )"
pf = Pf(C)
fd = pf.a("tmf", [pf.h("D e. TM")])
fe = pf.a("tmf", [pf.h("E e. TM")])
fu = pf.a("fun2", [pf.s("jca", [fd, fe]), pf.h("( dom D i^i dom E ) = (/)")])
ss = pf.s("unssd", [pf.a("tmdmss", [pf.h("D e. TM")]),
                    pf.a("tmdmss", [pf.h("E e. TM")])])
pm = pf.a("elpm2r", [sets(pf), pf.s("jca", [fu, ss])])
fi = pf.a("unfi", [tmfin(pf, "D"), tmfin(pf, "E")])
pf.s("sylanbrc", [pm, fi, pf.s("eltm", "", sub={"D": "( D u. E )"})])
thm("tmun", "The union of two machines with disjoint domains is a machine.",
    f"( {C} -> ( D u. E ) e. TM )", pf)

# The completed machine.
HB2 = "( ( 0 ..^ H ) X. ( 0 ..^ B ) )"
XD = f"( {HB2} \\ dom D )"
MX = f"( z e. {XD} |-> <. <. H , ( 2nd ` z ) >. , 0 >. )"
CM = f"( D u. {MX} )"
HDR = (f"( dom D C_ ( ( 0 ..^ H ) X. NN0 ) /\\ ran D C_ ( {HB2} X. "
       f"{TP} ) )")
HCM = f"( ( D e. TM /\\ H e. NN ) /\\ {HDR} /\\ F = {CM} )"
CMT = ("Let ` D ` be a machine whose states are below ` H ` and whose "
       "written symbols are below ` B ` , and let ` F ` be ` D ` completed "
       "by a transition to the state ` H ` , writing the scanned symbol "
       "and not moving, at every state below ` H ` and symbol below ` B ` "
       "where ` D ` halts.  ")

pf = Pf(f"( H e. NN0 /\\ z e. {XD} )")
z2 = pf.a("xp2nd", [pf.a("eldifi", [pf.h(f"z e. {XD}")])])
v = pf.a("opelxpi", [pf.h("H e. NN0"), pf.a("elfzonn0", [z2])])
sv = pf.ctx
pf.ctx = None
t0 = pf.s("tpid2", pf.s("c0ex", ""), sub={"A": "-u 1", "C": "1"})
pf.ctx = sv
t0 = pf.s("a1i", t0, f"( {sv} -> 0 e. {TP} )")
v = pf.a("opelxpi", [v, t0])
pf.ctx = "H e. NN0"
fm = pf.s("fmptd", [v, pf.s("eqid", "", sub={"A": MX})])
z0 = pf.a("0nn0")
s1 = pf.a("fzossnn0", [z0], sub={"N": "H"})
s2 = pf.a("fzossnn0", [z0], sub={"N": "B"})
s3 = pf.s("sstrd", [pf.a("difss", sub={"A": HB2, "B": "dom D"}),
                    pf.a("xpss12", [s1, s2])])
pm = pf.a("elpm2r", [sets(pf), pf.s("jca", [fm, s3])])
fz1 = pf.a("fzofi", sub={"M": "0", "N": "H"})
fz2 = pf.a("fzofi", sub={"M": "0", "N": "B"})
xf = pf.a("diffi", [pf.a("xpfi", [fz1, fz2])], sub={"B": "dom D"})
fi = pf.a("mptfi", [xf], sub={"x": "z", "B": "<. <. H , ( 2nd ` z ) >. , 0 >."})
pf.s("sylanbrc", [pm, fi, pf.s("eltm", "", sub={"D": MX})])
thm("tmcmx",
    "The transitions added to a machine ` D ` to complete it form a "
    "machine.",
    f"( H e. NN0 -> {MX} e. TM )", pf)


def cmfacts(pf):
    """Closed facts:  the domain of the added transitions, disjointness and
    the domain of the completed machine."""
    sv = pf.ctx
    pf.ctx = None
    o = pf.s("opex", "", sub={"A": "<. H , ( 2nd ` z ) >.", "B": "0"})
    r = pf.s("rgenw", o, sub={"x": "z", "A": XD})
    dmx = pf.s("ax-mp", [r, pf.s("dmmptg", "", sub={
        "x": "z", "A": XD, "B": "<. <. H , ( 2nd ` z ) >. , 0 >.",
        "V": "_V"})])
    dj = pf.s("eqtri", [pf.s("ineq2i", dmx, sub={"C": "dom D"}),
                        pf.s("disjdif", "", sub={"A": "dom D", "B": HB2})])
    dc = pf.s("3eqtri", [pf.s("dmun", "", sub={"A": "D", "B": MX}),
                         pf.s("uneq2i", dmx, sub={"C": "dom D"}),
                         pf.s("undif2", "", sub={"A": "dom D", "B": HB2})])
    pf.ctx = sv
    return dmx, dj, dc


pf = Pf(HCM)
dmx, dj, dc = cmfacts(pf)
hn = pf.a("nnnn0", [pf.h("H e. NN")])
mx = pf.a("tmcmx", [hn], sub={"B": "B", "D": "D"})
u = pf.a("tmun", [pf.h("D e. TM"), mx,
                  pf.s("a1i", dj, f"( {HCM} -> {pf.fm(dj)} )")])
pf.s("mpbird", [u, pf.s("eleq1d", pf.h(f"F = {CM}"), sub={"C": "TM"})])
thm("tmcm", CMT + "Then ` F ` is a machine.", f"( {HCM} -> F e. TM )", pf)

pf = Pf(HCM)
dmx, dj, dc = cmfacts(pf)
pf.s("eqtrdi", [pf.s("dmeqd", pf.h(f"F = {CM}")), dc])
thm("tmcmdm", CMT + "The domain of ` F ` .",
    f"( {HCM} -> dom F = ( dom D u. {HB2} ) )", pf)

pf = Pf(HCM)
s2 = pf.a("fzossnn0", [pf.a("0nn0")], sub={"N": "B"})
s2 = pf.a("xpss2", [s2], sub={"C": "( 0 ..^ H )"})
u = pf.s("unssd", [pf.h("dom D C_ ( ( 0 ..^ H ) X. NN0 )"), s2])
pf.s("eqsstrd", [pf.a("tmcmdm", [pf.h(HCM)]), u])
thm("tmcmdmss", CMT + "The states in the domain of ` F ` are below "
    "` H ` .",
    f"( {HCM} -> dom F C_ ( ( 0 ..^ H ) X. NN0 ) )", pf)

QS = "<. Q , S >."
C = (f"( {HCM} /\\ ( Q e. ( 0 ..^ H ) /\\ S e. ( 0 ..^ B ) /\\ "
     f"-. {QS} e. dom D ) )")
pf = Pf(C)
dmx, dj, dc = cmfacts(pf)
e1 = pf.s("fveq1d", pf.h(f"F = {CM}"), sub={"A": QS})
fd = pf.s("sylib", [pf.a("tmfun", [pf.h("D e. TM")]),
                    pf.s("funfn", "", sub={"A": "D"})])
sv = pf.ctx
pf.ctx = None
o = pf.s("opex", "", sub={"A": "<. H , ( 2nd ` z ) >.", "B": "0"})
fx = pf.s("fnmpti", [o, pf.s("eqid", "", sub={"A": MX})])
pf.ctx = sv
fx = pf.s("a1i", fx, f"( {C} -> {pf.fm(fx)} )")
qh = pf.a("opelxpi", [pf.h("Q e. ( 0 ..^ H )"), pf.h("S e. ( 0 ..^ B )")])
qx = pf.s("sylanbrc", [qh, pf.h(f"-. {QS} e. dom D"),
                       pf.s("eldif", "", sub={"A": QS, "B": HB2,
                                              "C": "dom D"})])
dj1 = pf.a("disjdif", sub={"A": "dom D", "B": HB2})
e2 = pf.a("fvun2", [fd, fx, pf.s("jca", [dj1, qx])])


def body(pf, h):
    a = pf.s("fveq2d", h, sub={"F": "2nd"})
    a = pf.s("opeq2d", a, sub={"C": "H"})
    return pf.s("opeq1d", a, sub={"C": "0"})


sv = pf.ctx
pf.ctx = None
cs = eqsub(pf, "z", QS, body)
pf.ctx = sv
e3 = pf.s("fvmptd3", [pf.s("eqid", "", sub={"A": MX}), cs, qx,
                      pf.a("opex", sub={"A": f"<. H , ( 2nd ` {QS} ) >.",
                                        "B": "0"})])
o2 = pf.a("op2ndg", [pf.h("Q e. ( 0 ..^ H )"), pf.h("S e. ( 0 ..^ B )")])
o2 = pf.s("opeq1d", pf.s("opeq2d", o2, sub={"C": "H"}), sub={"C": "0"})
pf.s("3eqtrd", [e1, e2, pf.s("eqtrd", [e3, o2])])
thm("tmcmfv", CMT + "The transition of ` F ` where ` D ` halts.",
    f"( {C} -> ( F ` {QS} ) = <. <. H , S >. , 0 >. )", pf)

HBT = "( ( 0 ..^ H ) X. ( ( 0 ..^ B ) ^m ZZ ) )"
TF = TS("F")


def hbx(pf, x):
    """Facts about ` x e. HBT ` in the context."""
    xh = pf.h(f"{x} e. {HBT}")
    f = dict(q=pf.a("xp1st", [xh]), t=pf.a("xp2nd", [xh]))
    f["qn"] = pf.a("elfzonn0", [f["q"]])
    b0 = pf.a("fzossnn0", [pf.a("0nn0")], sub={"N": "B"})
    f["b0"] = b0
    ms = pf.a("mapss", [pf.a("nn0ex"), b0], sub={"C": "ZZ"})
    f["tt"] = pf.s("sseldd", [ms, f["t"]])
    f["t0"] = pf.s("ffvelcdmd", [pf.a("elmapi", [f["t"]]), pf.a("0z")])
    f["eq"] = pf.a("1st2nd2", [xh])
    return f


X1, X2 = "( 1st ` X )", "( 2nd ` X )"
XQT = f"<. {X1} , {X2} >."
XK0 = f"<. {X1} , ( {X2} ` 0 ) >."


def kdomf(pf, f):
    """Proves ` ( ctx -> XK0 e. dom F ) ` ."""
    k = pf.a("opelxpi", [f["q"], f["t0"]])
    k = pf.a("elun2", [k], sub={"C": "dom D"})
    return pf.s("eleqtrrd", [k, pf.a("tmcmdm", [pf.h(HCM)])])


C = f"( {HCM} /\\ X e. {HBT} )"
pf = Pf(C)
f = hbx(pf, "X")
fv = pf.a("elex", [pf.a("tmcm", [pf.h(HCM)])])
d = pf.a("tmstepdmel", [fv, f["qn"], f["tt"]])
d = pf.s("mpbird", [kdomf(pf, f), d])
pf.s("eqeltrd", [f["eq"], d])
thm("tmcmdmin", CMT + "A configuration with state below ` H ` and "
    "symbols below ` B ` is never halted for ` F ` .",
    f"( {C} -> X e. dom {TF} )", pf)

C = f"( {HCM} /\\ U e. {TAPES} )"
pf = Pf(C)
fv = pf.a("elex", [pf.a("tmcm", [pf.h(HCM)])])
hn = pf.a("nnnn0", [pf.h("H e. NN")])
d = pf.a("tmstepdmel", [fv, hn, pf.h(f"U e. {TAPES}")])
sv = pf.ctx
pf.ctx = None
n1 = pf.s("intnanr", pf.s("fzonel", "", sub={"A": "0", "B": "H"}),
          sub={"ps": "( U ` 0 ) e. NN0"})
n2 = pf.s("mtbir", [n1, pf.s("opelxp", "", sub={
    "A": "H", "B": "( U ` 0 )", "C": "( 0 ..^ H )", "D": "NN0"})])
pf.ctx = sv
n2 = pf.s("a1i", n2, f"( {C} -> {pf.fm(n2)} )")
s = pf.s("sseld", pf.a("tmcmdmss", [pf.h(HCM)]), sub={"C": "<. H , ( U ` 0 ) >."})
n3 = pf.s("mtod", [n2, s])
pf.s("mtbird", [n3, d])
thm("tmcmhdm", CMT + "A configuration with state ` H ` is halted for "
    "` F ` .",
    f"( {C} -> -. <. H , U >. e. dom {TF} )", pf)

C = f"( {HCM} /\\ ( X e. {HBT} /\\ -. X e. dom {TD} ) )"
pf = Pf(C)
f = hbx(pf, "X")
fv = pf.a("elex", [pf.a("tmcm", [pf.h(HCM)])])
dv = pf.a("elex", [pf.h("D e. TM")])
hn = pf.a("nnnn0", [pf.h("H e. NN")])
d = pf.a("tmstepdmel", [dv, f["qn"], f["tt"]])
nx = pf.s("eleq1d", f["eq"], sub={"C": f"dom {TD}"})
nx = pf.s("mtbid", [pf.h(f"-. X e. dom {TD}"), nx])
nk = pf.s("mtbid", [nx, d])
fvv = pf.a("tmcmfv", [pf.h(HCM), pf.s("3jca", [f["q"], f["t0"], nk])])
t0n = pf.a("elfzonn0", [f["t0"]])
st = pf.a("tmstepbr", [pf.s("3jca", [fv, f["qn"], f["tt"]]),
                       pf.s("3jca", [hn, t0n, pf.a("0z")]),
                       pf.s("jca", [kdomf(pf, f), fvv])])
ti = pf.a("tmtapeid", [f["tt"]])
ti = pf.s("opeq2d", ti, sub={"C": "H"})
st = pf.s("mpbid", [st, pf.s("breq2d", ti, sub={"C": XQT, "R": TF})])
pf.s("mpbird", [st, pf.s("breq1d", f["eq"],
                         sub={"C": f"<. H , {X2} >.", "R": TF})])
thm("tmcmstep", CMT + "Where ` D ` halts, ` F ` steps to the state ` H ` "
    "with the same tape.",
    f"( {C} -> X {TF} <. H , {X2} >. )", pf)


def dsubf(pf):
    """Proves ` ( ctx -> D C_ F ) ` ."""
    return pf.s("sseqtrrd", [pf.a("ssun1", sub={"A": "D", "B": MX}),
                             pf.h(f"F = {CM}")])


def ranfacts(pf):
    """From the range hypothesis:  ran D in ( ( NN0 X. ( 0 ..^ B ) ) X. TP )
    and in ( ( ( 0 ..^ H ) X. NN0 ) X. TP ) ."""
    z0 = pf.a("0nn0")
    s1 = pf.a("fzossnn0", [z0], sub={"N": "H"})
    s2 = pf.a("fzossnn0", [z0], sub={"N": "B"})
    rd = pf.h(f"ran D C_ ( {HB2} X. {TP} )")
    a = pf.a("xpss1", [pf.a("xpss1", [s1], sub={"C": "( 0 ..^ B )"})],
             sub={"C": TP})
    b = pf.a("xpss1", [pf.a("xpss2", [s2], sub={"C": "( 0 ..^ H )"})],
             sub={"C": TP})
    return pf.s("sstrd", [rd, a]), pf.s("sstrd", [rd, b]), s1, s2


C = f"( {HCM} /\\ ( X e. {HBT} /\\ X {TF} W ) )"
GOAL = (f"( ( X {TD} W /\\ W e. {HBT} ) \\/ ( -. X e. dom {TD} /\\ "
        f"W = <. H , {X2} >. ) )")
pf = Pf(C)
em = pf.a("exmid", sub={"ph": f"X e. dom {TD}"})


def _l(pf):
    f = hbx(pf, "X")
    ft = pf.a("tmcm", [pf.h(HCM)])
    st = pf.a("tmstepssbr", [pf.s("jca", [ft, dsubf(pf)]),
                             pf.s("jca", [pf.h(f"X e. dom {TD}"),
                                          pf.h(f"X {TF} W")])])
    ra, rb, s1, s2 = ranfacts(pf)
    xs = pf.s("sseldd", [pf.a("xpss1", [s1],
                                sub={"C": "( ( 0 ..^ B ) ^m ZZ )"}),
                         pf.h(f"X e. {HBT}")])
    w = pf.a("tmstepsym", [pf.s("3jca", [pf.h("D e. TM"), ra, s2]),
                           pf.s("jca", [xs, st])])
    q = pf.a("tmreachst", [pf.s("jca", [pf.h("D e. TM"), rb]),
                           pf.s("jca", [f["q"], pf.a("tmreach1", [st])])])
    wh = pf.a("opelxpi", [q, pf.a("xp2nd", [w])])
    wh = pf.s("eqeltrd", [pf.a("1st2nd2", [w]), wh])
    r = pf.s("jca", [st, wh])
    return pf.s("orcd", r, sub={"ch": f"( -. X e. dom {TD} /\\ "
                                      f"W = <. H , {X2} >. )"})


def _r(pf):
    st = pf.a("tmcmstep", [pf.h(HCM), pf.s("jca", [pf.h(f"X e. {HBT}"),
                                                  pf.h(f"-. X e. dom {TD}")])])
    fu = pf.a("tmstepfun", sub={"D": "F"})
    g1 = pf.s("mpd", [pf.h(f"X {TF} W"),
                      pf.a("funbrfv", [fu], sub={"A": "X", "B": "W"})])
    g2 = pf.s("mpd", [st, pf.a("funbrfv", [fu], sub={
        "A": "X", "B": f"<. H , {X2} >."})])
    e = pf.s("eqtr3d", [g1, g2])
    r = pf.s("jca", [pf.h(f"-. X e. dom {TD}"), e])
    return pf.s("olcd", r, sub={"ch": f"( X {TD} W /\\ W e. {HBT} )"})


cases(pf, em, _l, _r)
thm("tmcmstep2", CMT + "A step of ` F ` from a configuration with state "
    "below ` H ` and symbols below ` B ` is a step of ` D ` to such a "
    "configuration, or the step to the state ` H ` where ` D ` halts.",
    f"( {C} -> {GOAL} )", pf)

C = f"( {HCM} /\\ ( X e. {HBT} /\\ {REACH('D', 'X', 'Y')} ) )"
pf = Pf(C)
ra, rb, s1, s2 = ranfacts(pf)
xs = pf.s("sseldd", [pf.a("xpss1", [s1], sub={"C": "( ( 0 ..^ B ) ^m ZZ )"}),
                     pf.h(f"X e. {HBT}")])
w = pf.a("tmreachsym", [pf.s("3jca", [pf.h("D e. TM"), ra, s2]),
                        pf.s("jca", [xs, pf.h(REACH("D", "X", "Y"))])])
q = pf.a("tmreachst", [pf.s("jca", [pf.h("D e. TM"), rb]),
                       pf.s("jca", [pf.a("xp1st", [pf.h(f"X e. {HBT}")]),
                                    pf.h(REACH("D", "X", "Y"))])])
wh = pf.a("opelxpi", [q, pf.a("xp2nd", [w])])
pf.s("eqeltrd", [pf.a("1st2nd2", [w]), wh])
thm("tmcmreach", CMT + "A run of ` D ` from a configuration with state "
    "below ` H ` and symbols below ` B ` stays in such configurations.",
    f"( {C} -> Y e. {HBT} )", pf)

X0 = "<. 0 , T >."
BT = "( ( 0 ..^ B ) ^m ZZ )"


def x0facts(pf):
    """From ` T e. BT ` and ` H e. NN ` :  T is a tape, X0 is a
    configuration in HBT."""
    b0 = pf.a("fzossnn0", [pf.a("0nn0")], sub={"N": "B"})
    ms = pf.a("mapss", [pf.a("nn0ex"), b0], sub={"C": "ZZ"})
    tt = pf.s("sseldd", [ms, pf.h(f"T e. {BT}")])
    xc = pf.a("opelxpi", [pf.a("0nn0"), tt])
    sv = pf.ctx
    pf.ctx = None
    lb = pf.s("lbfzo0", "", sub={"A": "H"})
    pf.ctx = sv
    h0 = pf.s("sylibr", [pf.h("H e. NN"), lb])
    xh = pf.a("opelxpi", [h0, pf.h(f"T e. {BT}")])
    return tt, xc, xh


C = (f"( {HCM} /\\ ( T e. {BT} /\\ {REACH('D', X0, 'Y')} /\\ "
     f"-. Y e. dom {TD} ) )")
HY2 = f"<. H , ( 2nd ` Y ) >."
pf = Pf(C)
tt, xc, xh = x0facts(pf)
yh = pf.a("tmcmreach", [pf.h(HCM), pf.s("jca", [xh, pf.h(REACH("D", X0,
                                                                "Y"))])])
st = pf.a("tmcmstep", [pf.h(HCM), pf.s("jca", [yh, pf.h(f"-. Y e. dom "
                                                        f"{TD}")])])
ft = pf.a("tmcm", [pf.h(HCM)])
rf = pf.a("tmreachss", [pf.s("jca", [ft, dsubf(pf)]),
                        pf.h(REACH("D", X0, "Y"))])
rf = pf.a("tmreachstep", [rf, st])
b0 = pf.a("fzossnn0", [pf.a("0nn0")], sub={"N": "B"})
ms = pf.a("mapss", [pf.a("nn0ex"), b0], sub={"C": "ZZ"})
y2 = pf.s("sseldd", [ms, pf.a("xp2nd", [yh])])
hd = pf.a("tmcmhdm", [pf.h(HCM), y2])
pf.s("jca", [rf, hd])
thm("tmcmhalt", CMT + "If ` D ` started at state 0 on a tape with "
    "symbols below ` B ` halts in ` Y ` , then ` F ` reaches the state "
    "` H ` with the same tape and halts there.",
    f"( {C} -> ( {REACH('F', X0, HY2)} /\\ -. {HY2} e. dom {TF} ) )", pf)

# tmcmhalt2
def YB(v, c):
    """` ( ( REACH(X0,v) /\\ -. v e. dom TD ) /\\ c = <. H , 2nd v >. ) ` ."""
    return (f"( ( {REACH('D', X0, v)} /\\ -. {v} e. dom {TD} ) /\\ "
            f"{c} = <. H , ( 2nd ` {v} ) >. )")


def PB(c):
    return f"( ( {c} e. {HBT} /\\ {REACH('D', X0, c)} ) \\/ E. y {YB('y', c)} )"


PS = "{ c | " + PB("c") + " }"


def psub(pf, v):
    """Closed ` ( c = v -> ( PB(c) <-> PB(v) ) ) ` ."""
    def body(pf, h):
        a = pf.s("eleq1d", h, sub={"C": HBT})
        b = pf.s("orbi12d", [pf.s("eqeq2d", h, sub={"C": X0}),
                             pf.s("breq2d", h, sub={"C": X0,
                                                    "R": RT(TD)})])
        c = pf.s("anbi12d", [a, b])
        d = pf.s("eqeq1d", h, sub={"C": "<. H , ( 2nd ` y ) >."})
        d = pf.s("anbi2d", d, sub={"th": f"( {REACH('D', X0, 'y')} /\\ "
                                         f"-. y e. dom {TD} )"})
        d = pf.s("exbidv", d, sub={"x": "y"})
        return pf.s("orbi12d", [c, d])
    sv = pf.ctx
    pf.ctx = None
    r = eqsub(pf, "c", v, body)
    pf.ctx = sv
    return r


def elP(pf, v, vex=None):
    """Closed ` ( v e. PS <-> PB(v) ) ` for a setvar, or under the context
    from ` ( ctx -> v e. _V ) ` ."""
    sv = pf.ctx
    pf.ctx = None
    if vex is None:
        r = pf.s("elab", [pf.s("vex", "", sub={"x": v}), psub(pf, v)])
        pf.ctx = sv
        return r
    r = pf.s("elabg", psub(pf, v), sub={"V": "_V"})
    pf.ctx = sv
    return pf.s("syl", [vex, r])


C0 = f"( {HCM} /\\ T e. {BT} )"
# Configurations with state H are halted, so nothing steps from them.
pf = Pf(C0)


def body(pf):
    tt, xc, xh = x0facts(pf)
    yc = pf.a("tmreachcl", [pf.h("D e. TM"), xc,
                            pf.h(REACH("D", X0, "y"))])
    hd = pf.a("tmcmhdm", [pf.h(HCM), pf.a("xp2nd", [yc])])
    e = pf.s("eleq1d", pf.h("a = <. H , ( 2nd ` y ) >."),
             sub={"C": f"dom {TF}"})
    na = pf.s("mtbird", [hd, e])
    sv = pf.ctx
    pf.ctx = f"( {sv} /\\ a {TF} b )"
    rl = pf.s("simprd", hrd(pf, "F"))
    dm = pf.a("releldm", [rl, pf.h(f"a {TF} b")])
    pf.ctx = sv
    return pf.s("mtod", [na, pf.s("ex", dm)])


g2 = exel(pf, "y", YB("y", "a"), body)
C1 = f"( {C0} /\\ a e. {PS} )"
C2 = f"( {C1} /\\ a {TF} b )"
pf.ctx = C2
pa = pf.s("sylib", [pf.h(f"a e. {PS}"), elP(pf, "a")])


def _l(pf):
    cs = pf.a("tmcmstep2", [pf.h(HCM), pf.s("jca", [pf.h(f"a e. {HBT}"),
                                                   pf.h(f"a {TF} b")])],
              sub={"X": "a", "W": "b"})

    def ll(pf):
        r = pf.a("tmreachstep", [pf.h(REACH("D", X0, "a")),
                                 pf.h(f"a {TD} b")])
        r = pf.s("jca", [pf.h(f"b e. {HBT}"), r])
        r = pf.s("orcd", r, sub={"ch": f"E. y {YB('y', 'b')}"})
        return pf.s("sylibr", [r, elP(pf, "b")])

    def lr(pf):
        j = pf.s("jca", [pf.s("jca", [pf.h(REACH("D", X0, "a")),
                                      pf.h(f"-. a e. dom {TD}")]),
                         pf.h("b = <. H , ( 2nd ` a ) >.")])

        def body(pf, h):
            a = pf.s("orbi12d", [pf.s("eqeq2d", h, sub={"C": X0}),
                                 pf.s("breq2d", h, sub={"C": X0,
                                                        "R": RT(TD)})])
            b = pf.s("notbid", pf.s("eleq1d", h, sub={"C": f"dom {TD}"}))
            c = pf.s("fveq2d", h, sub={"F": "2nd"})
            c = pf.s("eqeq2d", pf.s("opeq2d", c, sub={"C": "H"}),
                     sub={"C": "b"})
            return pf.s("anbi12d", [pf.s("anbi12d", [a, b]), c])
        sv = pf.ctx
        pf.ctx = None
        sp = pf.s("spcev", [pf.s("vex", "", sub={"x": "a"}),
                            eqsub(pf, "y", "a", body)])
        pf.ctx = sv
        e = pf.s("syl", [j, sp])
        e = pf.s("olcd", e, sub={"ch": f"( b e. {HBT} /\\ "
                                       f"{REACH('D', X0, 'b')} )"})
        return pf.s("sylibr", [e, elP(pf, "b")])
    return cases(pf, cs, ll, lr)


def _r(pf):
    n = pf.s("mpd", [pf.h(f"E. y {YB('y', 'a')}"), pf.lift(g2)])
    return pf.s("pm2.21dd", [pf.h(f"a {TF} b"), n], sub={"ch": f"b e. {PS}"})


inv = cases(pf, pa, _l, _r)
pf.ctx = C1
inv = pf.s("alrimiv", pf.s("ex", inv), sub={"x": "b"})
pf.ctx = C0
inv = pf.s("ralrimiva", inv)
C = (f"( {HCM} /\\ ( T e. {BT} /\\ {REACH('F', X0, 'Z')} /\\ "
     f"-. Z e. dom {TF} ) )")
GOAL = f"E. y {YB('y', 'Z')}"
pf.ctx = C
tt, xc, xh = x0facts(pf)
x0p = pf.s("jca", [xh, pf.a("tmreachrefl", sub={"D": "D", "X": X0})])
x0p = pf.s("orcd", x0p, sub={"ch": f"E. y {YB('y', X0)}"})
x0p = pf.s("mpbird", [x0p, elP(pf, X0, pf.a("opex", sub={"A": "0",
                                                         "B": "T"}))])
zp = pf.a("tmreachinv", [pf.lift(inv), x0p, pf.h(REACH("F", X0, "Z"))],
          sub={"x": "a", "y": "b"})
ft = pf.a("tmcm", [pf.h(HCM)])
zc = pf.a("tmreachcl", [ft, xc, pf.h(REACH("F", X0, "Z"))])
zb = pf.s("mpbid", [zp, elP(pf, "Z", pf.a("elex", [zc]))])


def _l(pf):
    d = pf.a("tmcmdmin", [pf.h(HCM), pf.h(f"Z e. {HBT}")], sub={"X": "Z"})
    return pf.s("pm2.21dd", [d, pf.h(f"-. Z e. dom {TF}")],
                sub={"ch": GOAL})


def _r(pf):
    return pf.h(GOAL)


cases(pf, zb, _l, _r)
thm("tmcmhalt2", CMT + "If ` F ` started at state 0 on a tape with "
    "symbols below ` B ` halts in ` Z ` , then ` Z ` has the state ` H ` "
    "and the tape of a configuration ` y ` where ` D ` halts.",
    f"( {C} -> {GOAL} )", pf)


def tokrep(s, m):
    return " ".join(m.get(t, t) for t in s.split())


# Sequential composition.

C = f"( D e. V /\\ X e. {CONF} )"
pf = Pf(C)
d1 = pf.a("tmstepdm", [pf.h("D e. V")], sub={"e": "e"})
d2 = pf.s("eleq2d", d1, sub={"C": "X"})
d3 = pf.s("elrab3", keysub(pf, "e", "X", "D"), sub={"B": CONF})
d3 = pf.s("syl", [pf.h(f"X e. {CONF}"), d3])
pf.s("bitrd", [d2, d3])
thm("tmstepdmv",
    "A configuration is in the domain of the step function of a machine "
    "if and only if its state and scanned symbol have a transition, see "
    "~ tmstepdmel .",
    f"( {C} -> ( X e. dom {TD} <-> {KEY('X')} e. dom D ) )", pf)

GH = {"D": "G", "K": "H"}
SHG = tokrep(SH, GH)
HSHG = tokrep(HSH, GH)
HSEQ = f"( {HCM} /\\ G e. TM /\\ E = {SHG} )"
SEQ = f"( F u. E )"
TQ = TS(SEQ)
TG = TS("G")
UH = "( ZZ>= ` H )"
SQT = (CMT + "Let ` E ` be the machine ` G ` with all states increased "
       f"by ` H ` , and let {m(SEQ)} be the sequential composition of "
       "` D ` and ` G ` .  ")


def hshg(pf):
    """Proves the shift hypothesis for ` G ` and ` H ` ."""
    hn = pf.a("nnnn0", [pf.h("H e. NN")])
    return pf.s("3jca", [pf.h("G e. TM"), hn, pf.h(f"E = {SHG}")])


pf = Pf(HSEQ)
ft = pf.a("tmcm", [pf.h(HCM)])
hs = hshg(pf)
et = pf.a("tmshtm", [hs])
a = pf.a("tmcmdmss", [pf.h(HCM)])
b = pf.a("tmshdmss", [hs])
c = pf.a("ss2in", [a, b])
sv = pf.ctx
pf.ctx = None
d = pf.s("xpdisj1", "", sub={"A": "( 0 ..^ H )", "B": UH, "C": "NN0",
                             "D": "NN0"})
d = pf.s("ax-mp", [pf.s("fzouzdisj", "", sub={"A": "0", "B": "H"}), d])
pf.ctx = sv
d = pf.s("a1i", d, f"( {sv} -> {pf.fm(d)} )")
dj = pf.a("sseq0", [c, d])
pf.a("tmun", [ft, et, dj])
thm("tmseq", SQT + f"Then {m(SEQ)} is a machine.",
    f"( {HSEQ} -> {SEQ} e. TM )", pf)

QHT = "<. ( Q + H ) , T >."
QHK = "<. ( Q + H ) , ( T ` 0 ) >."
C = f"( {HSEQ} /\\ {HQT} )"
pf = Pf(C)
hs = hshg(pf)
sq = pf.a("elex", [pf.a("tmseq", [pf.h(HSEQ)])])
hn = pf.a("nnnn0", [pf.h("H e. NN")])
qh = pf.s("nn0addcld", [pf.h("Q e. NN0"), hn])
tf = pf.a("elmapi", [pf.h(f"T e. {TAPES}")])
t0 = pf.s("ffvelcdmd", [tf, pf.a("0z")])
a = pf.a("tmstepdmel", [sq, qh, pf.h(f"T e. {TAPES}")])
sv = pf.ctx
pf.ctx = None
u = pf.s("bitri", [pf.s("eleq2i", pf.s("dmun", "", sub={"A": "F", "B": "E"}),
                        sub={"C": QHK}),
                   pf.s("elun", "", sub={"A": QHK, "B": "dom F",
                                         "C": "dom E"})])
dj = pf.s("eqtri", [pf.s("incom", "", sub={"A": UH, "B": "( 0 ..^ H )"}),
                    pf.s("fzouzdisj", "", sub={"A": "0", "B": "H"})])
ox = pf.s("opelxp", "", sub={"A": "( Q + H )", "B": "( T ` 0 )",
                             "C": "( 0 ..^ H )", "D": "NN0"})
pf.ctx = sv
quh = pf.a("nn0pzuz", [pf.h("Q e. NN0"), pf.s("nn0zd", hn)])
nq = pf.a("disjel", [pf.s("a1i", dj, f"( {C} -> {pf.fm(dj)} )"), quh])
nq = pf.s("intnanrd", nq, sub={"ch": "( T ` 0 ) e. NN0"})
nq = pf.s("mtbird", [nq, pf.s("a1i", ox, f"( {C} -> {pf.fm(ox)} )")])
nf = pf.s("mtod", [nq, pf.s("sseld", pf.a("tmcmdmss", [pf.h(HCM)]),
                            sub={"C": QHK})])
b = pf.a("biorf", [nf], sub={"ps": f"{QHK} e. dom E"})
c = pf.a("tmshdmel2", [hs, pf.s("jca", [pf.h("Q e. NN0"), t0])])
gv = pf.a("elex", [pf.h("G e. TM")])
d = pf.a("tmstepdmel", [gv, pf.h("Q e. NN0"), pf.h(f"T e. {TAPES}")])
e = pf.s("bitrdi", [a, u])
e = pf.s("bitr4d", [e, b])
e = pf.s("bitrd", [e, c])
pf.s("bitr4d", [e, d])
thm("tmseqhdm", SQT + f"A configuration of {m(SEQ)} with state at least "
    "` H ` is halted if and only if the corresponding configuration of "
    "` G ` is halted.",
    f"( {C} -> ( {QHT} e. dom {TQ} <-> <. Q , T >. e. dom {TG} ) )", pf)

# tmseqhalt
Y0 = "<. 0 , ( 2nd ` Y ) >."
FIN = "<. ( ( 1st ` Z ) + H ) , ( 2nd ` Z ) >."
ZP = "<. ( 1st ` Z ) , ( 2nd ` Z ) >."
HYD = f"( {REACH('D', X0, 'Y')} /\\ -. Y e. dom {TD} )"
HZG = f"( {REACH('G', Y0, 'Z')} /\\ -. Z e. dom {TG} )"
C = f"( {HSEQ} /\\ ( T e. {BT} /\\ {HYD} /\\ {HZG} ) )"
pf = Pf(C)
hs = hshg(pf)
hn = pf.a("nnnn0", [pf.h("H e. NN")])
tt, xc, xh = x0facts(pf)
hc = pf.a("tmcmhalt", [pf.h(HCM), pf.s("3jca", [
    pf.h(f"T e. {BT}"), pf.h(REACH("D", X0, "Y")),
    pf.h(f"-. Y e. dom {TD}")])])
r1 = pf.s("simpld", hc)
sq = pf.a("tmseq", [pf.h(HSEQ)])
fs = pf.a("ssun1", sub={"A": "F", "B": "E"})
es = pf.a("ssun2", sub={"A": "E", "B": "F"})
r1 = pf.a("tmreachss", [pf.s("jca", [sq, fs]), r1])
yc = pf.a("tmreachcl", [pf.h("D e. TM"), xc, pf.h(REACH("D", X0, "Y"))])
y2 = pf.a("xp2nd", [yc])
y0 = pf.a("opelxpi", [pf.a("0nn0"), y2])
zc = pf.a("tmreachcl", [pf.h("G e. TM"), y0, pf.h(REACH("G", Y0, "Z"))])
z1, z2 = pf.a("xp1st", [zc]), pf.a("xp2nd", [zc])
ez = pf.a("1st2nd2", [zc])
o = pf.s("orbi12d", [pf.s("eqeq2d", ez, sub={"C": Y0}),
                     pf.s("breq2d", ez, sub={"C": Y0, "R": RT(TG)})])
rz = pf.s("mpbid", [pf.h(REACH("G", Y0, "Z")), o])
sh = pf.a("tmshreach", [hs, pf.s("jca", [pf.a("0nn0"), y2]),
                        pf.s("jca", [z1, z2])])
re = pf.s("mpbid", [rz, sh])
ad = pf.s("opeq1d", pf.s("addlidd", pf.s("nn0cnd", hn)),
          sub={"C": "( 2nd ` Y )"})
o = pf.s("orbi12d", [pf.s("eqeq1d", ad, sub={"C": FIN}),
                     pf.s("breq1d", ad, sub={"C": FIN, "R": RT(TS("E"))})])
re = pf.s("mpbid", [re, o])
re = pf.a("tmreachss", [pf.s("jca", [sq, es]), re])
tr = pf.a("tmreachtr", [r1, re])
hd = pf.a("tmseqhdm", [pf.h(HSEQ), pf.s("jca", [z1, z2])])
nz = pf.s("mtbid", [pf.h(f"-. Z e. dom {TG}"),
                    pf.s("eleq1d", ez, sub={"C": f"dom {TG}"})])
nz = pf.s("mtbird", [nz, hd])
pf.s("jca", [tr, nz])
thm("tmseqhalt", SQT + "If ` D ` started at state 0 on a tape with "
    "symbols below ` B ` halts in ` Y ` , and ` G ` started at state 0 on "
    "the tape of ` Y ` halts in ` Z ` , then the composition reaches the "
    "configuration ` Z ` with the state increased by ` H ` and halts "
    "there.",
    f"( {C} -> ( {REACH(SEQ, X0, FIN)} /\\ -. {FIN} e. dom {TQ} ) )", pf)

# tmseqhalt2
TEE = TS("E")


def HV(v):
    return f"<. H , ( 2nd ` {v} ) >."


def YB2(v, c):
    return (f"( ( {REACH('D', X0, v)} /\\ -. {v} e. dom {TD} ) /\\ "
            f"{REACH('E', HV(v), c)} )")


def PB2(c):
    return f"( ( {c} e. {HBT} /\\ {REACH('D', X0, c)} ) \\/ E. y {YB2('y', c)} )"


P2 = "{ c | " + PB2("c") + " }"


def reach_c2(pf, h, d, a):
    """From ` ( ctx -> c = v ) ` proves the equivalence of the reachability
    from ` a ` to c and to v for machine d."""
    return pf.s("orbi12d", [pf.s("eqeq2d", h, sub={"C": a}),
                            pf.s("breq2d", h, sub={"C": a, "R": RT(TS(d))})])


def reach_c1(pf, h, d, b):
    """From ` ( ctx -> c = v ) ` proves the equivalence of reachability
    from c to b and from v to b."""
    return pf.s("orbi12d", [pf.s("eqeq1d", h, sub={"C": b}),
                            pf.s("breq1d", h, sub={"C": b, "R": RT(TS(d))})])


def psub2(pf, v):
    def body(pf, h):
        a = pf.s("anbi12d", [pf.s("eleq1d", h, sub={"C": HBT}),
                             reach_c2(pf, h, "D", X0)])
        d = reach_c2(pf, h, "E", HV("y"))
        d = pf.s("anbi2d", d, sub={"th": f"( {REACH('D', X0, 'y')} /\\ "
                                         f"-. y e. dom {TD} )"})
        d = pf.s("exbidv", d, sub={"x": "y"})
        return pf.s("orbi12d", [a, d])
    sv = pf.ctx
    pf.ctx = None
    r = eqsub(pf, "c", v, body)
    pf.ctx = sv
    return r


def elP2(pf, v, vex=None):
    sv = pf.ctx
    pf.ctx = None
    if vex is None:
        r = pf.s("elab", [pf.s("vex", "", sub={"x": v}), psub2(pf, v)])
        pf.ctx = sv
        return r
    r = pf.s("elabg", psub2(pf, v), sub={"V": "_V"})
    pf.ctx = sv
    return pf.s("syl", [vex, r])


def ysub2(pf, y, v, c):
    """Closed ` ( y = v -> ( YB2(y,c) <-> YB2(v,c) ) ) ` ."""
    def body(pf, h):
        a = reach_c2(pf, h, "D", X0)
        b = pf.s("notbid", pf.s("eleq1d", h, sub={"C": f"dom {TD}"}))
        e = pf.s("opeq2d", pf.s("fveq2d", h, sub={"F": "2nd"}),
                 sub={"C": "H"})
        e = reach_c1(pf, e, "E", c)
        return pf.s("anbi12d", [pf.s("anbi12d", [a, b]), e])
    sv = pf.ctx
    pf.ctx = None
    r = eqsub(pf, y, v, body)
    pf.ctx = sv
    return r


def notdomf(pf, xu, x1, s):
    sv = pf.ctx
    pf.ctx = None
    dj = pf.s("eqtri", [pf.s("incom", "", sub={"A": UH, "B": "( 0 ..^ H )"}),
                        pf.s("fzouzdisj", "", sub={"A": "0", "B": "H"})])
    ox = pf.s("opelxp", "", sub={"A": x1, "B": s, "C": "( 0 ..^ H )",
                                 "D": "NN0"})
    pf.ctx = sv
    nq = pf.a("disjel", [pf.s("a1i", dj, f"( {sv} -> {pf.fm(dj)} )"), xu])
    nq = pf.s("intnanrd", nq, sub={"ch": f"{s} e. NN0"})
    nq = pf.s("mtbird", [nq, pf.s("a1i", ox, f"( {sv} -> {pf.fm(ox)} )")])
    return pf.s("mtod", [nq, pf.s("sseld", pf.a("tmcmdmss", [pf.h(HCM)]),
                                  sub={"C": f"<. {x1} , {s} >."})])


def hvfacts(pf, v):
    """In a context with ` YB2(v,..) ` :  ` HV(v) ` is a configuration
    with state in UH."""
    tt, xc, xh = x0facts(pf)
    hn = pf.a("nnnn0", [pf.h("H e. NN")])
    vc = pf.a("tmreachcl", [pf.h("D e. TM"), xc, pf.h(REACH("D", X0, v))])
    v2 = pf.a("xp2nd", [vc])
    hc = pf.a("opelxpi", [hn, v2])
    o1 = pf.a("op1stg", [hn, v2])
    hu = pf.a("uzid", [pf.s("nn0zd", hn)])
    h1 = pf.s("eqeltrd", [o1, hu])
    return hc, h1, v2


C0 = f"( {HSEQ} /\\ T e. {BT} )"
C1 = f"( {C0} /\\ a e. {P2} )"
C2 = f"( {C1} /\\ a {TQ} b )"
pf = Pf(C2)
hs = hshg(pf)
sq = pf.a("tmseq", [pf.h(HSEQ)])
fs = pf.a("ssun1", sub={"A": "F", "B": "E"})
es = pf.a("ssun2", sub={"A": "E", "B": "F"})
pa = pf.s("sylib", [pf.h(f"a e. {P2}"), elP2(pf, "a")])


def _l(pf):
    ad = pf.a("tmcmdmin", [pf.h(HCM), pf.h(f"a e. {HBT}")], sub={"X": "a"})
    atf = pf.a("tmstepssbr", [pf.s("jca", [sq, fs]),
                              pf.s("jca", [ad, pf.h(f"a {TQ} b")])])
    cs = pf.a("tmcmstep2", [pf.h(HCM), pf.s("jca", [pf.h(f"a e. {HBT}"),
                                                   atf])])

    def ll(pf):
        r = pf.a("tmreachstep", [pf.h(REACH("D", X0, "a")),
                                 pf.h(f"a {TD} b")])
        r = pf.s("jca", [pf.h(f"b e. {HBT}"), r])
        r = pf.s("orcd", r, sub={"ch": f"E. y {YB2('y', 'b')}"})
        return pf.s("sylibr", [r, elP2(pf, "b")])

    def lr(pf):
        e = pf.s("eqcomd", pf.h(f"b = {HV('a')}"))
        e = pf.s("orcd", e, sub={"ch": f"{HV('a')} {RT(TEE)} b"})
        j = pf.s("jca", [pf.s("jca", [pf.h(REACH("D", X0, "a")),
                                      pf.h(f"-. a e. dom {TD}")]), e])
        sv = pf.ctx
        pf.ctx = None
        sp = pf.s("spcev", [pf.s("vex", "", sub={"x": "a"}),
                            ysub2(pf, "y", "a", "b")])
        pf.ctx = sv
        e = pf.s("syl", [j, sp])
        e = pf.s("olcd", e, sub={"ch": f"( b e. {HBT} /\\ "
                                       f"{REACH('D', X0, 'b')} )"})
        return pf.s("sylibr", [e, elP2(pf, "b")])
    return cases(pf, cs, ll, lr)


def _r(pf):
    sv = pf.ctx
    pf.ctx = None
    cb = pf.s("cbvexvw", ysub2(pf, "y", "v", "a"))
    pf.ctx = sv
    ev = pf.s("sylib", [pf.h(f"E. y {YB2('y', 'a')}"), cb])

    def body(pf):
        hc, h1, v2 = hvfacts(pf, "v")
        et = pf.a("tmshtm", [hs])
        ra = pf.a("tmreachst", [pf.s("jca", [et, pf.a("tmshrnss", [hs])]),
                                pf.s("jca", [h1, pf.h(REACH("E", HV("v"),
                                                            "a"))])])
        ac = pf.a("tmreachcl", [et, hc, pf.h(REACH("E", HV("v"), "a"))])
        kb = pf.a("tmstepbrv", [pf.a("elex", [sq]), ac], sub={"Y": "b"})
        kd = pf.s("simpld", pf.s("mpbid", [pf.h(f"a {TQ} b"), kb]))
        sv2 = pf.ctx
        pf.ctx = None
        u = pf.s("bitri", [pf.s("eleq2i", pf.s("dmun", "", sub={
            "A": "F", "B": "E"}), sub={"C": KEY("a")}),
            pf.s("elun", "", sub={"A": KEY("a"), "B": "dom F",
                                  "C": "dom E"})])
        pf.ctx = sv2
        kd = pf.s("sylib", [kd, u])
        nf = notdomf(pf, ra, "( 1st ` a )", "( ( 2nd ` a ) ` 0 )")
        ke = pf.s("mpd", [kd, pf.a("orel1", [nf],
                                    sub={"ps": f"{KEY('a')} e. dom E"})])
        ade = pf.s("mpbird", [ke, pf.a("tmstepdmv", [pf.a("elex", [et]),
                                                     ac])])
        ate = pf.a("tmstepssbr", [pf.s("jca", [sq, es]),
                                  pf.s("jca", [ade, pf.h(f"a {TQ} b")])])
        rb = pf.a("tmreachstep", [pf.h(REACH("E", HV("v"), "a")), ate])
        j = pf.s("jca", [pf.h(f"( {REACH('D', X0, 'v')} /\\ -. v e. dom "
                              f"{TD} )"), rb])
        sv2 = pf.ctx
        pf.ctx = None
        sp = pf.s("spcev", [pf.s("vex", "", sub={"x": "v"}),
                            ysub2(pf, "y", "v", "b")])
        pf.ctx = sv2
        e = pf.s("syl", [j, sp])
        e = pf.s("olcd", e, sub={"ch": f"( b e. {HBT} /\\ "
                                       f"{REACH('D', X0, 'b')} )"})
        return pf.s("sylibr", [e, elP2(pf, "b")])
    w = exel(pf, "v", YB2("v", "a"), body)
    return pf.s("mpd", [ev, w])


inv = cases(pf, pa, _l, _r)
pf.ctx = C1
inv = pf.s("alrimiv", pf.s("ex", inv), sub={"x": "b"})
pf.ctx = C0
inv = pf.s("ralrimiva", inv)
INV2 = inv


def W0(z):
    return f"<. ( ( 1st ` {z} ) - H ) , ( 2nd ` {z} ) >."


def INNER(v, w):
    return (f"( ( ( {REACH('D', X0, v)} /\\ -. {v} e. dom {TD} ) /\\ "
            f"( {REACH('G', '<. 0 , ( 2nd ` ' + v + ' ) >.', w)} /\\ "
            f"-. {w} e. dom {TG} ) ) /\\ Z = <. ( ( 1st ` {w} ) + H ) , "
            f"( 2nd ` {w} ) >. )")


C = (f"( {HSEQ} /\\ ( T e. {BT} /\\ {REACH(SEQ, X0, 'Z')} /\\ "
     f"-. Z e. dom {TQ} ) )")
GOAL = f"E. y E. w {INNER('y', 'w')}"
pf.ctx = C
hs = hshg(pf)
sq = pf.a("tmseq", [pf.h(HSEQ)])
fs = pf.a("ssun1", sub={"A": "F", "B": "E"})
tt, xc, xh = x0facts(pf)
x0p = pf.s("jca", [xh, pf.a("tmreachrefl", sub={"D": "D", "X": X0})])
x0p = pf.s("orcd", x0p, sub={"ch": f"E. y {YB2('y', X0)}"})
x0p = pf.s("mpbird", [x0p, elP2(pf, X0, pf.a("opex", sub={"A": "0",
                                                          "B": "T"}))])
zp = pf.a("tmreachinv", [INV2, x0p, pf.h(REACH(SEQ, X0, "Z"))],
          sub={"x": "a", "y": "b"})
zc = pf.a("tmreachcl", [sq, xc, pf.h(REACH(SEQ, X0, "Z"))])
zb = pf.s("mpbid", [zp, elP2(pf, "Z", pf.a("elex", [zc]))])


def _l(pf):
    d = pf.a("tmcmdmin", [pf.h(HCM), pf.h(f"Z e. {HBT}")], sub={"X": "Z"})
    ds = pf.a("dmss", [pf.a("tmstepss", [sq, fs])])
    d = pf.s("sseldd", [ds, d])
    return pf.s("pm2.21dd", [d, pf.h(f"-. Z e. dom {TQ}")],
                sub={"ch": GOAL})


def _r(pf):
    sv = pf.ctx
    pf.ctx = None
    cb = pf.s("cbvexvw", ysub2(pf, "y", "v", "Z"))
    pf.ctx = sv
    ev = pf.s("sylib", [pf.h(f"E. y {YB2('y', 'Z')}"), cb])

    def body(pf):
        hc, h1, v2 = hvfacts(pf, "v")
        hn = pf.a("nnnn0", [pf.h("H e. NN")])
        et = pf.a("tmshtm", [hs])
        rz = pf.a("tmreachst", [pf.s("jca", [et, pf.a("tmshrnss", [hs])]),
                                pf.s("jca", [h1, pf.h(REACH("E", HV("v"),
                                                            "Z"))])])
        q0 = pf.a("uznn0sub", [rz])
        z1, z2 = pf.a("xp1st", [zc]), pf.a("xp2nd", [zc])
        hcn = pf.s("nn0cnd", hn)
        nc = pf.a("npcan", [pf.s("nn0cnd", z1), hcn])
        nc = pf.s("opeq1d", nc, sub={"C": "( 2nd ` Z )"})
        zq = pf.s("eqtr4d", [nc, pf.a("1st2nd2", [zc])])
        h0 = pf.s("opeq1d", pf.s("addlidd", hcn), sub={"C": "( 2nd ` v )"})
        o = pf.s("orbi12d", [pf.s("eqeq12d", [h0, zq]),
                             pf.s("breq12d", [h0, zq], sub={"R": RT(TEE)})])
        re = pf.s("mpbird", [pf.h(REACH("E", HV("v"), "Z")), o])
        sh = pf.a("tmshreach", [hs, pf.s("jca", [pf.a("0nn0"), v2]),
                                pf.s("jca", [q0, z2])])
        rg = pf.s("mpbird", [re, sh])
        hd = pf.a("tmseqhdm", [pf.h(HSEQ), pf.s("jca", [q0, z2])])
        nz = pf.s("mtbird", [pf.h(f"-. Z e. dom {TQ}"),
                             pf.s("eleq1d", zq, sub={"C": f"dom {TQ}"})])
        nz = pf.s("mtbid", [nz, hd])
        w1 = pf.a("op1stg", [q0, z2])
        w1 = pf.s("oveq1d", w1, sub={"C": "H", "F": "+"})
        w1 = pf.s("eqtrd", [w1, pf.a("npcan", [pf.s("nn0cnd", z1), hcn])])
        w2 = pf.a("op2ndg", [q0, z2])
        ze = pf.s("opeq12d", [w1, w2])
        ze = pf.s("eqtr4d", [pf.a("1st2nd2", [zc]), ze])
        inner = pf.s("jca", [pf.s("jca", [
            pf.h(f"( {REACH('D', X0, 'v')} /\\ -. v e. dom {TD} )"),
            pf.s("jca", [rg, nz])]), ze])

        def wb(pf, h):
            a = reach_c2(pf, h, "G", "<. 0 , ( 2nd ` v ) >.")
            b = pf.s("notbid", pf.s("eleq1d", h, sub={"C": f"dom {TG}"}))
            c = pf.s("anbi12d", [a, b])
            c = pf.s("anbi2d", c, sub={"th": f"( {REACH('D', X0, 'v')} /\\ "
                                             f"-. v e. dom {TD} )"})
            d = pf.s("fveq2d", h, sub={"F": "1st"})
            d = pf.s("oveq1d", d, sub={"C": "H", "F": "+"})
            e = pf.s("fveq2d", h, sub={"F": "2nd"})
            f = pf.s("eqeq2d", pf.s("opeq12d", [d, e]), sub={"C": "Z"})
            return pf.s("anbi12d", [c, f])

        def yb(pf, h):
            a = reach_c2(pf, h, "D", X0)
            b = pf.s("notbid", pf.s("eleq1d", h, sub={"C": f"dom {TD}"}))
            c = pf.s("opeq2d", pf.s("fveq2d", h, sub={"F": "2nd"}),
                     sub={"C": "0"})
            c = reach_c1(pf, c, "G", "w")
            c = pf.s("anbi1d", c, sub={"th": f"-. w e. dom {TG}"})
            d = pf.s("anbi12d", [pf.s("anbi12d", [a, b]), c])
            d = pf.s("anbi1d", d, sub={
                "th": "Z = <. ( ( 1st ` w ) + H ) , ( 2nd ` w ) >."})
            return pf.s("exbidv", d, sub={"x": "w"})
        sv2 = pf.ctx
        pf.ctx = None
        s1 = pf.s("spcev", [pf.s("opex", "", sub={"A": "( ( 1st ` Z ) - H )",
                                                  "B": "( 2nd ` Z )"}),
                            eqsub(pf, "w", W0("Z"), wb)])
        s2 = pf.s("spcev", [pf.s("vex", "", sub={"x": "v"}),
                            eqsub(pf, "y", "v", yb)])
        pf.ctx = sv2
        return pf.s("syl", [pf.s("syl", [inner, s1]), s2])
    w = exel(pf, "v", YB2("v", "Z"), body)
    return pf.s("mpd", [ev, w])


cases(pf, zb, _l, _r)
thm("tmseqhalt2", SQT + "If the composition started at state 0 on a tape "
    "with symbols below ` B ` halts in ` Z ` , then ` D ` started there "
    "halts in some ` y ` , ` G ` started at state 0 on the tape of ` y ` "
    "halts in some ` w ` , and ` Z ` is ` w ` with the state increased by "
    "` H ` .",
    f"( {C} -> {GOAL} )", pf)


# Bounds of a machine and the existence of the composition.

def SUMP(p):
    return (f"( ( ( 1st ` ( 1st ` {p} ) ) + ( 2nd ` ( 1st ` {p} ) ) ) + "
            f"( ( 1st ` ( 1st ` ( 2nd ` {p} ) ) ) + ( 2nd ` ( 1st ` "
            f"( 2nd ` {p} ) ) ) ) )")


def compsP(P):
    return [f"( 1st ` ( 1st ` {P} ) )", f"( 2nd ` ( 1st ` {P} ) )",
            f"( 1st ` ( 1st ` ( 2nd ` {P} ) ) )",
            f"( 2nd ` ( 1st ` ( 2nd ` {P} ) ) )"]


def dsubxp(pf):
    """Proves ` ( ctx -> D C_ ( ( NN0 X. NN0 ) X. OUT ) ) ` ."""
    f = pf.a("fssxp", [pf.a("tmf", [pf.h("D e. TM")])])
    x = pf.a("xpss1", [pf.a("tmdmss", [pf.h("D e. TM")])], sub={"C": OUT})
    return pf.s("sstrd", [f, x])


def pcomps(pf, pd):
    """From ` ( ctx -> P e. D ) ` proves the four components are in NN0."""
    pe = pf.s("sseldd", [dsubxp(pf), pd])
    p1 = pf.a("xp1st", [pe])
    p2 = pf.a("xp2nd", [pe])
    p21 = pf.a("xp1st", [p2])
    return [pf.a("xp1st", [p1]), pf.a("xp2nd", [p1]),
            pf.a("xp1st", [p21]), pf.a("xp2nd", [p21]), p2]


ALN = f"A. p e. D {SUMP('p')} < N"
C = f"( ( D e. TM /\\ N e. NN /\\ {ALN} ) /\\ P e. D )"
pf = Pf(C)


def body(pf, h):
    a = pf.s("fveq2d", h, sub={"F": "1st"})
    b = pf.s("fveq2d", h, sub={"F": "2nd"})
    c = pf.s("fveq2d", b, sub={"F": "1st"})
    x1 = pf.s("fveq2d", a, sub={"F": "1st"})
    x2 = pf.s("fveq2d", a, sub={"F": "2nd"})
    x3 = pf.s("fveq2d", c, sub={"F": "1st"})
    x4 = pf.s("fveq2d", c, sub={"F": "2nd"})
    s1 = pf.s("oveq12d", [x1, x2], sub={"F": "+"})
    s2 = pf.s("oveq12d", [x3, x4], sub={"F": "+"})
    s = pf.s("oveq12d", [s1, s2], sub={"F": "+"})
    return pf.s("breq1d", s, sub={"C": "N", "R": "<"})


sv = pf.ctx
pf.ctx = None
rs = pf.s("rspcv", eqsub(pf, "p", "P", body), sub={"B": "D"})
pf.ctx = sv
sl = pf.s("mpd", [pf.h(ALN), pf.s("syl", [pf.h("P e. D"), rs])])
cs = pcomps(pf, pf.h("P e. D"))
r = [pf.s("nn0red", c) for c in cs[:4]]
s1 = pf.s("nn0addcld", [cs[0], cs[1]])
s2 = pf.s("nn0addcld", [cs[2], cs[3]])
sm = pf.s("nn0addcld", [s1, s2])
s1r, s2r, smr = pf.s("nn0red", s1), pf.s("nn0red", s2), pf.s("nn0red", sm)
nr = pf.a("nnre", [pf.h("N e. NN")])
le1 = pf.a("nn0addge1", [s1r, s2])
le2 = pf.a("nn0addge2", [s2r, s1])
bounds = [
    pf.s("letrd", [r[0], s1r, smr, pf.a("nn0addge1", [r[0], cs[1]]), le1]),
    pf.s("letrd", [r[1], s1r, smr, pf.a("nn0addge2", [r[1], cs[0]]), le1]),
    pf.s("letrd", [r[2], s2r, smr, pf.a("nn0addge1", [r[2], cs[3]]), le2]),
    pf.s("letrd", [r[3], s2r, smr, pf.a("nn0addge2", [r[3], cs[2]]), le2]),
]
els = []
for c, rr, b, e in zip(cs, r, bounds, compsP("P")):
    lt = pf.s("lelttrd", [rr, smr, nr, b, sl])
    j = pf.s("3jca", [c, pf.h("N e. NN"), lt])
    els.append(pf.s("sylibr", [j, pf.s("elfzo0", "", sub={"A": e,
                                                          "B": "N"})]))
pf.s("jca", [pf.s("jca", [els[0], els[1]]), pf.s("jca", [els[2], els[3]])])
FZN = "( 0 ..^ N )"
cp = compsP("P")
thm("tmbndel",
    "If the sum of the states and symbols of every transition of a machine "
    "is below ` N ` , the states and symbols of a transition ` P ` are "
    "below ` N ` .",
    f"( {C} -> ( ( {cp[0]} e. {FZN} /\\ {cp[1]} e. {FZN} ) /\\ "
    f"( {cp[2]} e. {FZN} /\\ {cp[3]} e. {FZN} ) ) )", pf)

ALx = f"A. p e. D {SUMP('p')} <_ x"
ALn = f"A. p e. D {SUMP('p')} < n"
CA = "( D e. TM /\\ x e. RR )"
pf = Pf(f"( ( ( {CA} /\\ n e. NN ) /\\ x < n ) /\\ p e. D )")
cs = pcomps(pf, pf.h("p e. D"))
sm = pf.s("nn0red", pf.s("nn0addcld", [pf.s("nn0addcld", [cs[0], cs[1]]),
                                       pf.s("nn0addcld", [cs[2], cs[3]])]))
sv = pf.ctx
pf.ctx = f"( {sv} /\\ {SUMP('p')} <_ x )"
lt = pf.s("lelttrd", [pf.lift(sm), pf.h("x e. RR"),
                      pf.a("nnre", [pf.h("n e. NN")]),
                      pf.h(f"{SUMP('p')} <_ x"), pf.h("x < n")])
pf.ctx = sv
lt = pf.s("ex", lt)
pf.ctx = f"( ( {CA} /\\ n e. NN ) /\\ x < n )"
l1 = pf.s("ralimdva", lt)
pf.ctx = f"( {CA} /\\ n e. NN )"
l1 = pf.s("ex", l1)
CB = f"( {CA} /\\ {ALx} )"
pf.ctx = f"( {CB} /\\ n e. NN )"
l2 = pf.s("mpid", [pf.h(ALx), pf.lift(l1)])
pf.ctx = CB
l3 = pf.s("reximdva", l2)
ar = pf.a("arch", [pf.h("x e. RR")], sub={"n": "n"})
l4 = pf.s("mpd", [ar, l3])
pf.ctx = CA
l5 = pf.s("ex", l4)
pf.ctx = "D e. TM"
l6 = pf.s("rexlimdva", l5)
pf.ctx = "( D e. TM /\\ p e. D )"
cs = pcomps(pf, pf.h("p e. D"))
sm = pf.s("nn0red", pf.s("nn0addcld", [pf.s("nn0addcld", [cs[0], cs[1]]),
                                       pf.s("nn0addcld", [cs[2], cs[3]])]))
pf.ctx = "D e. TM"
ra = pf.s("ralrimiva", sm)
fm = pf.a("fimaxre3", [tmfin(pf, "D"), ra], sub={"x": "x"})
pf.s("mpd", [fm, l6])
thm("tmbnd1",
    "The states and symbols of the transitions of a machine are bounded:  "
    "there is a positive integer above the sum of the states and symbols "
    "of every transition.",
    f"( D e. TM -> E. n e. NN {ALn} )", pf)

FZn = "( 0 ..^ n )"
BNDn = (f"( dom D C_ ( {FZn} X. NN0 ) /\\ ran D C_ ( ( {FZn} X. {FZn} ) X. "
        f"{TP} ) )")
C1 = f"( ( D e. TM /\\ n e. NN ) /\\ {ALn} )"
pf = Pf(f"( {C1} /\\ k e. dom D )")
P0 = "<. k , ( D ` k ) >."
p0 = pf.a("funfvop", [pf.a("tmfun", [pf.h("D e. TM")]),
                      pf.h("k e. dom D")])
be = pf.a("tmbndel", [pf.s("3jca", [pf.h("D e. TM"), pf.h("n e. NN"),
                                    pf.h(ALn)]), p0])
sv = pf.ctx
pf.ctx = None
o1 = pf.s("op1st", [pf.s("vex", "", sub={"x": "k"}),
                    pf.s("fvex", "", sub={"F": "D", "A": "k"})])
o1 = pf.s("fveq2i", o1, sub={"F": "1st"})
pf.ctx = sv
k1 = pf.s("eqeltrrd", [pf.s("a1i", o1, f"( {pf.ctx} -> {pf.fm(o1)} )"),
                       pf.s("simpld", pf.s("simpld", be))])
kn = pf.s("sseldd", [pf.a("tmdmss", [pf.h("D e. TM")]), pf.h("k e. dom D")])
kk = pf.a("opelxpi", [k1, pf.a("xp2nd", [kn])])
kk = pf.s("eqeltrd", [pf.a("1st2nd2", [kn]), kk])
pf.ctx = C1
dms = pf.s("ssrdv", pf.s("ex", kk))
pf.ctx = f"( {C1} /\\ v e. ran D )"
sv = pf.ctx
pf.ctx = None
er = pf.s("elrn2", pf.s("vex", "", sub={"x": "v"}), sub={"B": "D", "x": "k"})
pf.ctx = sv
er = pf.s("sylib", [pf.h("v e. ran D"), er])
KV = "<. k , v >."


def body(pf):
    be = pf.a("tmbndel", [pf.s("3jca", [pf.h("D e. TM"), pf.h("n e. NN"),
                                        pf.h(ALn)]), pf.h(f"{KV} e. D")])
    sv = pf.ctx
    pf.ctx = None
    o2 = pf.s("op2nd", [pf.s("vex", "", sub={"x": "k"}),
                        pf.s("vex", "", sub={"x": "v"})])
    f1 = pf.s("fveq2i", o2, sub={"F": "1st"})
    g1 = pf.s("fveq2i", f1, sub={"F": "1st"})
    g2 = pf.s("fveq2i", f1, sub={"F": "2nd"})
    pf.ctx = sv

    def ai(st):
        return pf.s("a1i", st, f"( {pf.ctx} -> {pf.fm(st)} )")
    a1 = pf.s("eqeltrrd", [ai(g1), pf.s("simpld", pf.s("simprd", be))])
    a2 = pf.s("eqeltrrd", [ai(g2), pf.s("simprd", pf.s("simprd", be))])
    cs = pcomps(pf, pf.h(f"{KV} e. D"))
    vo = pf.s("eqeltrrd", [ai(o2), cs[4]])
    v1 = pf.a("xp1st", [vo])
    w1 = pf.s("eqeltrd", [pf.a("1st2nd2", [v1]), pf.a("opelxpi", [a1, a2])])
    w = pf.a("opelxpi", [w1, pf.a("xp2nd", [vo])])
    return pf.s("eqeltrd", [pf.a("1st2nd2", [vo]), w])


w = exel(pf, "k", f"{KV} e. D", body)
w = pf.s("mpd", [er, w])
pf.ctx = C1
rns = pf.s("ssrdv", pf.s("ex", w))
r = pf.s("jca", [dms, rns])
pf.ctx = "( D e. TM /\\ n e. NN )"
r = pf.s("ex", r)
pf.ctx = "D e. TM"
r = pf.s("reximdva", r)
pf.s("mpd", [pf.a("tmbnd1", [pf.h("D e. TM")]), r])
thm("tmbnd",
    "The states and symbols of a machine are bounded:  there is a positive "
    "integer ` n ` such that all states and symbols of the transitions are "
    "below ` n ` .",
    f"( D e. TM -> E. n e. NN {BNDn} )", pf)

# tmseqex
NK = {"H": "n", "B": "k"}
CMk = tokrep(CM, NK)
SHn = tokrep(SHG, {"H": "n"})
SEQk = f"( {CMk} u. {SHn} )"
X0t = "<. 0 , t >."
Tk = "( ( 0 ..^ k ) ^m ZZ )"
HYr = f"( {REACH('D', X0t, 'r')} /\\ -. r e. dom {TD} )"
HZrs = (f"( {REACH('G', '<. 0 , ( 2nd ` r ) >.', 's')} /\\ "
        f"-. s e. dom {TG} )")
FINs = "<. ( ( 1st ` s ) + n ) , ( 2nd ` s ) >."


def FWD(mm):
    return (f"A. r A. s ( ( {HYr} /\\ {HZrs} ) -> ( {REACH(mm, X0t, FINs)} "
            f"/\\ -. {FINs} e. dom {TS(mm)} ) )")


INNERu = tokrep(INNER("y", "w"), {"Z": "u", "H": "n", "T": "t"})


def BWD(mm):
    return (f"A. u ( ( {REACH(mm, X0t, 'u')} /\\ -. u e. dom {TS(mm)} ) -> "
            f"E. y E. w {INNERu} )")


def PROPT(mm):
    return f"A. t e. {Tk} ( {FWD(mm)} /\\ {BWD(mm)} )"


PROP = f"A. k e. ( ZZ>= ` n ) E. m e. TM {PROPT('m')}"
C0 = "( D e. TM /\\ G e. TM )"
C1 = f"( ( {C0} /\\ n e. NN ) /\\ {BNDn} )"
C2 = f"( {C1} /\\ k e. ( ZZ>= ` n ) )"
pf = Pf(C2)
fz = pf.a("fzoss2", [pf.h("k e. ( ZZ>= ` n )")], sub={"M": "0"})
rk = pf.a("xpss1", [pf.a("xpss2", [fz], sub={"C": FZn})], sub={"C": TP})
rk = pf.s("sstrd", [pf.h(f"ran D C_ ( ( {FZn} X. {FZn} ) X. {TP} )"), rk])
hcm = pf.s("3jca", [pf.s("jca", [pf.h("D e. TM"), pf.h("n e. NN")]),
                    pf.s("jca", [pf.h(f"dom D C_ ( {FZn} X. NN0 )"), rk]),
                    pf.a("eqid", sub={"A": CMk})])
hseq = pf.s("3jca", [hcm, pf.h("G e. TM"), pf.a("eqid", sub={"A": SHn})])
sq = pf.a("tmseq", [hseq])
C3 = f"( {C2} /\\ t e. {Tk} )"
pf.ctx = f"( {C3} /\\ ( {HYr} /\\ {HZrs} ) )"
fh = pf.a("tmseqhalt", [hseq, pf.s("3jca", [pf.h(f"t e. {Tk}"), pf.h(HYr),
                                           pf.h(HZrs)])],
          sub={"Y": "r", "Z": "s"})
pf.ctx = C3
fw = pf.s("alrimiv", pf.s("alrimiv", pf.s("ex", fh), sub={"x": "s"}),
          sub={"x": "r"})
HU = f"( {REACH(SEQk, X0t, 'u')} /\\ -. u e. dom {TS(SEQk)} )"
pf.ctx = f"( {C3} /\\ {HU} )"
bh = pf.a("tmseqhalt2", [hseq, pf.s("3jca", [
    pf.h(f"t e. {Tk}"), pf.h(REACH(SEQk, X0t, "u")),
    pf.h(f"-. u e. dom {TS(SEQk)}")])], sub={"Z": "u"})
pf.ctx = C3
bw = pf.s("alrimiv", pf.s("ex", bh), sub={"x": "u"})
pf.ctx = C2
pt = pf.s("ralrimiva", pf.s("jca", [fw, bw]))


def body(pf, h):
    ts = pf.s("fveq2d", h, sub={"F": "TMStep"})
    rt = pf.s("fveq2d", ts, sub={"F": "t*"})
    dm = pf.s("dmeqd", ts)
    a = pf.s("orbi2d", pf.s("breqd", rt, sub={"C": X0t, "D": FINs}),
             sub={"th": f"{X0t} = {FINs}"})
    b = pf.s("notbid", pf.s("eleq2d", dm, sub={"C": FINs}))
    f = pf.s("imbi2d", pf.s("anbi12d", [a, b]),
             sub={"th": f"( {HYr} /\\ {HZrs} )"})
    f = pf.s("albidv", pf.s("albidv", f, sub={"x": "s"}), sub={"x": "r"})
    a = pf.s("orbi2d", pf.s("breqd", rt, sub={"C": X0t, "D": "u"}),
             sub={"th": f"{X0t} = u"})
    b = pf.s("notbid", pf.s("eleq2d", dm, sub={"C": "u"}))
    g = pf.s("imbi1d", pf.s("anbi12d", [a, b]),
             sub={"th": f"E. y E. w {INNERu}"})
    g = pf.s("albidv", g, sub={"x": "u"})
    return pf.s("ralbidv", pf.s("anbi12d", [f, g]), sub={"x": "t", "A": Tk})


sv = pf.ctx
pf.ctx = None
cs = eqsub(pf, "m", SEQk, body)
pf.ctx = sv
ex = pf.s("rspcev", cs, sub={"B": "TM"})
ex = pf.s("syl2anc", [sq, pt, ex])
pf.ctx = C1
pr = pf.s("ralrimiva", ex)
pf.ctx = f"( {C0} /\\ n e. NN )"
pr = pf.s("ex", pr)
pf.ctx = C0
pr = pf.s("reximdva", pr)
pf.s("mpd", [pf.a("tmbnd", [pf.h("D e. TM")]), pr])
thm("tmseqex",
    "Sequential composition of machines:  for machines ` D ` and ` G ` "
    "there is an ` n ` such that for every ` k >_ n ` some machine ` m ` "
    "does the following on every tape ` t ` with symbols below ` k ` :  "
    "if ` D ` started at state 0 halts in ` r ` and ` G ` started at state "
    "0 on the tape of ` r ` halts in ` s ` , then ` m ` reaches ` s ` with "
    "the state increased by ` n ` and halts there, and every halting "
    "configuration ` u ` reached by ` m ` arises this way.  See "
    "~ tmseqhalt and ~ tmseqhalt2 .",
    f"( {C0} -> E. n e. NN {PROP} )", pf)
