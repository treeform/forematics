"""Turing machines carrying out functions on stacks:  the relation
` TMReal ` of ~ df-tmreal , closure under composition and under the loop
` stkWhile ` , and the functions of stack programs."""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from port import Db, anchorEnd  # noqa: E402

AUTHOR = "opus"
ANCHOR = "df-tmreal"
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



# The relation TMReal written out.

TD, TE = TS("D"), TS("E")


def ZER(c, m):
    return f"A. i e. ( ZZ>= ` {m} ) ( {c} NCNth i ) = 0"


def STK(c, m):
    return f"( {c} TMStk {m} )"


def X0(c, m):
    return f"<. 0 , {STK(c, m)} >."


def FINq(q, g, c, k):
    return f"<. {q} , {STK(f'( {g} ` {c} )', k)} >."


def DEFB(d, g, c, m):
    fin = FINq("q", g, c, "k")
    return (f"E. q e. NN0 E. k e. NN0 ( {ZER(f'( {g} ` {c} )', 'k')} /\\ "
            f"{REACH(d, X0(c, m), fin)} /\\ -. {fin} e. dom {TS(d)} )")


def UNDB(d, c, m, y="y"):
    return f"A. {y} ( {REACH(d, X0(c, m), y)} -> {y} e. dom {TS(d)} )"


def BODYCM(d, g, c, m):
    return (f"( {ZER(c, m)} -> ( ( {c} e. dom {g} -> {DEFB(d, g, c, m)} ) "
            f"/\\ ( -. {c} e. dom {g} -> {UNDB(d, c, m)} ) ) )")


def BODY(d, g):
    return (f"( {d} e. TM /\\ A. c e. NN0 A. m e. NN0 "
            f"{BODYCM(d, g, 'c', 'm')} )")


RTXT = ("See ~ df-tmreal :  ` D TMReal G ` means that the machine ` D ` "
        "carries out the function ` G ` on stacks.  ")

pf = Pf()
pf.s("relopabiv", [pf.s("df-tmreal", "")])
thm("tmrealrel", "The relation ` TMReal ` of ~ df-tmreal is a relation.",
    "Rel TMReal", pf)

pf = Pf()
h1 = sub2(pf, "d", "D", "g", "G", BODY("d", "g"))
pf.s("brabga", [h1, pf.s("df-tmreal", "")],
     f"( ( D e. V /\\ G e. W ) -> ( D TMReal G <-> {BODY('D', 'G')} ) )")
thm("tmrealbr", RTXT + "The relation written out.",
    f"( ( D e. V /\\ G e. W ) -> ( D TMReal G <-> {BODY('D', 'G')} ) )", pf)

pf = Pf("D TMReal G")
pf.a("brrelex12", [pf.a("tmrealrel"), pf.h("D TMReal G")])
thm("tmrealv", RTXT + "Both sides are sets.",
    "( D TMReal G -> ( D e. _V /\\ G e. _V ) )", pf)


def body_of(pf, rel):
    """From ` ( ctx -> D TMReal G ) ` proves ` ( ctx -> BODY(D,G) ) ` ."""
    t = pf.done[rel][1]["ps"]
    d = " ".join(pf.db.render(t[1]["A"]))
    g = " ".join(pf.db.render(t[1]["B"]))
    v = pf.a("tmrealv", [rel], sub={"D": d, "G": g})
    b = pf.a("tmrealbr", [v], sub={"D": d, "G": g, "V": "_V", "W": "_V"})
    return pf.s("mpbid", [rel, b])


pf = Pf("D TMReal G")
pf.s("simpld", body_of(pf, pf.h("D TMReal G")))
thm("tmrealtm", RTXT + "Then ` D ` is a machine.",
    "( D TMReal G -> D e. TM )", pf)

HCM_ = f"( C e. NN0 /\\ M e. NN0 /\\ {ZER('C', 'M')} )"


def body_at(pf, rel, c, m):
    """From ` ( ctx -> D TMReal G ) ` and steps for ` c e. NN0 ` ,
    ` m e. NN0 ` proves ` ( ctx -> BODYCM(D,G,c,m) ) ` ."""
    t = pf.done[rel][1]["ps"]
    d = " ".join(pf.db.render(t[1]["A"]))
    g = " ".join(pf.db.render(t[1]["B"]))
    b = pf.s("simprd", body_of(pf, rel))
    cv_ = " ".join(pf.db.render(pf.done[c][1]["ps"][1]["A"]))
    mv_ = " ".join(pf.db.render(pf.done[m][1]["ps"][1]["A"]))
    sv = pf.ctx
    pf.ctx = None
    h1 = sbst(pf, "c", cv_, BODYCM(d, g, 'c', 'm'))
    h2 = sbst(pf, "m", mv_, BODYCM(d, g, cv_, "m"))
    r = pf.s("rspc2v", [h1, h2], sub={"C": "NN0", "D": "NN0", "x": "c", "y": "m"})
    pf.ctx = sv
    r = pf.s("syl2anc", [c, m, r])
    return pf.s("mpd", [b, r])


C = f"( D TMReal G /\\ {HCM_} /\\ C e. dom G )"
pf = Pf(C)
b = body_at(pf, pf.h("D TMReal G"), pf.h("C e. NN0"), pf.h("M e. NN0"))
b = pf.s("mpd", [pf.h(ZER("C", "M")), b])
pf.s("mpd", [pf.h("C e. dom G"), pf.s("simpld", b)])
thm("tmrealdef", RTXT + "The defined case:  started on a tape that "
    "represents a stack ` C ` in the domain of ` G ` , the machine halts on "
    "a tape that represents ` ( G `` C ) ` .",
    f"( {C} -> {DEFB('D', 'G', 'C', 'M')} )", pf)

C = (f"( D TMReal G /\\ {HCM_} /\\ ( -. C e. dom G /\\ "
     f"{REACH('D', X0('C', 'M'), 'Y')} ) )")
pf = Pf(C)
b = body_at(pf, pf.h("D TMReal G"), pf.h("C e. NN0"), pf.h("M e. NN0"))
b = pf.s("mpd", [pf.h(ZER("C", "M")), b])
b = pf.s("mpd", [pf.h("-. C e. dom G"), pf.s("simprd", b)])
# Y is a set.
rn = pf.a("tmreachrn", [pf.h(REACH("D", X0("C", "M"), "Y"))])


def _l(pf):
    e = pf.h(f"{X0('C', 'M')} = Y")
    return pf.s("eqeltrrd", [e, ai(pf, pf.s(
        "opex", "", sub={"A": "0", "B": STK("C", "M")}))])


def _r(pf):
    return pf.a("elex", [pf.h(f"Y e. ran {TD}")])


yv = cases(pf, rn, _l, _r)
sv = pf.ctx
pf.ctx = None
h = sbst(pf, "y", "Y", f"( {REACH('D', X0('C', 'M'), 'y')} -> y e. dom {TD} )")
sp = pf.s("spcgv", h, sub={"V": "_V", "x": "y"})
pf.ctx = sv
sp = pf.s("mpd", [b, pf.s("syl", [yv, sp])])
pf.s("mpd", [pf.h(REACH("D", X0("C", "M"), "Y")), sp])
thm("tmrealndef", RTXT + "The undefined case:  started on a tape that "
    "represents a stack ` C ` outside the domain of ` G ` , the machine "
    "never halts.",
    f"( {C} -> Y e. dom {TD} )", pf)


def ZERc(c, m):
    return ZER(c, m)


def realintro(pf, d, g, dtm, gv, defc, undefc, zv="z"):
    """Proves ` ( ph -> d TMReal g ) ` where ph is the current context
    (which must not contain c, m, y, z), from steps dtm ` ( ph -> d e. TM ) `
    and gv ` ( ph -> g e. _V ) ` .  defc gets the context
    ` ( K /\\ c e. dom g ) ` and proves DEFB; undefc gets
    ` ( ( K /\\ -. c e. dom g ) /\\ REACH(d, X0(c,m), z) ) ` and proves
    ` z e. dom ( TMStep ` d ) ` , where K is
    ` ( ( ( ph /\\ c e. NN0 ) /\\ m e. NN0 ) /\\ ZER(c,m) ) ` ."""
    ph = pf.ctx
    K = f"( ( ( {ph} /\\ c e. NN0 ) /\\ m e. NN0 ) /\\ {ZER('c', 'm')} )"
    pf.ctx = f"( {K} /\\ c e. dom {g} )"
    p1 = defc(pf)
    pf.ctx = K
    p1 = pf.s("ex", p1)
    RZ = REACH(d, X0("c", "m"), zv)
    pf.ctx = f"( ( {K} /\\ -. c e. dom {g} ) /\\ {RZ} )"
    p2 = undefc(pf)
    pf.ctx = f"( {K} /\\ -. c e. dom {g} )"
    p2 = pf.s("alrimiv", pf.s("ex", p2), sub={"x": zv})
    sv = pf.ctx
    pf.ctx = None
    cb = pf.s("cbvalvw", sbst(pf, zv, "y",
                              f"( {RZ} -> {zv} e. dom {TS(d)} )"),
              sub={"x": zv, "y": "y"})
    pf.ctx = sv
    p2 = pf.s("mpbid", [p2, ai(pf, cb)])
    pf.ctx = K
    p2 = pf.s("ex", p2)
    pq = pf.s("jca", [p1, p2])
    pf.ctx = f"( ( {ph} /\\ c e. NN0 ) /\\ m e. NN0 )"
    pq = pf.s("ex", pq)
    pf.ctx = f"( {ph} /\\ c e. NN0 )"
    pq = pf.s("ralrimiva", pq)
    pf.ctx = ph
    pq = pf.s("ralrimiva", pq)
    bd = pf.s("jca", [dtm, pq])
    dv = pf.a("elex", [dtm])
    br = pf.a("tmrealbr", [dv, gv], sub={"V": "_V", "W": "_V"})
    return pf.s("mpbird", [bd, br])


def induct(pf, ph, x, y, A, P, base, step):
    """Induction on ` A e. NN0 ` with ` nn0indd ` :  base gets the
    context ph and proves P(0), step gets ` ( ( ph /\\ y e. NN0 ) /\\
    P(y) ) ` and proves P(y + 1).  Returns the closed step
    ` ( ( ph /\\ A e. NN0 ) -> P(A) ) ` ."""
    sv = pf.ctx
    pf.ctx = None
    hs = [sbst(pf, x, v, P(x)) for v in ("0", y, f"( {y} + 1 )", A)]
    pf.ctx = ph
    b = base(pf)
    pf.ctx = f"( ( {ph} /\\ {y} e. NN0 ) /\\ {P(y)} )"
    s = step(pf)
    pf.ctx = None
    r = pf.s("nn0indd", hs + [b, s], sub={"x": x, "y": y})
    pf.ctx = sv
    return r


# Blocks and tapes of stacks.

OPU = "( u e. _V , v e. _V |-> ( 1 NCPair u ) )"


def BSEQ(r, a):
    return f"( seq 0 ( {OPU} , ( NN0 X. {{ ( 2 NCPair {r} ) }} ) ) ` {a} )"


def BLK(a, r):
    return f"( {a} TMBlk {r} )"


C = "( A e. NN0 /\\ R e. NN0 )"
pf = Pf(C)
sv = pf.ctx
pf.ctx = None
h1 = sbst(pf, "a", "A", BSEQ("r", "a"), "class")
h2 = sbst(pf, "r", "R", BSEQ("r", "A"), "class")
o = pf.s("ovmpo", [h1, h2, pf.s("df-tmblk", ""),
                   pf.s("fvex", "", sub={"F": f"seq 0 ( {OPU} , ( NN0 X. "
                                         "{ ( 2 NCPair R ) } ) )",
                                         "A": "A"})],
         sub={"x": "a", "y": "r", "C": "NN0", "D": "NN0"})
pf.ctx = sv
pf.s("syl", [pf.h(C), o])
thm("tmreallemblkval", "Lemma for ~ df-tmreal :  the value of the block "
    "operation ~ df-tmblk .",
    f"( {C} -> {BLK('A', 'R')} = {BSEQ('R', 'A')} )", pf)

C = "R e. NN0"
pf = Pf(C)
v = pf.a("tmreallemblkval", [pf.a("0nn0"), pf.h(C)])
s1 = pf.a("seq1", [pf.a("0z")], sub={
    ".+": OPU, "F": "( NN0 X. { ( 2 NCPair R ) } )"})
f2 = pf.a("fvconst2g", [pf.a("ncpaircl", [pf.a("2nn0"), pf.h(C)]),
                        pf.a("0nn0")], sub={"A": "NN0", "D": "NN0"})
pf.s("eqtrd", [v, pf.s("eqtrd", [s1, f2])])
thm("tmreallemblk0", "Lemma for ~ df-tmreal :  the block of the entry "
    "` 0 ` is the cell with ` 2 ` .",
    f"( {C} -> {BLK('0', 'R')} = ( 2 NCPair R ) )", pf)

C = "( A e. NN0 /\\ R e. NN0 )"
pf = Pf(C)
a1 = pf.a("peano2nn0", [pf.h("A e. NN0")])
v = pf.a("tmreallemblkval", [a1, pf.h("R e. NN0")])
uz = pf.s("sylib", [pf.h("A e. NN0"), pf.s("elnn0uz", "", sub={"N": "A"})])
sp = pf.a("seqp1", [uz], sub={".+": OPU,
                               "F": "( NN0 X. { ( 2 NCPair R ) } )"})
SQ = f"seq 0 ( {OPU} , ( NN0 X. {{ ( 2 NCPair R ) }} ) )"
ov = pf.a("tmdeclemonesov", [pf.a("fvex", sub={"F": SQ, "A": "A"}),
                             pf.a("fvex", sub={
                                 "F": "( NN0 X. { ( 2 NCPair R ) } )",
                                 "A": "( A + 1 )"})])
b0 = pf.a("tmreallemblkval", [pf.h("A e. NN0"), pf.h("R e. NN0")])
b1 = pf.s("oveq2d", b0, sub={"C": "1", "F": "NCPair"})
pf.s("eqtr4d", [pf.s("eqtrd", [v, pf.s("eqtrd", [sp, ov])]), b1])
thm("tmreallemblksuc", "Lemma for ~ df-tmreal :  the block of the entry "
    "` ( A + 1 ) ` is a cell with ` 1 ` followed by the block of ` A ` .",
    f"( {C} -> {BLK('( A + 1 )', 'R')} = ( 1 NCPair {BLK('A', 'R')} ) )",
    pf)


def PR(x):
    return (f"( {x} e. NN0 /\\ A. i e. NN0 ( {x} NCNth i ) e. "
            "( 0 ..^ 3 ) )")


C = f"( S e. ( 0 ..^ 3 ) /\\ {PR('R')} )"
pf = Pf(C)
sn = pf.s("sseldd", [ai(pf, pf.s("fzo0ssnn0", "", sub={"N": "3"})),
                     pf.h("S e. ( 0 ..^ 3 )")])
pc = pf.a("ncpaircl", [sn, pf.h("R e. NN0")])
pf.ctx = f"( {C} /\\ j e. NN0 )"
o = pf.s("sylib", [pf.h("j e. NN0"), pf.s("elnn0", "", sub={"A": "j"})])


def _nn(pf):
    e = pf.a("tmdeclemconsnn", [pf.lift(sn), pf.h("R e. NN0"),
                                 pf.h("j e. NN")])
    i1 = pf.a("nnm1nn0", [pf.h("j e. NN")])
    sv = pf.ctx
    pf.ctx = None
    r = pf.s("rspcv", sbst(pf, "i", "( j - 1 )",
                           "( R NCNth i ) e. ( 0 ..^ 3 )"),
             sub={"B": "NN0", "x": "i"})
    pf.ctx = sv
    r = pf.s("mpd", [pf.h("A. i e. NN0 ( R NCNth i ) e. ( 0 ..^ 3 )"),
                     pf.s("syl", [i1, r])])
    return pf.s("eqeltrd", [e, r])


def _z(pf):
    e = pf.s("oveq2d", pf.h("j = 0"), sub={"C": "( S NCPair R )",
                                           "F": "NCNth"})
    e2 = pf.a("tmdeclemcons0", [pf.lift(sn), pf.h("R e. NN0")])
    return pf.s("eqeltrd", [pf.s("eqtrd", [e, e2]),
                            pf.h("S e. ( 0 ..^ 3 )")])


el = cases(pf, o, _nn, _z)
pf.ctx = C
el = pf.s("ralrimiva", el)
sv = pf.ctx
pf.ctx = None
cb = pf.s("cbvralvw", sbst(pf, "j", "i",
                           "( ( S NCPair R ) NCNth j ) e. ( 0 ..^ 3 )"),
          sub={"x": "j", "y": "i", "A": "NN0"})
pf.ctx = sv
el = pf.s("sylib", [el, cb])
pf.s("jca", [pc, el])
thm("tmreallempr", "Lemma for ~ df-tmreal :  a cell with a symbol below "
    "` 3 ` in front of a code whose entries are below ` 3 ` .",
    f"( {C} -> {PR('( S NCPair R )')} )", pf)


def in3(pf, n):
    """Proves ` ( ctx -> n e. ( 0 ..^ 3 ) ) ` for n in 0, 1, 2."""
    nn = {"0": "0nn0", "1": "1nn0", "2": "2nn0"}[n]
    lt = {"0": "3pos", "1": "1lt3", "2": "2lt3"}[n]
    e = pf.s("3pm3.2i", [pf.s(nn, ""), pf.s("3nn", ""), pf.s(lt, "")])
    e = pf.s("mpbir", [e, pf.s("elfzo0", "", sub={"A": n, "B": "3"})])
    return ai(pf, e) if pf.ctx else e


C = f"( A e. NN0 /\\ {PR('R')} )"
pf.ctx = None
pf = Pf(C)


def P_(x):
    return PR(BLK(x, "R"))


def _base(pf):
    e = pf.a("tmreallemblk0", [pf.h("R e. NN0")])
    p = pf.a("tmreallempr", [in3(pf, "2"), pf.h(PR("R"))])
    return pf.s("mpbird", [p, rw(pf, P_("0"), [e])])


def _step(pf):
    e = pf.a("tmreallemblksuc", [pf.h("y e. NN0"), pf.h("R e. NN0")])
    p = pf.a("tmreallempr", [in3(pf, "1"), pf.h(P_("y"))])
    return pf.s("mpbird", [p, rw(pf, P_("( y + 1 )"), [e])])


ind = induct(pf, PR("R"), "x", "y", "A", P_, _base, _step)
pf.s("syl", [pf.s("jca", [pf.h(PR("R")), pf.h("A e. NN0")]), ind])
thm("tmreallemblkpr", "Lemma for ~ df-tmreal :  the block of an entry in "
    "front of a code whose entries are below ` 3 ` .",
    f"( {C} -> {P_('A')} )", pf)


def OPS(c, m):
    return (f"( u e. _V , v e. _V |-> ( ( {c} NCNth ( {m} - v ) ) TMBlk u ) )")


def SSEQ(c, m, j):
    return f"( seq 0 ( {OPS(c, m)} , ( _I |` NN0 ) ) ` {j} )"


def TAPE(c, m):
    return f"( TMDec ` ( 0 NCPair {SSEQ(c, m, m)} ) )"


C = "( C e. NN0 /\\ M e. NN0 )"
pf = Pf(C)
sv = pf.ctx
pf.ctx = None
h1 = sbst(pf, "c", "C", TAPE("c", "m"), "class")
h2 = sbst(pf, "m", "M", TAPE("C", "m"), "class")
o = pf.s("ovmpo", [h1, h2, pf.s("df-tmstk", ""),
                   pf.s("fvex", "", sub={"F": "TMDec", "A": f"( 0 NCPair "
                                         f"{SSEQ('C', 'M', 'M')} )"})],
         sub={"x": "c", "y": "m", "C": "NN0", "D": "NN0"})
pf.ctx = sv
pf.s("syl", [pf.h(C), o])
thm("tmreallemstkval", "Lemma for ~ df-tmreal :  the value of the tape "
    "operation ~ df-tmstk .",
    f"( {C} -> {STK('C', 'M')} = {TAPE('C', 'M')} )", pf)

C = "( X e. _V /\\ Y e. _V )"
pf = Pf()
h1 = sbst(pf, "u", "w", "( ( C NCNth ( M - v ) ) TMBlk u )", "class")
h2 = sbst(pf, "v", "z", "( ( C NCNth ( M - v ) ) TMBlk w )", "class")
e = pf.s("ovmpo", [h1, h2, pf.s("eqid", "", sub={"A": OPS("C", "M")}),
                   pf.s("ovex", "", sub={"A": "( C NCNth ( M - z ) )",
                                         "B": "w", "F": "TMBlk"})],
         sub={"x": "u", "y": "v", "A": "w", "B": "z", "C": "_V",
              "D": "_V"})
EQ = f"( w {OPS('C', 'M')} z ) = ( ( C NCNth ( M - z ) ) TMBlk w )"
g1 = sbst(pf, "w", "X", EQ)
g2 = sbst(pf, "z", "Y", tokrep(EQ, {"w": "X"}))
pf.s("vtocl2ga", [g1, g2, e], sub={"x": "w", "y": "z", "C": "_V",
                                   "D": "_V"})
thm("tmreallemstkov", "Lemma for ~ df-tmreal :  the operation of the "
    "sequence in ~ df-tmstk puts the block of an entry in front.",
    f"( {C} -> ( X {OPS('C', 'M')} Y ) = ( ( C NCNth ( M - Y ) ) TMBlk "
    "X ) )", pf)

pf = Pf()
s1 = pf.s("seq1", "", sub={"M": "0", ".+": OPS("C", "M"),
                           "F": "( _I |` NN0 )"})
s1 = pf.s("ax-mp", [pf.s("0z", ""), s1])
s2 = pf.s("ax-mp", [pf.s("0nn0", ""),
                    pf.s("fvresi", "", sub={"A": "NN0", "B": "0"})])
pf.s("eqtri", [s1, s2])
thm("tmreallemstk0", "Lemma for ~ df-tmreal :  the sequence of ~ df-tmstk "
    "starts with ` 0 ` .", f"{SSEQ('C', 'M', '0')} = 0", pf)

C = "J e. NN0"
pf = Pf(C)
uz = pf.s("sylib", [pf.h(C), pf.s("elnn0uz", "", sub={"N": "J"})])
sp = pf.a("seqp1", [uz], sub={".+": OPS("C", "M"), "F": "( _I |` NN0 )"})
ov = pf.a("tmreallemstkov", [
    pf.a("fvex", sub={"F": f"seq 0 ( {OPS('C', 'M')} , ( _I |` NN0 ) )",
                      "A": "J"}),
    pf.a("fvex", sub={"F": "( _I |` NN0 )", "A": "( J + 1 )"})],
    sub={"C": "C", "M": "M"})
fi = pf.a("fvresi", [pf.a("peano2nn0", [pf.h(C)])], sub={"A": "NN0"})
r = pf.s("eqtrd", [sp, ov])
pf.s("mpbid", [r, rw(pf, " ".join(pf.db.render(pf.done[r][1]["ps"])),
                     [fi])])
thm("tmreallemstksuc", "Lemma for ~ df-tmreal :  the recursion of the "
    "sequence of ~ df-tmstk .",
    f"( {C} -> {SSEQ('C', 'M', '( J + 1 )')} = ( ( C NCNth ( M - ( J + 1 "
    f") ) ) TMBlk {SSEQ('C', 'M', 'J')} ) )", pf)

pf = Pf("i e. NN0")
e = pf.a("tmdeclemsupp", [pf.a("0nn0"), pf.h("i e. NN0"),
                          pf.a("nn0ge0", [pf.h("i e. NN0")])])
e = pf.s("eqeltrd", [e, in3(pf, "0")])
pf.ctx = None
e = pf.s("rgen", e)
pf.s("pm3.2i", [pf.s("0nn0", ""), e])
thm("tmreallempr0", "Lemma for ~ df-tmreal :  the entries of the code ` 0 ` "
    "are below ` 3 ` .", PR("0"), pf)

PH = "( C e. NN0 /\\ M e. NN0 )"


def P_(x):
    return f"( {x} <_ M -> {PR(SSEQ('C', 'M', x))} )"


pf = Pf(PH)


def _base(pf):
    e = pf.s("tmreallemstk0", "", sub={"C": "C", "M": "M"})
    p = ai(pf, pf.s("tmreallempr0", ""))
    p = pf.s("mpbird", [p, rw(pf, PR(SSEQ("C", "M", "0")), [ai(pf, e)])])
    return pf.s("a1d", p, sub={"ch": "0 <_ M"})


def _step(pf):
    sv = pf.ctx
    pf.ctx = f"( {sv} /\\ ( y + 1 ) <_ M )"
    y0 = pf.h("y e. NN0")
    yr = pf.s("nn0red", y0)
    le = pf.s("letrd", [yr, pf.s("nn0red", pf.a("peano2nn0", [y0])),
                        pf.s("nn0red", pf.h("M e. NN0")),
                        pf.s("lep1d", yr), pf.h("( y + 1 ) <_ M")])
    p = pf.s("mpd", [le, pf.h(P_("y"))])
    d = pf.a("nn0sub", [pf.a("peano2nn0", [y0]), pf.h("M e. NN0")])
    d = pf.s("mpbid", [pf.h("( y + 1 ) <_ M"), d])
    en = pf.a("tmdeclemcl", [pf.h("C e. NN0"), d])
    b = pf.a("tmreallemblkpr", [en, p])
    e = pf.a("tmreallemstksuc", [y0], sub={"C": "C", "M": "M"})
    r = pf.s("mpbird", [b, rw(pf, PR(SSEQ("C", "M", "( y + 1 )")), [e])])
    pf.ctx = sv
    return pf.s("ex", r)


ind = induct(pf, PH, "x", "y", "J", P_, _base, _step)
thm("tmreallemstkpr", "Lemma for ~ df-tmreal :  the codes in the sequence "
    "of ~ df-tmstk have entries below ` 3 ` .",
    f"( ( {PH} /\\ J e. NN0 ) -> {P_('J')} )", pf)

C = "( C e. NN0 /\\ M e. NN0 )"
pf = Pf(C)
X = SSEQ("C", "M", "M")
pr = pf.a("tmreallemstkpr", [pf.h(C), pf.h("M e. NN0")])
pr = pf.s("mpd", [pf.s("leidd", pf.s("nn0red", pf.h("M e. NN0"))), pr])
xn = pf.s("simpld", pr)
T = f"( TMDec ` ( 0 NCPair {X} ) )"
tc = pf.a("tmdeccl", [pf.a("ncpaircl", [pf.a("0nn0"), xn])])
fn = pf.a("ffn", [pf.a("elmapi", [tc])])
pf.ctx = f"( {C} /\\ j e. ZZ )"
dp = pf.a("tmdecpair", [pf.a("0nn0"), pf.lift(xn), pf.h("j e. ZZ")])
IFX = f"if ( 0 <_ j , ( {X} NCNth j ) , ( 0 NCNth ( -u j - 1 ) ) )"
sv = pf.ctx
pf.ctx = f"( {sv} /\\ 0 <_ j )"
jn = pf.s("sylibr", [pf.s("jca", [pf.h("j e. ZZ"), pf.h("0 <_ j")]),
                     pf.s("elnn0z", "", sub={"N": "j"})])
pa = pf.lift(pf.s("simprd", pr))
pf.ctx = None
rs = pf.s("rspcv", sbst(pf, "i", "j", f"( {X} NCNth i ) e. ( 0 ..^ 3 )"),
          sub={"B": "NN0", "x": "i"})
pf.ctx = f"( {sv} /\\ 0 <_ j )"
c1 = pf.s("mpd", [pa, pf.s("syl", [jn, rs])])
pf.ctx = f"( {sv} /\\ -. 0 <_ j )"
ng = pf.a("tmdeclemneg", [pf.h("j e. ZZ"), pf.h("-. 0 <_ j")])
z = pf.a("tmdeclemsupp", [pf.a("0nn0"), ng, pf.a("nn0ge0", [ng])])
c2 = pf.s("eqeltrd", [z, in3(pf, "0")])
pf.ctx = sv
ic = pf.s("ifclda", [c1, c2])
el = pf.s("eqeltrd", [dp, ic])
pf.ctx = C
al = pf.s("ralrimiva", el)
ff = pf.s("sylibr", [pf.s("jca", [fn, al]),
                     pf.s("ffnfv", "", sub={"F": T, "A": "ZZ",
                                            "B": "( 0 ..^ 3 )", "x": "j"})])
em = pf.s("elmapd", [ai(pf, pf.s("ovex", "", sub={"A": "0", "B": "3",
                                                   "F": "..^"})),
                     ai(pf, pf.s("zex", ""))], sub={"C": T})
tt = pf.s("mpbird", [ff, em])
pf.s("eqeltrd", [pf.a("tmreallemstkval", [pf.h("C e. NN0"),
                                          pf.h("M e. NN0")]), tt])
thm("tmreallemstk3", "Lemma for ~ df-tmreal :  the tape of a stack uses "
    "only the symbols ` 0 ` , ` 1 ` and ` 2 ` .",
    f"( {C} -> {STK('C', 'M')} e. ( ( 0 ..^ 3 ) ^m ZZ ) )", pf)

C = "( C e. NN0 /\\ M e. NN0 /\\ K e. ( ZZ>= ` 3 ) )"
pf = Pf(C)
t3 = pf.a("tmreallemstk3", [pf.h("C e. NN0"), pf.h("M e. NN0")])
fz = pf.a("fzoss2", [pf.h("K e. ( ZZ>= ` 3 )")], sub={"M": "0"})
ms = pf.a("mapss", [pf.a("ovex", sub={"A": "0", "B": "K", "F": "..^"}), fz],
          sub={"C": "ZZ"})
pf.s("sseldd", [ms, t3])
thm("tmreallemstkk", "Lemma for ~ df-tmreal :  the tape of a stack is a "
    "tape with symbols below ` K ` for every ` K >_ 3 ` .",
    f"( {C} -> {STK('C', 'M')} e. ( ( 0 ..^ K ) ^m ZZ ) )", pf)

C = "( C e. NN0 /\\ M e. NN0 )"
pf = Pf(C)
t3 = pf.a("tmreallemstk3", [pf.h("C e. NN0"), pf.h("M e. NN0")])
ms = pf.a("mapss", [pf.a("nn0ex"), pf.a("fzo0ssnn0", sub={"N": "3"})],
          sub={"C": "ZZ"})
pf.s("sseldd", [ms, t3])
thm("tmreallemstknn0", "Lemma for ~ df-tmreal :  the tape of a stack is a "
    "tape.", f"( {C} -> {STK('C', 'M')} e. ( NN0 ^m ZZ ) )", pf)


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


# The value of a function carried out by a machine is a stack.

C = "( D TMReal G /\\ C e. NN0 /\\ C e. dom G )"
pf = Pf(C)
pf.ctx = f"( {C} /\\ i e. ( ZZ>= ` C ) )"
iu = pf.h("i e. ( ZZ>= ` C )")
z = pf.a("tmdeclemsupp", [pf.h("C e. NN0"),
                          pf.a("eluznn0", [pf.h("C e. NN0"), iu]),
                          pf.a("eluzle", [iu])])
pf.ctx = C
zer = pf.s("ralrimiva", z)
df = pf.a("tmrealdef", [pf.h("D TMReal G"),
                        pf.s("3jca", [pf.h("C e. NN0"), pf.h("C e. NN0"),
                                      zer]), pf.h("C e. dom G")],
          sub={"M": "C"})
UGC = STK("( G ` C )", "k")


def body(pf):
    xc = pf.a("opelxpi", [pf.a("0nn0"), pf.a("tmreallemstknn0", [
        pf.h("C e. NN0"), pf.h("C e. NN0")])])
    rc = pf.a("tmreachcl", [pf.a("tmrealtm", [pf.h("D TMReal G")]), xc,
                            pf.h(REACH("D", X0("C", "C"),
                                       f"<. q , {UGC} >."))])
    u = pf.a("opelxp2", [rc])
    f = pf.a("elmapi", [u])
    d0 = pf.s("eleqtrrd", [ai(pf, pf.s("0z", "")), pf.a("fdm", [f])])
    op = pf.a("funfvop", [pf.a("ffun", [f]), d0])
    sv = pf.ctx
    pf.ctx = None
    ep = pf.s("elmpocl", pf.s("df-tmstk", ""), sub={
        "X": f"<. 0 , ( {UGC} ` 0 ) >.", "S": "( G ` C )", "T": "k"})
    pf.ctx = sv
    return pf.s("simpld", pf.s("syl", [op, ep]))


rex2el(pf, df, "q", "k", body)
thm("tmrealfv", RTXT + "The value of ` G ` at a stack in its domain is a "
    "stack, that is, a nonnegative integer.",
    f"( {C} -> ( G ` C ) e. NN0 )", pf)

# Composition.

C = "( D TMReal F /\\ C e. NN0 /\\ C e. dom F )"
pf = Pf(C)
fv = pf.a("tmrealfv", [pf.h("D TMReal F"), pf.h("C e. NN0"),
                       pf.h("C e. dom F")], sub={"G": "F"})
ne = pf.a("nelne2", [pf.a("nn0cn", [fv]), ai(pf, pf.s("0ncn", ""))])
fr = pf.a("fvfundmfvn0", [ne])
fu = pf.s("simprd", fr)
cd = pf.a("eldmressnsn", [pf.h("C e. dom F")])
FR = "( F |` { C } )"
v1 = pf.a("fvco", [fu, cd], sub={"F": "G"})
cv_ = pf.a("elex", [pf.h("C e. NN0")])
v2 = pf.a("fvressn", [cv_], sub={"F": "F"})
v1 = pf.s("eqtrd", [v1, pf.s("fveq2d", v2, sub={"F": "G"})])
rc = ai(pf, pf.s("resco", "", sub={"A": "G", "B": "F", "C": "{ C }"}))
v3 = pf.a("fvressn", [cv_], sub={"F": "( G o. F )"})
v4 = pf.s("fveq1d", rc, sub={"A": "C"})
val = pf.s("eqtrd", [pf.s("eqtr3d", [v3, v4]), v1])
d1 = ai(pf, pf.s("eldmeldmressn", "", sub={"X": "C", "F": "( G o. F )"}))
d2 = pf.s("eleq2d", pf.s("dmeqd", rc), sub={"C": "C"})
d3 = pf.a("dmfco", [fu, cd], sub={"F": "G"})
d4 = pf.s("eleq1d", v2, sub={"C": "dom G"})
dom = pf.s("bitrd", [pf.s("bitrd", [pf.s("bitrd", [d1, d2]), d3]), d4])
pf.s("jca", [dom, val])
thm("tmreallemfco", "Lemma for ~ tmrealco :  a function carried out by a "
    "machine has a unique value at a stack in its domain, so the domain and "
    "the value of a composition behave as for functions.",
    f"( {C} -> ( ( C e. dom ( G o. F ) <-> ( F ` C ) e. dom G ) /\\ "
    "( ( G o. F ) ` C ) = ( G ` ( F ` C ) ) ) )", pf)

X0t = "<. 0 , t >."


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


N3 = "( N + 3 )"
CTX = (f"( ( D TMReal F /\\ E TMReal G ) /\\ N e. NN /\\ ( M e. TM /\\ "
       f"{PT('M', 'N', N3)} ) )")
pf = Pf(CTX)
GF = "( G o. F )"
fvv = pf.a("tmrealv", [pf.h("D TMReal F")], sub={"G": "F"})
gvv = pf.a("tmrealv", [pf.h("E TMReal G")], sub={"D": "E"})
gv = pf.a("coexg", [pf.s("simprd", gvv), pf.s("simprd", fvv)])
n0 = pf.a("nnnn0", [pf.h("N e. NN")])
k3 = pf.s("3jca", [ai(pf, pf.s("3z", "")),
                   pf.s("zaddcld", [pf.a("nnz", [pf.h("N e. NN")]),
                                    ai(pf, pf.s("3z", ""))]),
                   pf.a("nn0addge2", [ai(pf, pf.s("3re", "")), n0])])
k3 = pf.s("sylibr", [k3, pf.s("eluz2", "", sub={"M": "3", "N": N3})])


def ptt(pf):
    """` ( ctx -> ( FWD /\\ BWD ) ) ` at the tape ` ( c TMStk m ) ` ."""
    tk = pf.a("tmreallemstkk", [pf.h("c e. NN0"), pf.h("m e. NN0"),
                                pf.lift(k3)])
    return ral_at(pf, pf.h(PT("M", "N", N3)), tk)


def defc(pf):
    cF = pf.s("sseldd", [ai(pf, pf.s("dmcoss", "", sub={"A": "G",
                                                       "B": "F"})),
                         pf.h(f"c e. dom {GF}")])
    fco = pf.a("tmreallemfco", [pf.h("D TMReal F"), pf.h("c e. NN0"), cF],
               sub={"C": "c", "G": "G"})
    cG = pf.s("mpbid", [pf.h(f"c e. dom {GF}"), pf.s("simpld", fco)])
    fcn = pf.a("tmrealfv", [pf.h("D TMReal F"), pf.h("c e. NN0"), cF],
               sub={"G": "F", "C": "c"})
    dF = pf.a("tmrealdef", [pf.h("D TMReal F"),
                            pf.s("3jca", [pf.h("c e. NN0"), pf.h("m e. NN0"),
                                          pf.h(ZER("c", "m"))]), cF],
              sub={"G": "F", "C": "c", "M": "m"})
    FC = "( F ` c )"
    R0 = f"<. a , {STK(FC, 'b')} >."

    def b1(pf):
        dE = pf.a("tmrealdef", [pf.h("E TMReal G"),
                                pf.s("3jca", [pf.lift(fcn), pf.h("b e. NN0"),
                                              pf.h(ZER(FC, "b"))]),
                                pf.lift(cG)],
                  sub={"D": "E", "C": FC, "M": "b"})
        GFC = f"( G ` {FC} )"
        S0 = f"<. j , {STK(GFC, 'l')} >."

        def b2(pf):
            pt = ptt(pf)
            fw = pf.s("simpld", pt)
            sv = pf.ctx
            pf.ctx = None
            FB = norm(FWD("M", "N"))
            ins = tokrep(FB, {"t": STK("c", "m")})
            inner = pf.parse(ins)[1]["ph"][1]["ph"]
            inner = " ".join(pf.db.render(inner))
            h = sub2(pf, "r", R0, "s", S0, inner)
            sp = pf.s("spc2gv", h, sub={"V": "_V", "W": "_V", "x": "r",
                                        "y": "s"})
            pf.ctx = sv
            sp = pf.s("mpd", [fw, pf.s("syl2anc", [
                ai(pf, pf.s("opex", "", sub={"A": "a", "B": STK(FC, "b")})),
                ai(pf, pf.s("opex", "", sub={"A": "j",
                                             "B": STK(GFC, "l")})), sp])])
            # The antecedent.
            o2 = pf.a("op2ndg", [pf.h("a e. NN0"),
                                 pf.a("ovex", sub={"A": FC, "B": "b",
                                                   "F": "TMStk"})])
            r2 = rwi(pf, pf.h(REACH("E", X0(FC, "b"), S0)),
                     [pf.s("eqcomd", o2)])
            an = pf.s("jca", [pf.s("jca", [pf.h(REACH("D", X0("c", "m"), R0)),
                                           pf.h(f"-. {R0} e. dom {TD}")]),
                              pf.s("jca", [r2, pf.h(f"-. {S0} e. dom {TE}")])])
            cc = pf.s("mpd", [an, sp])
            o1 = pf.a("op1stg", [pf.h("j e. NN0"),
                                 pf.a("ovex", sub={"A": GFC, "B": "l",
                                                   "F": "TMStk"})])
            o3 = pf.a("op2ndg", [pf.h("j e. NN0"),
                                 pf.a("ovex", sub={"A": GFC, "B": "l",
                                                   "F": "TMStk"})])
            cc = rwi(pf, cc, [o1, o3])
            ev = pf.s("eqcomd", pf.s("simprd", fco))
            cc = rwi(pf, cc, [ev])
            zz = rwi(pf, pf.h(ZER(GFC, "l")), [ev])
            jn = pf.a("nn0addcl", [pf.h("j e. NN0"), pf.lift(n0)])
            inst = pf.s("3jca", [zz, pf.s("simpld", cc), pf.s("simprd", cc)])
            body = norm(DEFB("M", GF, "c", "m"))
            t = pf.parse(body)
            P = " ".join(pf.db.render(t[1]["ph"][1]["ph"]))
            sv = pf.ctx
            pf.ctx = None
            h1 = sbst(pf, "q", "( j + N )", P)
            Pq = " ".join(pf.db.render(pf.done[h1][1]["ps"][1]["ps"]))
            h2 = sbst(pf, "k", "l", Pq)
            ev2 = pf.s("rspc2ev", [h1, h2], sub={"C": "NN0", "D": "NN0",
                                                 "x": "q", "y": "k"})
            pf.ctx = sv
            return pf.s("syl3anc", [jn, pf.h("l e. NN0"), inst, ev2])
        return rex2el(pf, dE, "j", "l", b2)
    return rex2el(pf, dF, "a", "b", b1)


def undefc(pf):
    U0 = pf.ctx
    pf.ctx = f"( {U0} /\\ -. z e. dom {TS('M')} )"
    pt = ptt(pf)
    bw = pf.s("simprd", pt)
    sv = pf.ctx
    pf.ctx = None
    BB = norm(BWD("M", "N"))
    ins = tokrep(BB, {"t": STK("c", "m")})
    inner = " ".join(pf.db.render(pf.parse(ins)[1]["ph"]))
    sp = pf.s("spvv", sbst(pf, "u", "z", inner), sub={"x": "u", "y": "z"})
    pf.ctx = sv
    ex = pf.s("mpd", [pf.s("jca", [pf.h(REACH("M", X0("c", "m"), "z")),
                                   pf.h(f"-. z e. dom {TS('M')}")]),
                      pf.s("syl", [bw, sp])])

    def b(pf):
        o = ai(pf, pf.s("exmid", "", sub={"ph": "c e. dom F"}))

        def left(pf):
            fco = pf.a("tmreallemfco", [pf.h("D TMReal F"), pf.h("c e. NN0"),
                                        pf.h("c e. dom F")],
                       sub={"C": "c", "G": "G"})
            nG = pf.s("mtbid", [pf.h(f"-. c e. dom {GF}"),
                                pf.s("simpld", fco)])
            fcn = pf.a("tmrealfv", [pf.h("D TMReal F"), pf.h("c e. NN0"),
                                    pf.h("c e. dom F")],
                       sub={"G": "F", "C": "c"})
            dF = pf.a("tmrealdef", [pf.h("D TMReal F"),
                                    pf.s("3jca", [pf.h("c e. NN0"),
                                                  pf.h("m e. NN0"),
                                                  pf.h(ZER("c", "m"))]),
                                    pf.h("c e. dom F")],
                      sub={"G": "F", "C": "c", "M": "m"})
            FC = "( F ` c )"
            R0 = f"<. a , {STK(FC, 'b')} >."

            def b1(pf):
                hy = pf.s("jca", [pf.s("jca", [
                    pf.h(REACH("D", X0("c", "m"), "o")),
                    pf.h(f"-. o e. dom {TD}")]), pf.s("jca", [
                        pf.h(REACH("D", X0("c", "m"), R0)),
                        pf.h(f"-. {R0} e. dom {TD}")])])
                eq = pf.a("tmreachhalt", [hy], sub={"D": "D"})
                e2 = pf.s("fveq2d", eq, sub={"F": "2nd"})
                o2 = pf.a("op2ndg", [pf.h("a e. NN0"),
                                     pf.a("ovex", sub={"A": FC, "B": "b",
                                                       "F": "TMStk"})])
                e2 = pf.s("eqtrd", [e2, o2])
                r = rwi(pf, pf.h(REACH("E", "<. 0 , ( 2nd ` o ) >.", "p")),
                        [e2])
                nd = pf.a("tmrealndef", [
                    pf.h("E TMReal G"),
                    pf.s("3jca", [pf.lift(fcn), pf.h("b e. NN0"),
                                  pf.h(ZER(FC, "b"))]),
                    pf.s("jca", [pf.lift(nG), r])],
                    sub={"D": "E", "C": FC, "M": "b", "Y": "p"})
                return pf.s("pm2.21dd", [nd, pf.h(f"-. p e. dom {TE}")],
                            f"( {pf.ctx} -> z e. dom {TS('M')} )")
            return rex2el(pf, dF, "a", "b", b1)

        def right(pf):
            nd = pf.a("tmrealndef", [
                pf.h("D TMReal F"),
                pf.s("3jca", [pf.h("c e. NN0"), pf.h("m e. NN0"),
                              pf.h(ZER("c", "m"))]),
                pf.s("jca", [pf.h("-. c e. dom F"),
                             pf.h(REACH("D", X0("c", "m"), "o"))])],
                sub={"G": "F", "C": "c", "M": "m", "Y": "o"})
            return pf.s("pm2.21dd", [nd, pf.h(f"-. o e. dom {TD}")],
                        f"( {pf.ctx} -> z e. dom {TS('M')} )")
        return cases(pf, o, left, right)
    r = ex2el(pf, ex, "o", "p", b)
    pf.ctx = U0
    return pf.s("pm2.18d", pf.s("ex", r))


realintro(pf, "M", GF, pf.h("M e. TM"), gv, defc, undefc)
thm("tmreallemco", "Lemma for ~ tmrealco :  the machine given by "
    "~ tmseqex for ` D ` and ` E ` carries out the composition.",
    f"( {CTX} -> M TMReal {GF} )", pf)

C0 = "( D TMReal F /\\ E TMReal G )"
pf = Pf(C0)
sq = pf.a("tmseqex", [pf.a("tmrealtm", [pf.h("D TMReal F")], sub={"G": "F"}),
                      pf.a("tmrealtm", [pf.h("E TMReal G")],
                           sub={"D": "E"})], sub={"G": "E"})
ALLK = f"A. k e. ( ZZ>= ` n ) E. m e. TM {PT('m', 'n', 'k')}"
pf.ctx = f"( ( {C0} /\\ n e. NN ) /\\ {ALLK} )"
kk = pf.a("uzaddcl", [pf.a("uzid", [pf.a("nnz", [pf.h("n e. NN")])]),
                      pf.a("3nn0")])
em = ral_at(pf, pf.h(ALLK), kk)
sv = pf.ctx
pf.ctx = None
cb = pf.s("cbvrexvw", sbst(pf, "m", "e", PT("m", "n", "( n + 3 )")),
          sub={"x": "m", "y": "e", "A": "TM"})
pf.ctx = sv
em = pf.s("sylib", [em, cb])
pf.ctx = f"( ( {sv} /\\ e e. TM ) /\\ {PT('e', 'n', '( n + 3 )')} )"
lm = pf.a("tmreallemco", [pf.h(C0), pf.h("n e. NN"),
                          pf.s("jca", [pf.h("e e. TM"),
                                       pf.h(PT("e", "n", "( n + 3 )"))])],
          sub={"M": "e", "N": "n"})
pf.ctx = f"( {sv} /\\ e e. TM )"
lm = pf.s("ex", lm)
pf.ctx = sv
r = pf.s("mpd", [em, pf.s("reximdva", lm)])
r = pf.a("rexex", [r])
sv2 = pf.ctx
pf.ctx = None
cb = pf.s("cbvexvw", sbst(pf, "e", "d", "e TMReal ( G o. F )"),
          sub={"x": "e", "y": "d"})
pf.ctx = sv2
r = pf.s("sylib", [r, cb])
pf.ctx = f"( {C0} /\\ n e. NN )"
r = pf.s("ex", r)
pf.ctx = C0
pf.s("mpd", [sq, pf.s("rexlimdva", r)])
thm("tmrealco", "The functions on stacks carried out by Turing machines "
    "are closed under composition:  if ` D ` carries out ` F ` and ` E ` "
    "carries out ` G ` , some machine carries out ` ( G o. F ) ` .",
    f"( {C0} -> E. d d TMReal ( G o. F ) )", pf)

# The cell under the head.

C = f"( A e. NN0 /\\ {PR('R')} )"
pf = Pf(C)
B0 = f"( {BLK('A', 'R')} NCNth 0 )"
o = pf.s("sylib", [pf.h("A e. NN0"), pf.s("elnn0", "", sub={"A": "A"})])


def _nn(pf):
    a = pf.h("A e. NN")
    a1 = pf.a("nnm1nn0", [a])
    s = pf.a("tmreallemblksuc", [a1, pf.h("R e. NN0")])
    npc = pf.a("npcan", [pf.a("nncn", [a]), ai(pf, pf.s("ax-1cn", ""))])
    s = rwi(pf, s, [npc])
    bc = pf.s("simpld", pf.a("tmreallemblkpr", [a1, pf.h(PR("R"))]))
    e = pf.s("oveq1d", s, sub={"C": "0", "F": "NCNth"})
    e = pf.s("eqtrd", [e, pf.a("tmdeclemcons0", [ai(pf, pf.s("1nn0", "")),
                                                  bc])])
    return pf.s("2thd", [e, pf.a("nnne0", [a])])


def _z(pf):
    s = pf.a("tmreallemblk0", [pf.h("R e. NN0")])
    e0 = pf.s("oveq1d", pf.h("A = 0"), sub={"C": "R", "F": "TMBlk"})
    e = pf.s("eqtrd", [e0, s])
    e = pf.s("oveq1d", e, sub={"C": "0", "F": "NCNth"})
    e = pf.s("eqtrd", [e, pf.a("tmdeclemcons0", [ai(pf, pf.s("2nn0", "")),
                                                  pf.h("R e. NN0")])])
    n1 = pf.s("mtbird", [ai(pf, pf.s("nesymi", pf.s("1ne2", ""))),
                         pf.s("eqeq1d", e, sub={"C": "1"})])
    n2 = pf.s("sylibr", [pf.h("A = 0"), pf.s("nne", "", sub={"A": "A",
                                                             "B": "0"})])
    return pf.s("2falsed", [n1, n2])


cases(pf, o, _nn, _z)
thm("tmreallemblkhd", "Lemma for ~ df-tmreal :  the first cell of the block "
    "of an entry ` A ` is ` 1 ` exactly when ` A ` is not zero.",
    f"( {C} -> ( {B0} = 1 <-> A =/= 0 ) )", pf)

C = f"( C e. NN0 /\\ M e. NN0 /\\ {ZER('C', 'M')} )"
pf = Pf(C)
X = SSEQ("C", "M", "M")
pr = pf.a("tmreallemstkpr", [pf.s("jca", [pf.h("C e. NN0"),
                                          pf.h("M e. NN0")]),
                             pf.h("M e. NN0")])
pr = pf.s("mpd", [pf.s("leidd", pf.s("nn0red", pf.h("M e. NN0"))), pr])
xn = pf.s("simpld", pr)
h0 = pf.s("fveq1d", pf.a("tmreallemstkval", [pf.h("C e. NN0"),
                                             pf.h("M e. NN0")]),
          sub={"A": "0"})
h0 = pf.s("eqtrd", [h0, pf.a("tmdecpairnn0", [pf.a("0nn0"), xn,
                                               pf.a("0nn0")])])
HD = f"( {STK('C', 'M')} ` 0 )"
e1 = pf.s("eqeq1d", h0, sub={"C": "1"})
o = pf.s("sylib", [pf.h("M e. NN0"), pf.s("elnn0", "", sub={"A": "M"})])


def _nn(pf):
    mn = pf.h("M e. NN")
    m1 = pf.a("nnm1nn0", [mn])
    s = pf.a("tmreallemstksuc", [m1], sub={"C": "C", "M": "M"})
    npc = pf.a("npcan", [pf.a("nncn", [mn]), ai(pf, pf.s("ax-1cn", ""))])
    s = rwi(pf, s, [npc])
    s = rwi(pf, s, [pf.a("subid", [pf.a("nncn", [mn])])])
    s = rwi(pf, s, [pf.a("tmdeclem0", [pf.h("C e. NN0")])])
    a0 = pf.a("tmdeclemcl", [pf.h("C e. NN0"), pf.a("0nn0")])
    a0 = rwi(pf, a0, [pf.a("tmdeclem0", [pf.h("C e. NN0")])])
    le = pf.a("lem1", [pf.a("nnre", [mn])])
    pr1 = pf.a("tmreallemstkpr", [pf.s("jca", [pf.h("C e. NN0"),
                                               pf.h("M e. NN0")]), m1])
    pr1 = pf.s("mpd", [le, pr1])
    bh = pf.a("tmreallemblkhd", [a0, pr1])
    e = pf.s("eqeq1d", pf.s("oveq1d", s, sub={"C": "0", "F": "NCNth"}),
             sub={"C": "1"})
    return pf.s("bitrd", [pf.s("bitrd", [pf.lift(e1), e]), bh])


def _z(pf):
    mz = pf.h("M = 0")
    zr = ral_at(pf, pf.h(ZER("C", "M")),
                pf.a("uzid", [pf.a("nn0z", [pf.h("M e. NN0")])]))
    zr = rwi(pf, zr, [mz])
    c0 = pf.s("eqtr3d", [pf.a("tmdeclem0", [pf.h("C e. NN0")]), zr])
    n2 = pf.s("sylibr", [c0, pf.s("nne", "", sub={"A": "( NC1st ` C )",
                                                  "B": "0"})])
    x0 = pf.s("fveq2d", mz, sub={"F": f"seq 0 ( {OPS('C', 'M')} , "
                                      "( _I |` NN0 ) )"})
    x0 = pf.s("eqtrd", [x0, ai(pf, pf.s("tmreallemstk0", "", sub={
        "C": "C", "M": "M"}))])
    x0 = pf.s("oveq1d", x0, sub={"C": "0", "F": "NCNth"})
    z0 = pf.a("tmdeclemsupp", [pf.a("0nn0"), pf.a("0nn0"),
                               pf.s("leidd", pf.s("nn0red", pf.a("0nn0")))])
    x0 = pf.s("eqtrd", [x0, z0])
    n1 = pf.s("mtbird", [ai(pf, pf.s("nesymi", pf.s("ax-1ne0", ""))),
                         pf.s("eqeq1d", x0, sub={"C": "1"})])
    return pf.s("2falsed", [pf.s("mtbird", [n1, pf.lift(e1)]), n2])


cases(pf, o, _nn, _z)
thm("tmreallemhd", "Lemma for ~ df-tmreal :  the cell under the head of the "
    "tape of a stack is ` 1 ` exactly when the top entry is not zero.",
    f"( {C} -> ( {HD} = 1 <-> ( NC1st ` C ) =/= 0 ) )", pf)

# The loop of stack programs.

SNZ = "{ z e. NN0 | ( NC1st ` z ) =/= 0 }"
RS = f"( G |` {SNZ} )"


def SWB(x, y, r=RS):
    return (f"( ( {x} e. NN0 /\\ {y} e. NN0 ) /\\ ( {OR(r, x, y)} /\\ "
            f"( NC1st ` {y} ) = 0 ) )")


SWO = "{ <. x , y >. | " + SWB("x", "y") + " }"
SW = "( stkWhile ` G )"

pf = Pf("G e. V")
sv = pf.ctx
pf.ctx = None
h = sbst(pf, "g", "G", "{ <. x , y >. | " + SWB("x", "y", "( g |` " + SNZ
                                                 + " )") + " }", "class")
ex = pf.s("ssexi", [pf.s("xpex", [pf.s("nn0ex", ""), pf.s("nn0ex", "")]),
                    pf.s("opabssxp", "", sub={
                        "A": "NN0", "B": "NN0",
                        "ph": f"( {OR(RS, 'x', 'y')} /\\ ( NC1st ` y ) = 0 )"})])
fm = pf.s("fvmptg", [h, pf.s("df-stkwhile", "")], sub={"x": "g", "D": "_V",
                                                       "R": "_V"})
pf.ctx = sv
pf.s("syl2anc", [pf.a("elex", [pf.h("G e. V")]), ai(pf, ex), fm])
thm("tmreallemsw", "Lemma for ~ tmrealwhile :  the value of ~ df-stkwhile .",
    f"( G e. V -> {SW} = {SWO} )", pf)

pf = Pf("G e. V")
e = pf.s("breqd", pf.a("tmreallemsw", [pf.h("G e. V")]),
         sub={"C": "A", "D": "B"})
sv = pf.ctx
pf.ctx = None
b = pf.s("brab2a", [sub2(pf, "x", "A", "y", "B",
                         f"( {OR(RS, 'x', 'y')} /\\ ( NC1st ` y ) = 0 )"),
                    pf.s("eqid", "", sub={"A": SWO})], sub={"C": "NN0",
                                                            "D": "NN0"})
pf.ctx = sv
pf.s("bitrd", [e, ai(pf, b)])
thm("tmreallemswbr", "Lemma for ~ tmrealwhile :  the relation "
    "` ( stkWhile `` G ) ` written out.",
    f"( G e. V -> ( A {SW} B <-> {SWB('A', 'B')} ) )", pf)

C = "( D TMReal G /\\ C e. NN0 /\\ C G y )"
pf = Pf(C)
cd = pf.a("breldmg", [pf.h("C e. NN0"), ai(pf, pf.s("vex", "", sub={"x": "y"})),
                      pf.h("C G y")], sub={"C": "NN0", "D": "_V"})
fv = pf.a("tmrealfv", [pf.h("D TMReal G"), pf.h("C e. NN0"), cd])
ne = pf.a("nelne2", [pf.a("nn0cn", [fv]), ai(pf, pf.s("0ncn", ""))])
fu = pf.s("simprd", pf.a("fvfundmfvn0", [ne]))
br = pf.a("brres", [ai(pf, pf.s("vex", "", sub={"x": "y"}))],
          sub={"A": "{ C }", "B": "C", "R": "G"})
br = pf.s("mpbird", [pf.s("jca", [pf.a("snidg", [pf.h("C e. NN0")]),
                                  pf.h("C G y")]), br])
v = pf.s("mpd", [br, pf.a("funbrfv", [fu], sub={"A": "C", "B": "y"})])
pf.s("eqtr3d", [pf.a("fvressn", [pf.a("elex", [pf.h("C e. NN0")])],
                     sub={"F": "G"}), v])
thm("tmreallemfvbr", "Lemma for ~ tmrealwhile :  a function carried out by "
    "a machine is single-valued on stacks.",
    f"( {C} -> ( G ` C ) = y )", pf)

C = "( D TMReal G /\\ C e. NN0 /\\ C e. dom G )"
pf = Pf(C)
fv = pf.a("tmrealfv", [pf.h("D TMReal G"), pf.h("C e. NN0"),
                       pf.h("C e. dom G")])
ne = pf.a("nelne2", [pf.a("nn0cn", [fv]), ai(pf, pf.s("0ncn", ""))])
nn = pf.s("neneqd", ne)
o = pf.a("orel2", [nn], sub={"ps": "C G ( G ` C )"})
pf.s("mpd", [ai(pf, pf.s("fvbr0", "", sub={"X": "C", "F": "G"})), o])
thm("tmreallembrfv", "Lemma for ~ tmrealwhile :  a stack in the domain of "
    "a function carried out by a machine is related to its value.",
    f"( {C} -> C G ( G ` C ) )", pf)

pf = Pf("( NC1st ` Y ) = 0")
sv = pf.ctx
pf.ctx = "Y e. dom " + RS
d = pf.s("sylib", [pf.h(pf.ctx), pf.s("eleq2i", pf.s("dmres", "", sub={
    "A": "G", "B": SNZ}), sub={"C": "Y"})])
d = pf.s("simpld", pf.s("sylib", [d, pf.s("elin", "", sub={
    "A": "Y", "B": SNZ, "C": "dom G"})]))
pf.ctx = None
er = pf.s("elrab", sbst(pf, "z", "Y", "( NC1st ` z ) =/= 0"),
          sub={"B": "NN0", "x": "z"})
pf.ctx = "Y e. dom " + RS
d = pf.s("simprd", pf.s("sylib", [d, er]))
pf.ctx = None
d = pf.s("necon2bi", d)
pf.ctx = sv
thm("tmreallemrdm", "Lemma for ~ tmrealwhile :  a stack with top entry "
    "zero is not in the domain of the restriction used in ~ df-stkwhile .",
    f"( ( NC1st ` Y ) = 0 -> -. Y e. dom {RS} )", pf)

C = "D TMReal G"
pf = Pf(f"( {C} /\\ x {RS} y )")
bb = pf.a("brres", [ai(pf, pf.s("vex", "", sub={"x": "y"}))],
          sub={"A": SNZ, "B": "x", "R": "G"})
br = pf.s("mpbid", [pf.h(f"x {RS} y"), bb])
xn = pf.a("elrabi", [pf.s("simpld", br)])
v = pf.a("tmreallemfvbr", [pf.h(C), xn, pf.s("simprd", br)], sub={"C": "x"})
v = pf.s("eqcomd", v)
pf.ctx = C
v = pf.s("alrimiv", pf.s("ex", v), sub={"x": "y"})
v = pf.s("syl", [v, pf.s("mo2icl", "", sub={"x": "y", "A": "( G ` x )",
                                             "ph": f"x {RS} y"})])
v = pf.s("alrimiv", v, sub={"x": "x"})
f6 = pf.s("dffun6", "", sub={"F": RS, "x": "x", "y": "y"})
pf.s("sylibr", [pf.s("jca", [ai(pf, pf.s("relres", "", sub={
    "A": "G", "B": SNZ})), v]), f6])
thm("tmreallemrfun", "Lemma for ~ tmrealwhile :  the restriction used in "
    "~ df-stkwhile of a function carried out by a machine is a function.",
    f"( {C} -> Fun {RS} )", pf)

C = "D TMReal G"
pf = Pf(f"( {C} /\\ ( x {SW} y /\\ x {SW} w ) )")
gv = pf.s("simprd", pf.a("tmrealv", [pf.h(C)]))
b1 = pf.s("mpbid", [pf.h(f"x {SW} y"), pf.a("tmreallemswbr", [gv], sub={
    "A": "x", "B": "y"})])
b2 = pf.s("mpbid", [pf.h(f"x {SW} w"), pf.a("tmreallemswbr", [gv], sub={
    "A": "x", "B": "w"})])
rv = pf.s("jca", [pf.a("resexg", [gv], sub={"B": SNZ}),
                  pf.a("tmreallemrfun", [pf.h(C)])])
h1 = pf.s("jca", [pf.s("simpld", pf.s("simprd", b1)),
                  pf.a("tmreallemrdm", [pf.s("simprd", pf.s("simprd", b1))], sub={"G": "G"})])
h2 = pf.s("jca", [pf.s("simpld", pf.s("simprd", b2)),
                  pf.a("tmreallemrdm", [pf.s("simprd", pf.s("simprd", b2))], sub={"G": "G"})])
e = pf.a("rtrclfunhalt2", [rv, h1, h2])
pf.ctx = C
e = pf.s("alrimivv", pf.s("ex", e), sub={"x": "y", "y": "w"})
sv = pf.ctx
pf.ctx = None
m4 = pf.s("mo4", sbst(pf, "y", "w", f"x {SW} y"), sub={"x": "y", "y": "w"})
pf.ctx = sv
e = pf.s("sylibr", [e, m4])
e = pf.s("alrimiv", e, sub={"x": "x"})
sw = pf.a("tmreallemsw", [pf.s("simprd", pf.a("tmrealv", [pf.h(C)]))])
rl = pf.s("mpbird", [ai(pf, pf.s("relopabiv", pf.s("eqid", "", sub={
    "A": SWO}))), pf.s("releqd", sw)])
pf.s("sylibr", [pf.s("jca", [rl, e]), pf.s("dffun6", "", sub={
    "F": SW, "x": "x", "y": "y"})])
thm("tmreallemswfun", "Lemma for ~ tmrealwhile :  the loop of a function "
    "carried out by a machine is a function.",
    f"( {C} -> Fun {SW} )", pf)


def capp(pf, ref, facts, sub=None):
    """Applies the closed theorem ` ( ( a1 /\\ a2 ) -> c ) ` to closed
    facts, with ` ax-mp ` , ` mp2an ` or ` mp3an ` ."""
    db = pf.db
    ahyps, stmt = db.asserts[ref]
    amap = {h[2][1]: (h[1], h[2][0]) for h in ahyps if h[0] == "f"}
    pat = db.parse("wff", stmt[1:], amap)
    bind = {}
    for v, e in (sub or {}).items():
        bind[v] = db.parse(amap[v][1], norm(e).split(), db.globals)
    ant = pat[1]["ph"]
    n = len(facts)
    ants = ([ant] if n == 1 else
            [ant[1][k] for k in ("ph", "ps", "ch") if k in ant[1]])
    for p_, fn in zip(ants, facts):
        if not db.match(p_, pf.done[fn], bind):
            raise ValueError(f"{ref}: fact {fn} `{pf.fm(fn)}` does not match")
    for v in amap:
        if v not in bind and amap[v][1] == "setvar":
            bind[v] = db.parse("setvar", [v], db.globals)
    inst = " ".join(db.render(db.instantiate(pat, bind)))
    t = pf.s(ref, "", inst)
    rule = {1: "ax-mp", 2: "mp2an", 3: "mp3an"}[n]
    return pf.s(rule, list(facts) + [t])


# The loop machine.  State 0 tests the cell under the head:  on 1 it enters
# the completed machine of D, shifted by one state; on other symbols it
# halts.  The shifted halting state ( H + 1 ) returns to state 0.

HB2 = "( ( 0 ..^ H ) X. ( 0 ..^ B ) )"
HDR = (f"( dom D C_ ( ( 0 ..^ H ) X. NN0 ) /\\ ran D C_ ( {HB2} X. "
       f"{TP} ) )")
MX = f"( z e. ( {HB2} \\ dom D ) |-> <. <. H , ( 2nd ` z ) >. , 0 >. )"
CM = f"( D u. {MX} )"


def WPF(v):
    return f"<. ( ( 1st ` {v} ) - 1 ) , ( 2nd ` {v} ) >."


SHD = "{ p e. ( NN0 X. NN0 ) | " + WPF("p") + " e. dom F }"
WQ = f"( F ` {WPF('q')} )"
SH1 = (f"( q e. {SHD} |-> <. <. ( ( 1st ` ( 1st ` {WQ} ) ) + 1 ) , "
       f"( 2nd ` ( 1st ` {WQ} ) ) >. , ( 2nd ` {WQ} ) >. )")
T0 = "{ <. <. 0 , 1 >. , <. <. 1 , 1 >. , 0 >. >. }"
RETD = "( { ( H + 1 ) } X. ( 0 ..^ B ) )"
RET = f"( z e. {RETD} |-> <. <. 0 , ( 2nd ` z ) >. , 0 >. )"
LP = f"( ( {T0} u. E ) u. {RET} )"
HLP3 = "( D e. TM /\\ H e. NN /\\ B e. ( ZZ>= ` 3 ) )"
HLP = f"( {HLP3} /\\ {HDR} /\\ ( F = {CM} /\\ E = {SH1} /\\ L = {LP} ) )"
TL = TS("L")
LTXT = ("Let ` D ` be a machine with states below ` H ` and symbols below "
        "` B >_ 3 ` , ` F ` its completed machine (see ~ tmcm ), ` E ` the "
        "machine ` F ` with states increased by one, and ` L ` the loop "
        "machine made of a test transition at state 0, ` E ` and the "
        "return transitions from ` ( H + 1 ) ` to state 0.  ")


def sets(pf):
    """Proves ` ( ctx -> ( OUT e. _V /\\ ( NN0 X. NN0 ) e. _V ) ) ` ."""
    sv = pf.ctx
    pf.ctx = None
    nn = pf.s("xpex", [pf.s("nn0ex", ""), pf.s("nn0ex", "")])
    ou = pf.s("xpex", [nn, pf.s("tpex", "", sub={"A": "-u 1", "B": "0",
                                                 "C": "1"})])
    r = pf.s("pm3.2i", [ou, nn])
    pf.ctx = sv
    return pf.s("a1i", r, f"( {sv} -> {pf.fm(r)} )") if sv else r


def tmfin(pf, d):
    sv = pf.ctx
    pf.ctx = None
    r = pf.s("simprbi", pf.s("eltm", "", sub={"D": d}))
    pf.ctx = sv
    return pf.s("syl", [pf.h(f"{d} e. TM"), r])


def hcm(pf):
    return pf.s("3jca", [pf.s("jca", [pf.h("D e. TM"), pf.h("H e. NN")]),
                         pf.h(HDR), pf.h(f"F = {CM}")])


def ftm(pf):
    return pf.a("tmcm", [hcm(pf)])


def hsh(pf):
    return pf.s("3jca", [ftm(pf), pf.a("1nn0"), pf.h(f"E = {SH1}")])


C = "( H e. NN0 /\\ B e. NN0 )"
pf = Pf(f"( {C} /\\ z e. {RETD} )")
z2 = pf.a("xp2nd", [pf.h(f"z e. {RETD}")])
v = pf.a("opelxpi", [pf.a("0nn0"), pf.a("elfzonn0", [z2])])
sv = pf.ctx
pf.ctx = None
t0 = pf.s("tpid2", pf.s("c0ex", ""), sub={"A": "-u 1", "C": "1"})
pf.ctx = sv
v = pf.a("opelxpi", [v, ai(pf, t0)])
pf.ctx = C
fm = pf.s("fmptd", [v, pf.s("eqid", "", sub={"A": RET})])
s1 = pf.s("snssd", pf.a("peano2nn0", [pf.h("H e. NN0")]), sub={"B": "NN0"})
s2 = pf.a("fzossnn0", [pf.a("0nn0")], sub={"N": "B"})
s3 = pf.a("xpss12", [s1, s2])
pm = pf.a("elpm2r", [sets(pf), pf.s("jca", [fm, s3])])
xf = pf.a("xpfi", [pf.a("snfi", sub={"A": "( H + 1 )"}),
                   pf.a("fzofi", sub={"M": "0", "N": "B"})])
fi = pf.a("mptfi", [xf], sub={"x": "z",
                              "B": "<. <. 0 , ( 2nd ` z ) >. , 0 >."})
pf.s("sylanbrc", [pm, fi, pf.s("eltm", "", sub={"D": RET})])
thm("tmloopret", "The return transitions of the loop machine:  from state "
    "` ( H + 1 ) ` back to state 0 for every symbol below ` B ` , writing the "
    "scanned symbol and not moving, form a machine.",
    f"( {C} -> {RET} e. TM )", pf)

# Domain facts.
pf = Pf(HLP)
ds = pf.a("tmshdmss", [hsh(pf)])
pf.ctx = f"( {HLP} /\\ <. 0 , S >. e. dom E )"
z = pf.a("opelxp1", [pf.s("sseldd", [pf.lift(ds), pf.h("<. 0 , S >. e. dom E")])])
z = pf.s("eleqtrrd", [z, ai(pf, pf.s("nnuz", ""))])
nz = ai(pf, pf.s("0nnn", ""))
pf.ctx = HLP
pf.s("pm2.65da", [z, nz])
thm("tmloopdme0", LTXT + "The shifted machine ` E ` has no transition at "
    "state 0.", f"( {HLP} -> -. <. 0 , S >. e. dom E )", pf)

pf = Pf(f"( {HLP} /\\ S e. NN0 )")
hn = pf.a("nnnn0", [pf.h("H e. NN")])
e = pf.a("tmshdmel2", [hsh(pf), pf.s("jca", [hn, pf.h("S e. NN0")])],
         sub={"Q": "H", "S": "S"})
pf.ctx = f"( ( {HLP} /\\ S e. NN0 ) /\\ <. ( H + 1 ) , S >. e. dom E )"
f = pf.s("mpbid", [pf.h("<. ( H + 1 ) , S >. e. dom E"), pf.lift(e)])
f = pf.a("opelxp1", [pf.s("sseldd", [pf.a("tmcmdmss", [hcm(pf)]), f])])
nf = ai(pf, pf.s("fzonel", "", sub={"A": "0", "B": "H"}))
pf.ctx = f"( {HLP} /\\ S e. NN0 )"
pf.s("pm2.65da", [f, nf])
thm("tmloopdmeh", LTXT + "The shifted machine ` E ` has no transition at "
    "state ` ( H + 1 ) ` .",
    f"( ( {HLP} /\\ S e. NN0 ) -> -. <. ( H + 1 ) , S >. e. dom E )", pf)

OP01 = "<. 0 , 1 >."
OUT1 = "<. <. 1 , 1 >. , 0 >."
VZ = "<. <. 0 , ( 2nd ` z ) >. , 0 >."
pf = Pf()
r = pf.s("rgen", pf.s("a1i", pf.s("opex", "", sub={
    "A": "<. 0 , ( 2nd ` z ) >.", "B": "0"}), f"( z e. {RETD} -> {VZ} e. _V )"),
    sub={"x": "z"})
pf.s("ax-mp", [r, pf.s("dmmptg", "", sub={"x": "z", "A": RETD, "B": VZ,
                                           "V": "_V"})])
thm("tmloopdmret", "The domain of the return transitions of the loop "
    "machine.", f"dom {RET} = {RETD}", pf)

DL = f"( ( {{ {OP01} }} u. dom E ) u. {RETD} )"
pf = Pf(HLP)
d0 = pf.s("dmeqd", pf.h(f"L = {LP}"))
d1 = ai(pf, pf.s("dmun", "", sub={"A": f"( {T0} u. E )", "B": RET}))
d2 = ai(pf, pf.s("dmun", "", sub={"A": T0, "B": "E"}))
d3 = ai(pf, pf.s("ax-mp", [pf.s("opex", "", sub={"A": "<. 1 , 1 >.", "B": "0"}),
                       pf.s("dmsnopg", "", sub={"A": OP01, "B": OUT1,
                                                "V": "_V"})]))
d4 = ai(pf, pf.s("tmloopdmret", "", sub={"B": "B", "H": "H"}))
u = pf.s("uneq12d", [pf.s("eqtrd", [d2, pf.s("uneq1d", d3, sub={
    "C": "dom E"})]), d4])
pf.s("eqtrd", [pf.s("eqtrd", [d0, d1]), u])
thm("tmloopdm", LTXT + "The domain of ` L ` .",
    f"( {HLP} -> dom L = {DL} )", pf)

pf = Pf()
a = capp(pf, "opelxpi", [pf.s("0nn0", ""), pf.s("1nn0", "")])
b = capp(pf, "opelxpi", [capp(pf, "opelxpi", [pf.s("1nn0", ""),
                                              pf.s("1nn0", "")]),
                         pf.s("tpid2", pf.s("c0ex", ""), sub={"A": "-u 1",
                                                              "C": "1"})])
pf.s("tmsn", [a, b])
thm("tmlooptst", "The test transition of the loop machine:  at state 0 on "
    "the symbol 1, go to state 1 writing 1 and not moving.",
    f"{T0} e. TM", pf)

pf = Pf(HLP)
hn0 = pf.a("nnnn0", [pf.h("H e. NN")])
bn0 = pf.a("eluznn0", [pf.a("3nn0"), pf.h("B e. ( ZZ>= ` 3 )")])
etm = pf.a("tmshtm", [hsh(pf)])
# Disjointness of the test transition and E.
dT = ai(pf, pf.s("ax-mp", [pf.s("opex", "", sub={"A": "<. 1 , 1 >.",
                                                 "B": "0"}),
                           pf.s("dmsnopg", "", sub={"A": OP01, "B": OUT1,
                                                    "V": "_V"})]))
n0 = pf.a("tmloopdme0", [pf.h(HLP)], sub={"S": "1"})
dj = pf.s("sylibr", [n0, pf.s("disjsn", "", sub={"A": "dom E",
                                                 "B": OP01})])
dj = pf.s("eqtrd", [pf.s("eqtrd", [pf.s("ineq1d", dT, sub={"C": "dom E"}),
                                   ai(pf, pf.s("incom", "", sub={
                                       "A": f"{{ {OP01} }}", "B": "dom E"}))]),
                    dj])
u1 = pf.a("tmun", [ai(pf, pf.s("tmlooptst", "")), etm, dj])
rtm = pf.a("tmloopret", [hn0, bn0])
# Disjointness with the return transitions.
pf.ctx = f"( {HLP} /\\ x e. {RETD} )"
xr = pf.h(f"x e. {RETD}")
x1 = pf.a("elsni", [pf.a("xp1st", [xr])])
x2 = pf.a("elfzonn0", [pf.a("xp2nd", [xr])])
xe = pf.a("1st2nd2", [xr])
xe = pf.s("eqtrd", [xe, pf.s("opeq1d", x1, sub={"C": "( 2nd ` x )"})])
ne = pf.a("tmloopdmeh", [pf.h(HLP), x2], sub={"S": "( 2nd ` x )"})
ne = rwi(pf, ne, [pf.s("eqcomd", xe)])
sv = pf.ctx
pf.ctx = f"( {sv} /\\ x e. {{ {OP01} }} )"
f0 = pf.s("fveq2d", pf.a("elsni", [pf.h(f"x e. {{ {OP01} }}")]),
          sub={"F": "1st"})
f0 = pf.s("eqtrd", [f0, ai(pf, pf.s("op1st", [pf.s("c0ex", ""),
                                               pf.s("1ex", "")]))])
f0 = pf.s("eqtr3d", [pf.lift(x1), f0])
nz = pf.a("nnne0", [pf.a("peano2nn", [pf.h("H e. NN")])])
pf.ctx = sv
nzz = pf.s("neneqd", nz)
pf.ctx = sv
n1 = pf.s("pm2.65da", [f0, nzz])
nn = pf.s("sylibr", [pf.s("jca", [n1, ne]), pf.s("ioran", "", sub={
    "ph": f"x e. {{ {OP01} }}", "ps": "x e. dom E"})])
nn = pf.s("mtbird", [nn, ai(pf, pf.s("elun", "", sub={
    "A": "x", "B": f"{{ {OP01} }}", "C": "dom E"}))])
pf.ctx = HLP
al = pf.s("ralrimiva", nn)
UE = f"( {{ {OP01} }} u. dom E )"
dj2 = pf.s("sylibr", [al, pf.s("disj", "", sub={"A": RETD, "B": UE,
                                                "x": "x"})])
e1 = pf.s("eqtrd", [ai(pf, pf.s("dmun", "", sub={"A": T0, "B": "E"})),
                    pf.s("uneq1d", dT, sub={"C": "dom E"})])
e2 = ai(pf, pf.s("tmloopdmret", "", sub={"B": "B", "H": "H"}))
e3 = pf.s("ineq12d", [e1, e2])
e4 = ai(pf, pf.s("incom", "", sub={"A": UE, "B": RETD}))
dj2 = pf.s("eqtrd", [pf.s("eqtrd", [e3, e4]), dj2])
u2 = pf.a("tmun", [u1, rtm, dj2])
pf.s("eqeltrd", [pf.h(f"L = {LP}"), u2])
thm("tmlooptm", LTXT + "Then ` L ` is a machine.",
    f"( {HLP} -> L e. TM )", pf)

pf = Pf(HLP)
lp = pf.h(f"L = {LP}")
s1 = pf.s("sseqtrrd", [pf.s("sstrd", [
    ai(pf, pf.s("ssun1", "", sub={"A": T0, "B": "E"})),
    ai(pf, pf.s("ssun1", "", sub={"A": f"( {T0} u. E )", "B": RET}))]), lp])
s2 = pf.s("sseqtrrd", [pf.s("sstrd", [
    ai(pf, pf.s("ssun2", "", sub={"A": "E", "B": T0})),
    ai(pf, pf.s("ssun1", "", sub={"A": f"( {T0} u. E )", "B": RET}))]), lp])
s3 = pf.s("sseqtrrd", [ai(pf, pf.s("ssun2", "", sub={
    "A": RET, "B": f"( {T0} u. E )"})), lp])
pf.s("3jca", [s1, s2, s3])
thm("tmloopss", LTXT + "The parts of ` L ` .",
    f"( {HLP} -> ( {T0} C_ L /\\ E C_ L /\\ {RET} C_ L ) )", pf)


def lss(pf, k):
    return pf.s({"t": "simp1d", "e": "simp2d", "r": "simp3d"}[k],
                pf.a("tmloopss", [pf.h(HLP)]))


def ltm(pf):
    return pf.a("tmlooptm", [pf.h(HLP)])


C = f"( {HLP} /\\ T e. ( NN0 ^m ZZ ) /\\ ( T ` 0 ) = 1 )"
pf = Pf(C)
lt = ltm(pf)
fu = pf.a("tmfun", [lt])
opx = pf.s("opex", "", sub={"A": "0", "B": "1"})
sn = pf.s("snid", opx)
dt = pf.s("ax-mp", [pf.s("opex", "", sub={"A": "<. 1 , 1 >.", "B": "0"}),
                    pf.s("dmsnopg", "", sub={"A": OP01, "B": OUT1,
                                             "V": "_V"})])
k0 = ai(pf, pf.s("mpbir", [sn, pf.s("eleq2i", dt, sub={"C": OP01})]))
kl = pf.s("sseldd", [pf.a("dmss", [lss(pf, "t")]), k0])
fv = pf.a("funssfv", [fu, lss(pf, "t"), k0])
fv = pf.s("eqtrd", [fv, ai(pf, pf.s("fvsn", [opx, pf.s(
    "opex", "", sub={"A": "<. 1 , 1 >.", "B": "0"})]))])
t1 = pf.s("eqcomd", pf.h("( T ` 0 ) = 1"))
kl = rwi(pf, kl, [t1])
ke = pf.s("opeq2d", pf.h("( T ` 0 ) = 1"), sub={"C": "0"})
fv = pf.s("eqtrd", [pf.s("fveq2d", ke, sub={"F": "L"}), fv])
st = pf.a("tmstepbr", [pf.s("3jca", [pf.a("elex", [lt]), pf.a("0nn0"),
                                     pf.h("T e. ( NN0 ^m ZZ )")]),
                       pf.s("3jca", [pf.a("1nn0"), pf.a("1nn0"),
                                     ai(pf, pf.s("0z", ""))]),
                       pf.s("jca", [kl, fv])], sub={"V": "_V"})
ti = pf.a("tmtapeid", [pf.h("T e. ( NN0 ^m ZZ )")])
ti = rwi(pf, ti, [pf.h("( T ` 0 ) = 1")])
rwi(pf, st, [ti])
thm("tmlooptstep", LTXT + "On a tape with ` 1 ` under the head, ` L ` steps "
    "from state 0 to state 1.",
    f"( {C} -> <. 0 , T >. {TL} <. 1 , T >. )", pf)

BT = "( ( 0 ..^ B ) ^m ZZ )"
C = f"( {HLP} /\\ U e. {BT} )"
pf = Pf(C)
lt = ltm(pf)
hn0 = pf.a("nnnn0", [pf.h("H e. NN")])
h1 = pf.a("peano2nn0", [hn0])
uf = pf.a("elmapi", [pf.h(f"U e. {BT}")])
u0 = pf.s("ffvelcdmd", [uf, ai(pf, pf.s("0z", ""))])
u0n = pf.a("elfzonn0", [u0])
K = "<. ( H + 1 ) , ( U ` 0 ) >."
kr = pf.a("opelxpi", [pf.a("snidg", [h1], sub={"V": "NN0"}), u0])
dret = ai(pf, pf.s("tmloopdmret", "", sub={"B": "B", "H": "H"}))
kdr = pf.s("eleqtrrd", [kr, dret])
kl = pf.s("sseldd", [pf.a("dmss", [lss(pf, "r")]), kdr])
fv = pf.a("funssfv", [pf.a("tmfun", [lt]), lss(pf, "r"), kdr])
sv = pf.ctx
pf.ctx = None
VZK = "<. <. 0 , ( 2nd ` K ) >. , 0 >.".replace("K", K)
fm = pf.s("fvmptg", [sbst(pf, "z", K, VZ, "class"),
                     pf.s("eqid", "", sub={"A": RET})],
          sub={"x": "z", "D": RETD, "R": "_V"})
pf.ctx = sv
fm = pf.s("syl2anc", [kr, ai(pf, pf.s("opex", "", sub={
    "A": f"<. 0 , ( 2nd ` {K} ) >.", "B": "0"})), fm])
o2 = pf.a("op2ndg", [h1, u0n])
fm = rwi(pf, fm, [o2])
fv = pf.s("eqtrd", [fv, fm])
ms = pf.a("mapss", [pf.a("nn0ex"), pf.a("fzossnn0", [pf.a("0nn0")],
                                        sub={"N": "B"})], sub={"C": "ZZ"})
un = pf.s("sseldd", [ms, pf.h(f"U e. {BT}")])
st = pf.a("tmstepbr", [pf.s("3jca", [pf.a("elex", [lt]), h1, un]),
                       pf.s("3jca", [pf.a("0nn0"), u0n,
                                     ai(pf, pf.s("0z", ""))]),
                       pf.s("jca", [kl, fv])], sub={"V": "_V"})
rwi(pf, st, [pf.a("tmtapeid", [un])])
thm("tmloopretstep", LTXT + "From the state ` ( H + 1 ) ` on a tape with "
    "symbols below ` B ` , ` L ` returns to state 0.",
    f"( {C} -> <. ( H + 1 ) , U >. {TL} <. 0 , U >. )", pf)

C = f"( {HLP} /\\ T e. ( NN0 ^m ZZ ) /\\ ( T ` 0 ) =/= 1 )"
pf = Pf(C)
lt = ltm(pf)
K0 = "<. 0 , ( T ` 0 ) >."
dm = pf.a("tmloopdm", [pf.h(HLP)])
# Not the test key.
sv = pf.ctx
pf.ctx = f"( {sv} /\\ {K0} e. {{ {OP01} }} )"
e = pf.s("fveq2d", pf.a("elsni", [pf.h(f"{K0} e. {{ {OP01} }}")]),
         sub={"F": "2nd"})
e = pf.s("eqtr3d", [ai(pf, pf.s("op2nd", [pf.s("c0ex", ""), pf.s(
    "fvex", "", sub={"F": "T", "A": "0"})])), e])
e = pf.s("eqtrd", [e, ai(pf, pf.s("op2nd", [pf.s("c0ex", ""),
                                             pf.s("1ex", "")]))])
ne = pf.s("neneqd", pf.h("( T ` 0 ) =/= 1"))
pf.ctx = sv
n1 = pf.s("pm2.65da", [e, ne])
n2 = pf.a("tmloopdme0", [pf.h(HLP)], sub={"S": "( T ` 0 )"})
pf.ctx = f"( {sv} /\\ {K0} e. {RETD} )"
e = pf.a("elsni", [pf.a("opelxp1", [pf.h(f"{K0} e. {RETD}")])])
nz = pf.s("neneqd", pf.s("necomd", pf.a("nnne0", [pf.a("peano2nn", [
    pf.h("H e. NN")])])))
pf.ctx = sv
n3 = pf.s("pm2.65da", [e, nz])
UE = f"( {{ {OP01} }} u. dom E )"
o1 = pf.s("mtbird", [pf.s("sylibr", [pf.s("jca", [n1, n2]), pf.s(
    "ioran", "", sub={"ph": f"{K0} e. {{ {OP01} }}", "ps": f"{K0} e. dom E"})]),
    ai(pf, pf.s("elun", "", sub={"A": K0, "B": f"{{ {OP01} }}",
                                 "C": "dom E"}))])
o2 = pf.s("mtbird", [pf.s("sylibr", [pf.s("jca", [o1, n3]), pf.s(
    "ioran", "", sub={"ph": f"{K0} e. {UE}", "ps": f"{K0} e. {RETD}"})]),
    ai(pf, pf.s("elun", "", sub={"A": K0, "B": UE, "C": RETD}))])
o2 = pf.s("mtbird", [o2, pf.s("eleq2d", dm, sub={"C": K0})])
de = pf.a("tmstepdmel", [pf.a("elex", [lt]), pf.a("0nn0"),
                         pf.h("T e. ( NN0 ^m ZZ )")], sub={"V": "_V"})
pf.s("mtbird", [o2, de])
thm("tmloophalt", LTXT + "On a tape without ` 1 ` under the head, ` L ` "
    "halts at state 0.",
    f"( {C} -> -. <. 0 , T >. e. dom {TL} )", pf)

C = (f"( {HLP} /\\ ( Q e. NN0 /\\ T e. ( NN0 ^m ZZ ) ) /\\ ( R e. NN0 /\\ "
     f"U e. ( NN0 ^m ZZ ) ) )")
RF = REACH("F", "<. Q , T >.", "<. R , U >.")
pf = Pf(f"( {C} /\\ {RF} )")
sr = pf.a("tmshreach", [hsh(pf), pf.h("( Q e. NN0 /\\ T e. ( NN0 ^m ZZ ) )"),
                        pf.h("( R e. NN0 /\\ U e. ( NN0 ^m ZZ ) )")])
re = pf.s("mpbid", [pf.h(RF), sr])
pf.a("tmreachss", [pf.s("jca", [ltm(pf), lss(pf, "e")]), re])
pf.ctx = C
pf.s("ex", pf.steps[-1][0])
thm("tmloopsh", LTXT + "A run of ` F ` gives a run of ` L ` with the states "
    "increased by one.",
    f"( {C} -> ( {RF} -> "
    f"{REACH('L', '<. ( Q + 1 ) , T >.', '<. ( R + 1 ) , U >.')} ) )", pf)

# One round of the loop.

HX = f"( X e. NN0 /\\ K e. NN0 /\\ {ZER('X', 'K')} )"
C = (f"( ( D TMReal G /\\ {HLP} ) /\\ {HX} /\\ ( X e. dom G /\\ "
     "( NC1st ` X ) =/= 0 ) )")
GX = "( G ` X )"
RND = (f"E. k e. NN0 ( {ZER(GX, 'k')} /\\ "
       f"{REACH('L', X0('X', 'K'), X0(GX, 'k'))} )")
pf = Pf(C)
bz = pf.h("B e. ( ZZ>= ` 3 )")
T = STK("X", "K")
tb = pf.a("tmreallemstkk", [pf.h("X e. NN0"), pf.h("K e. NN0"), bz])
tn = pf.a("tmreallemstknn0", [pf.h("X e. NN0"), pf.h("K e. NN0")])
hd = pf.a("tmreallemhd", [pf.h(HX)], sub={"C": "X", "M": "K"})
hd = pf.s("mpbird", [pf.h("( NC1st ` X ) =/= 0"), hd])
ts = pf.a("tmlooptstep", [pf.h(HLP), tn, hd])
dD = pf.a("tmrealdef", [pf.h("D TMReal G"), pf.h(HX), pf.h("X e. dom G")],
          sub={"C": "X", "M": "K"})
gx = pf.a("tmrealfv", [pf.h("D TMReal G"), pf.h("X e. NN0"),
                       pf.h("X e. dom G")], sub={"C": "X"})


def body(pf):
    U = STK(GX, "l")
    Y = f"<. j , {U} >."
    ch = pf.a("tmcmhalt", [hcm(pf), pf.s("3jca", [
        pf.lift(tb), pf.h(REACH("D", X0("X", "K"), Y)),
        pf.h(f"-. {Y} e. dom {TD}")])])
    rf = pf.s("simpld", ch)
    o2 = pf.a("op2ndg", [pf.h("j e. NN0"), pf.a("ovex", sub={
        "A": GX, "B": "l", "F": "TMStk"})])
    rf = rwi(pf, rf, [o2])
    hn0 = pf.a("nnnn0", [pf.h("H e. NN")])
    un = pf.a("tmreallemstknn0", [pf.lift(gx), pf.h("l e. NN0")])
    sh = pf.a("tmloopsh", [pf.h(HLP), pf.s("jca", [pf.a("0nn0"),
                                                    pf.lift(tn)]),
                           pf.s("jca", [hn0, un])],
              sub={"Q": "0", "T": T, "R": "H", "U": U})
    rl = pf.s("mpd", [rf, sh])
    rl = rwi(pf, rl, [ai(pf, pf.s("0p1e1", ""))])
    ub = pf.a("tmreallemstkk", [pf.lift(gx), pf.h("l e. NN0"), pf.lift(bz)])
    rt = pf.a("tmloopretstep", [pf.h(HLP), ub])
    r = pf.a("tmreachtr", [pf.a("tmreach1", [pf.lift(ts)]), rl])
    r = pf.a("tmreachstep", [r, rt])
    P = f"( {ZER(GX, 'k')} /\\ {REACH('L', X0('X', 'K'), X0(GX, 'k'))} )"
    sv = pf.ctx
    pf.ctx = None
    ev = pf.s("rspcev", sbst(pf, "k", "l", P), sub={"B": "NN0", "x": "k"})
    pf.ctx = sv
    return pf.s("syl2anc", [pf.h("l e. NN0"), pf.s("jca", [
        pf.h(ZER(GX, "l")), r]), ev])


rex2el(pf, dD, "j", "l", body)
thm("tmloopround", LTXT + "If ` D ` carries out ` G ` and the top entry of "
    "a stack ` X ` in the domain of ` G ` is not zero, then ` L ` started at "
    "state 0 on a tape representing ` X ` reaches state 0 on a tape "
    "representing ` ( G `` X ) ` .", f"( {C} -> {RND} )", pf)


def rex1el(pf, fact, a, body):
    """From ` ( ctx -> E. x e. A P ) ` eliminates with the new variable a:
    body gets ` ( ( ctx /\\ a e. A ) /\\ P(a) ) ` ."""
    fact = pf.lift(fact)
    t = pf.done[fact][1]["ps"]
    x = pf.db.varOf[t[1]["x"][0]]
    A = " ".join(pf.db.render(t[1]["A"]))
    P = " ".join(pf.db.render(t[1]["ph"]))
    sv = pf.ctx
    if a == x:
        f2, Pa = fact, P
    else:
        pf.ctx = None
        h = sbst(pf, x, a, P)
        Pa = " ".join(pf.db.render(pf.done[h][1]["ps"][1]["ps"]))
        cb = pf.s("cbvrexvw", h, sub={"x": x, "y": a, "A": A})
        pf.ctx = sv
        f2 = pf.s("sylib", [fact, cb])
    c1 = f"( {sv} /\\ {a} e. {A} )"
    pf.ctx = f"( {c1} /\\ {Pa} )"
    g = body(pf)
    pf.ctx = c1
    g = pf.s("ex", g)
    pf.ctx = sv
    r = pf.s("rexlimdva", g)
    return pf.s("mpd", [f2, r])


def elrab_(pf, x, val, B, P):
    """` ( val e. { x e. B | P } <-> ( val e. B /\\ P(val) ) ) ` ."""
    sv = pf.ctx
    pf.ctx = None
    r = pf.s("elrab", sbst(pf, x, val, P), sub={"B": B, "x": x})
    pf.ctx = sv
    return r


# The defined case of the loop.

HC = f"( C e. NN0 /\\ M e. NN0 /\\ {ZER('C', 'M')} )"
HDG = f"( D TMReal G /\\ {HLP} )"
PINV = (f"E. k e. NN0 ( {ZER('x', 'k')} /\\ "
        f"{REACH('L', X0('C', 'M'), X0('x', 'k'))} )")
PS = "{ x e. NN0 | " + PINV + " }"


def pinv(v):
    return tokrep(PINV, {"x": v})


C = f"( {HDG} /\\ {HC} /\\ C e. dom {SW} )"
pf = Pf(C)
gv = pf.s("simprd", pf.a("tmrealv", [pf.h("D TMReal G")]))
ed = pf.a("eldmg", [pf.a("elex", [pf.h("C e. NN0")])], sub={"B": SW,
                                                               "y": "y"})
ed = pf.s("mpbid", [pf.h(f"C e. dom {SW}"), ed])


def body(pf):
    b = pf.s("mpbid", [pf.h(f"C {SW} y"), pf.a("tmreallemswbr", [pf.lift(gv)],
                                                 sub={"A": "C", "B": "y"})])
    yn = pf.s("simprd", pf.s("simpld", b))
    ory = pf.s("simpld", pf.s("simprd", b))
    y0 = pf.s("simprd", pf.s("simprd", b))
    val = pf.a("funbrfv", [pf.a("tmreallemswfun", [pf.h("D TMReal G")])],
               sub={"A": "C", "B": "y"})
    val = pf.s("mpd", [pf.h(f"C {SW} y"), val])
    # Closure of the invariant.
    sv = pf.ctx
    pf.ctx = f"( ( {sv} /\\ a e. {PS} ) /\\ a {RS} b )"
    ap = pf.s("sylib", [pf.h(f"a e. {PS}"), elrab_(pf, "x", "a", "NN0",
                                                   PINV)])
    an = pf.s("simpld", ap)
    bb = pf.a("brres", [ai(pf, pf.s("vex", "", sub={"x": "b"}))],
              sub={"A": SNZ, "B": "a", "R": "G"})
    br = pf.s("mpbid", [pf.h(f"a {RS} b"), bb])
    a1 = pf.s("simprd", pf.s("sylib", [pf.s("simpld", br), elrab_(
        pf, "z", "a", "NN0", "( NC1st ` z ) =/= 0")]))
    ad = pf.a("breldmg", [an, ai(pf, pf.s("vex", "", sub={"x": "b"})),
                          pf.s("simprd", br)], sub={"C": "NN0", "D": "_V"})
    fb = pf.a("tmreallemfvbr", [pf.h("D TMReal G"), an, pf.s("simprd", br)],
              sub={"C": "a", "y": "b"})
    fa = pf.a("tmrealfv", [pf.h("D TMReal G"), an, ad], sub={"C": "a"})

    def b1(pf):
        rd = pf.a("tmloopround", [pf.h(HDG), pf.s("3jca", [
            pf.lift(an), pf.h("j e. NN0"), pf.h(ZER("a", "j"))]),
            pf.s("jca", [pf.lift(ad), pf.lift(a1)])],
            sub={"X": "a", "K": "j"})

        def b2(pf):
            r = pf.a("tmreachtr", [pf.h(REACH("L", X0("C", "M"),
                                              X0("a", "j"))),
                                   pf.h(REACH("L", X0("a", "j"),
                                              X0("( G ` a )", "l")))])
            P = f"( {ZER('( G ` a )', 'k')} /\\ " \
                f"{REACH('L', X0('C', 'M'), X0('( G ` a )', 'k'))} )"
            sv2 = pf.ctx
            pf.ctx = None
            ev = pf.s("rspcev", sbst(pf, "k", "l", P),
                      sub={"B": "NN0", "x": "k"})
            pf.ctx = sv2
            ex_ = pf.s("syl2anc", [pf.h("l e. NN0"), pf.s("jca", [
                pf.h(ZER("( G ` a )", "l")), r]), ev])
            el = pf.s("sylibr", [pf.s("jca", [pf.lift(fa), ex_]),
                                 elrab_(pf, "x", "( G ` a )", "NN0", PINV)])
            return rwi(pf, el, [pf.lift(fb)])
        return rex1el(pf, rd, "l", b2)
    cl = rex1el(pf, pf.s("simprd", ap), "j", b1)
    pf.ctx = f"( {sv} /\\ a e. {PS} )"
    cl = pf.s("alrimiv", pf.s("ex", cl), sub={"x": "b"})
    pf.ctx = sv
    cl = pf.s("ralrimiva", cl)
    # The start is in the invariant.
    P = (f"( {ZER('C', 'k')} /\\ "
         f"{REACH('L', X0('C', 'M'), X0('C', 'k'))} )")
    sv2 = pf.ctx
    pf.ctx = None
    ev = pf.s("rspcev", sbst(pf, "k", "M", P), sub={"B": "NN0", "x": "k"})
    pf.ctx = sv2
    st = pf.s("syl2anc", [pf.h("M e. NN0"), pf.s("jca", [
        pf.h(ZER("C", "M")), ai(pf, pf.s("tmreachrefl", "", sub={
            "X": X0("C", "M"), "D": "L"}))]), ev])
    cp = pf.s("sylibr", [pf.s("jca", [pf.h("C e. NN0"), st]),
                         elrab_(pf, "x", "C", "NN0", PINV)])
    rv = pf.s("jca", [pf.a("resexg", [pf.lift(gv)], sub={"B": SNZ}),
                      ai(pf, pf.s("relres", "", sub={"A": "G", "B": SNZ}))])
    yp = pf.a("rtrclorinv", [rv, cl, pf.s("jca", [cp, ory])],
              sub={"x": "a", "y": "b"})
    yp = pf.s("simprd", pf.s("sylib", [yp, elrab_(pf, "x", "y", "NN0",
                                                  PINV)]))

    def b3(pf):
        yt = pf.a("tmreallemstknn0", [pf.lift(yn), pf.h("l e. NN0")])
        hd = pf.a("tmreallemhd", [pf.s("3jca", [pf.lift(yn), pf.h("l e. NN0"),
                                                pf.h(ZER("y", "l"))])],
                  sub={"C": "y", "M": "l"})
        nz = pf.s("sylibr", [pf.lift(y0), pf.s("nne", "", sub={
            "A": "( NC1st ` y )", "B": "0"})])
        nh = pf.s("neqned", pf.s("mtbird", [nz, hd]))
        hl = pf.a("tmloophalt", [pf.h(HLP), yt, nh], sub={"T": STK("y", "l")})
        inst = pf.s("3jca", [pf.h(ZER("y", "l")),
                             pf.h(REACH("L", X0("C", "M"), X0("y", "l"))),
                             hl])
        inst = rwi(pf, inst, [pf.s("eqcomd", pf.lift(val))])
        body_ = norm(DEFB("L", SW, "C", "M"))
        t = pf.parse(body_)
        P = " ".join(pf.db.render(t[1]["ph"][1]["ph"]))
        sv3 = pf.ctx
        pf.ctx = None
        h1 = sbst(pf, "q", "0", P)
        Pq = " ".join(pf.db.render(pf.done[h1][1]["ps"][1]["ps"]))
        h2 = sbst(pf, "k", "l", Pq)
        ev = pf.s("rspc2ev", [h1, h2], sub={"C": "NN0", "D": "NN0",
                                            "x": "q", "y": "k"})
        pf.ctx = sv3
        return pf.s("syl3anc", [pf.a("0nn0"), pf.h("l e. NN0"), inst, ev])
    return rex1el(pf, yp, "l", b3)


pf.s("mpd", [ed, exel(pf, "y", f"C {SW} y", body)])
thm("tmloopdef", LTXT + "If ` D ` carries out ` G ` , then ` L ` started on "
    "a tape representing a stack ` C ` in the domain of "
    "` ( stkWhile `` G ) ` halts on a tape representing its value.",
    f"( {C} -> {DEFB('L', SW, 'C', 'M')} )", pf)

# The undefined case of the loop:  an invariant of the runs.

HBT = f"( ( 0 ..^ H ) X. {BT} )"


def INR(a, b, v, u):
    return (f"( {REACH('D', X0(a, b), v)} /\\ ( ( {v} e. {HBT} /\\ {u} = "
            f"<. ( ( 1st ` {v} ) + 1 ) , ( 2nd ` {v} ) >. ) \\/ ( -. {v} e. "
            f"dom {TD} /\\ {u} = <. ( H + 1 ) , ( 2nd ` {v} ) >. ) ) )")


def QB(a, b, u):
    return (f"( ( ( {a} e. NN0 /\\ {b} e. NN0 /\\ {ZER(a, b)} ) /\\ "
            f"{OR(RS, 'C', a)} ) /\\ ( {u} = {X0(a, b)} \\/ ( ( NC1st ` {a} ) "
            f"=/= 0 /\\ E. v {INR(a, b, 'v', u)} ) ) )")


def QQ(u):
    return f"E. a E. b {QB('a', 'b', u)}"


def ex1el(pf, fact, a, body):
    """From ` ( ctx -> E. x P ) ` eliminates with the new variable a:
    body gets ` ( ctx /\\ P(a) ) ` ."""
    fact = pf.lift(fact)
    t = pf.done[fact][1]["ps"]
    x = pf.db.varOf[t[1]["x"][0]]
    P = " ".join(pf.db.render(t[1]["ph"]))
    sv = pf.ctx
    pf.ctx = None
    h = sbst(pf, x, a, P)
    Pa = " ".join(pf.db.render(pf.done[h][1]["ps"][1]["ps"]))
    cb = pf.s("cbvexvw", h, sub={"x": x, "y": a})
    pf.ctx = sv
    f2 = pf.s("sylib", [fact, cb])
    pf.ctx = f"( {sv} /\\ {Pa} )"
    g = body(pf)
    pf.ctx = sv
    r = pf.s("exlimdv", pf.s("ex", g), sub={"x": a})
    return pf.s("mpd", [f2, r])


def ex1in(pf, var, val, P, vstep, inst):
    """From ` ( ctx -> P(val) ) ` (step inst) proves ` ( ctx -> E. var P ) `
    where vstep proves ` ( ctx -> val e. V ) ` ."""
    sv = pf.ctx
    pf.ctx = None
    e = pf.s("spcegv", sbst(pf, var, val, P), sub={"x": var, "V": "_V"})
    pf.ctx = sv
    return pf.s("mpd", [inst, pf.s("syl", [vstep, e])])


def qq_in(pf, a, b, u, s3, sor, sdis, av, bv):
    """Proves ` ( ctx -> QQ(u) ) ` with the witnesses a, b."""
    inst = pf.s("jca", [pf.s("jca", [s3, sor]), sdis])
    sv = pf.ctx
    pf.ctx = None
    h = sub2(pf, "a", a, "b", b, QB("a", "b", u))
    e = pf.s("spc2egv", h, sub={"x": "a", "y": "b", "V": "_V", "W": "_V"})
    pf.ctx = sv
    return pf.s("mpd", [inst, pf.s("syl2anc", [av, bv, e])])


def uniq(pf, s1, s2):
    """From ` ( ctx -> X TL Y ) ` and ` ( ctx -> X TL Z ) ` proves Y = Z."""
    t = pf.done[s1][1]["ps"]
    X = " ".join(pf.db.render(t[1]["A"]))
    R = " ".join(pf.db.render(t[1]["R"]))
    fu = ai(pf, pf.s("tmstepfun", "", sub={"D": R.split()[3]}))
    a = pf.s("mpd", [s1, pf.a("funbrfv", [fu], sub={"A": X, "B": " ".join(
        pf.db.render(t[1]["B"]))})])
    t2 = pf.done[s2][1]["ps"]
    b = pf.s("mpd", [s2, pf.a("funbrfv", [fu], sub={"A": X, "B": " ".join(
        pf.db.render(t2[1]["B"]))})])
    return pf.s("eqtr3d", [a, b])


BASE = f"( {HDG} /\\ {HC} /\\ -. C e. dom {SW} )"
GOALI = f"( X e. dom {TL} /\\ A. y ( X {TL} y -> {QQ('y')} ) )"


def vex_(pf, v):
    return ai(pf, pf.s("vex", "", sub={"x": v}))


def opex_(pf, a, b):
    return ai(pf, pf.s("opex", "", sub={"A": a, "B": b}))


def fin(pf, st, xv, yq):
    """From ` ( ctx -> X TL N ) ` and ` ( ctx -> X e. _V ) ` proves GOALI;
    yq gets the step ` ( ctx' -> y = N ) ` and proves QQ(y)."""
    t = pf.done[st][1]["ps"]
    N = " ".join(pf.db.render(t[1]["B"]))
    nv = ai(pf, pf.s("opex", "", sub={"A": " ".join(pf.db.render(
        t[1]["B"][1]["A"])), "B": " ".join(pf.db.render(t[1]["B"][1]["B"]))}))
    dm = pf.a("breldmg", [xv, nv, st], sub={"C": "_V", "D": "_V"})
    sv = pf.ctx
    pf.ctx = f"( {sv} /\\ X {TL} y )"
    e = uniq(pf, pf.h(f"X {TL} y"), pf.lift(st))
    q = yq(pf, e)
    pf.ctx = sv
    cl = pf.s("alrimiv", pf.s("ex", q), sub={"x": "y"})
    return pf.s("jca", [dm, cl])


def prelude(pf):
    global gv, bz, hn0, rv, ms
    gv = pf.s("simprd", pf.a("tmrealv", [pf.h("D TMReal G")]))
    bz = pf.h("B e. ( ZZ>= ` 3 )")
    hn0 = pf.a("nnnn0", [pf.h("H e. NN")])
    rv = pf.s("jca", [pf.a("resexg", [gv], sub={"B": SNZ}),
                      ai(pf, pf.s("relres", "", sub={"A": "G", "B": SNZ}))])
    ms = pf.a("mapss", [pf.a("nn0ex"), pf.a("fzossnn0", [pf.a("0nn0")],
                                            sub={"N": "B"})], sub={"C": "ZZ"})


H3 = f"( f e. NN0 /\\ h e. NN0 /\\ {ZER('f', 'h')} )"
ORF = OR(RS, "C", "f")
T = STK("f", "h")
DIS = (f"( X = {X0('f', 'h')} \\/ ( ( NC1st ` f ) =/= 0 /\\ E. v "
       f"{INR('f', 'h', 'v', 'X')} ) )")


def bodyq(pf, which):
    c3 = pf.h(H3)
    tn = pf.a("tmreallemstknn0", [pf.h("f e. NN0"), pf.h("h e. NN0")])
    tb = pf.a("tmreallemstkk", [pf.h("f e. NN0"), pf.h("h e. NN0"),
                                pf.lift(bz)])

    def case1(pf):
        xe = pf.h(f"X = {X0('f', 'h')}")
        sv = pf.ctx
        pf.ctx = f"( {sv} /\\ ( NC1st ` f ) = 0 )"
        sb = pf.a("tmreallemswbr", [pf.lift(gv)], sub={"A": "C", "B": "f"})
        w = pf.s("jca", [pf.s("jca", [pf.h("C e. NN0"), pf.h("f e. NN0")]),
                         pf.s("jca", [pf.h(ORF), pf.h("( NC1st ` f ) = 0")])])
        cs = pf.s("mpbird", [w, sb])
        cd = pf.a("breldmg", [pf.h("C e. NN0"), pf.h("f e. NN0"), cs],
                  sub={"C": "NN0", "D": "NN0"})
        nd = pf.h(f"-. C e. dom {SW}")
        pf.ctx = sv
        nz = pf.s("neqned", pf.s("pm2.65da", [cd, nd]))
        hd = pf.a("tmreallemhd", [c3], sub={"C": "f", "M": "h"})
        hd = pf.s("mpbird", [nz, hd])
        st = pf.a("tmlooptstep", [pf.h(HLP), pf.lift(tn), hd])
        st = rwi(pf, st, [pf.s("eqcomd", xe)])
        xv = pf.s("eqeltrd", [xe, opex_(pf, "0", T)])
        X0f = X0("f", "h")

        def yq(pf, e):
            rf = ai(pf, pf.s("tmreachrefl", "", sub={"X": X0f, "D": "D"}))
            l0 = pf.s("mpbird", [pf.h("H e. NN"), ai(pf, pf.s(
                "lbfzo0", "", sub={"A": "H"}))])
            hb = pf.a("opelxpi", [l0, pf.lift(tb)])
            o1 = pf.a("op1stg", [pf.a("0nn0"), pf.lift(tn)])
            o2 = pf.a("op2ndg", [pf.a("0nn0"), pf.lift(tn)])
            tgt = f"y = <. ( ( 1st ` {X0f} ) + 1 ) , ( 2nd ` {X0f} ) >."
            r1 = rw(pf, tgt, [o1, o2])
            r2 = rw(pf, f"y = <. ( 0 + 1 ) , {T} >.",
                    [ai(pf, pf.s("0p1e1", ""))])
            ye = pf.s("mpbird", [e, pf.s("bitrd", [r1, r2])])
            a1 = pf.s("orcd", pf.s("jca", [hb, ye]), sub={
                "ch": f"( -. {X0f} e. dom {TD} /\\ y = <. ( H + 1 ) , "
                      f"( 2nd ` {X0f} ) >. )"})
            inst = pf.s("jca", [rf, a1])
            ev = ex1in(pf, "v", X0f, INR("f", "h", "v", "y"),
                       opex_(pf, "0", T), inst)
            ds = pf.s("olcd", pf.s("jca", [pf.lift(nz), ev]),
                      sub={"ch": f"y = {X0f}"})
            return qq_in(pf, "f", "h", "y", pf.h(H3), pf.h(ORF), ds,
                         vex_(pf, "f"), vex_(pf, "h"))
        return fin(pf, st, xv, yq)

    def case2(pf):
        nzf = pf.h("( NC1st ` f ) =/= 0")

        def bo(pf):
            ro = pf.h(REACH("D", X0("f", "h"), "o"))

            def c2a(pf):
                ohb = pf.h(f"o e. {HBT}")
                xe = pf.h("X = <. ( ( 1st ` o ) + 1 ) , ( 2nd ` o ) >.")
                od = pf.a("tmcmdmin", [hcm(pf), ohb], sub={"X": "o"})
                o1 = pf.a("elfzonn0", [pf.a("xp1st", [ohb])])
                o2 = pf.s("sseldd", [pf.lift(ms), pf.a("xp2nd", [ohb])])
                oe = pf.a("1st2nd2", [ohb])
                W = f"( {TS('F')} ` o )"
                ow = pf.a("funfvop", [ai(pf, pf.s("tmstepfun", "", sub={
                    "D": "F"})), od])
                ow = pf.s("sylibr", [ow, pf.s("df-br", "", sub={
                    "A": "o", "B": W, "R": TS("F")})])
                wc = pf.a("tmstepcl", [ftm(pf), od])
                w1 = pf.a("xp1st", [wc])
                w2 = pf.a("xp2nd", [wc])
                we = pf.a("1st2nd2", [wc])
                ow2 = pf.s("mpbid", [ow, pf.s("breq12d", [oe, we], sub={"R": TS("F")})])
                sh = pf.a("tmshstep", [hsh(pf), pf.s("jca", [o1, o2]),
                                       pf.s("jca", [w1, w2])],
                          sub={"Q": "( 1st ` o )", "T": "( 2nd ` o )",
                               "R": f"( 1st ` {W} )", "U": f"( 2nd ` {W} )"})
                es = pf.s("mpbid", [ow2, sh])
                ss = pf.a("tmstepss", [ltm(pf), lss(pf, "e")])
                el = pf.s("mpd", [es, pf.s("ssbrd", ss, sub={
                    "C": "<. ( ( 1st ` o ) + 1 ) , ( 2nd ` o ) >.",
                    "D": f"<. ( ( 1st ` {W} ) + 1 ) , ( 2nd ` {W} ) >."})])
                st = rwi(pf, el, [pf.s("eqcomd", xe)])
                xv = pf.s("eqeltrd", [xe, opex_(
                    pf, "( ( 1st ` o ) + 1 )", "( 2nd ` o )")])

                def yq(pf, e):
                    c2s = pf.a("tmcmstep2", [hcm(pf), pf.s("jca", [
                        pf.lift(ohb), pf.lift(ow)])], sub={"X": "o", "W": W})

                    def i1(pf):
                        r = pf.a("tmreachstep", [pf.lift(ro),
                                                 pf.h(f"o {TD} {W}")])
                        a1 = pf.s("orcd", pf.s("jca", [
                            pf.h(f"{W} e. {HBT}"), pf.lift(e)]), sub={
                            "ch": f"( -. {W} e. dom {TD} /\\ y = <. ( H + 1 )"
                                  f" , ( 2nd ` {W} ) >. )"})
                        inst = pf.s("jca", [r, a1])
                        return ex1in(pf, "v", W, INR("f", "h", "v", "y"),
                                     ai(pf, pf.s("fvex", "", sub={
                                         "F": TS("F"), "A": "o"})), inst)

                    def i2(pf):
                        wh = pf.h(f"{W} = <. H , ( 2nd ` o ) >.")
                        f1 = pf.s("eqtrd", [pf.s("fveq2d", wh, sub={
                            "F": "1st"}), pf.a("op1stg", [
                                pf.lift(hn0), ai(pf, pf.s("fvex", "", sub={
                                    "F": "2nd", "A": "o"}))])])
                        f2 = pf.s("eqtrd", [pf.s("fveq2d", wh, sub={
                            "F": "2nd"}), pf.a("op2ndg", [
                                pf.lift(hn0), ai(pf, pf.s("fvex", "", sub={
                                    "F": "2nd", "A": "o"}))])])
                        ye = rwi(pf, pf.lift(e), [f1, f2])
                        a1 = pf.s("olcd", pf.s("jca", [
                            pf.h(f"-. o e. dom {TD}"), ye]), sub={
                            "ch": "( o e. " + HBT + " /\\ y = <. ( ( 1st ` "
                                  "o ) + 1 ) , ( 2nd ` o ) >. )"})
                        inst = pf.s("jca", [pf.lift(ro), a1])
                        return ex1in(pf, "v", "o", INR("f", "h", "v", "y"),
                                     vex_(pf, "o"), inst)
                    ev = cases(pf, c2s, i1, i2)
                    ds = pf.s("olcd", pf.s("jca", [pf.lift(nzf), ev]),
                              sub={"ch": f"y = {X0('f', 'h')}"})
                    return qq_in(pf, "f", "h", "y", pf.h(H3), pf.h(ORF), ds,
                                 vex_(pf, "f"), vex_(pf, "h"))
                return fin(pf, st, xv, yq)

            def c2b(pf):
                nod = pf.h(f"-. o e. dom {TD}")
                xe = pf.h("X = <. ( H + 1 ) , ( 2nd ` o ) >.")
                sv = pf.ctx
                pf.ctx = f"( {sv} /\\ -. f e. dom G )"
                nd = pf.a("tmrealndef", [pf.h("D TMReal G"), pf.h(H3),
                                         pf.s("jca", [pf.h("-. f e. dom G"),
                                                      pf.h(REACH("D", X0(
                                                          "f", "h"), "o"))])],
                          sub={"C": "f", "M": "h", "Y": "o"})
                nd2 = pf.lift(nod)
                pf.ctx = sv
                fd = pf.s("notnotrd", pf.s("pm2.65da", [nd, nd2]))
                dF = pf.a("tmrealdef", [pf.h("D TMReal G"), pf.h(H3), fd],
                          sub={"C": "f", "M": "h"})
                GF_ = "( G ` f )"
                gf = pf.a("tmrealfv", [pf.h("D TMReal G"), pf.h("f e. NN0"),
                                       fd], sub={"C": "f"})

                def b1(pf):
                    V = STK(GF_, "l")
                    Y1 = f"<. j , {V} >."
                    eq = pf.a("tmreachhalt", [pf.s("jca", [
                        pf.s("jca", [pf.h(REACH("D", X0("f", "h"), "o")),
                                     pf.h(f"-. o e. dom {TD}")]),
                        pf.s("jca", [pf.h(REACH("D", X0("f", "h"), Y1)),
                                     pf.h(f"-. {Y1} e. dom {TD}")])])])
                    o2 = pf.s("eqtrd", [pf.s("fveq2d", eq, sub={"F": "2nd"}),
                                        pf.a("op2ndg", [pf.h("j e. NN0"),
                                                        pf.a("ovex", sub={
                                                            "A": GF_,
                                                            "B": "l",
                                                            "F": "TMStk"})])])
                    vb = pf.a("tmreallemstkk", [pf.lift(gf), pf.h("l e. NN0"),
                                                pf.lift(bz)])
                    rs = pf.a("tmloopretstep", [pf.h(HLP), vb])
                    xe2 = rwi(pf, pf.lift(xe), [o2])
                    st = rwi(pf, rs, [pf.s("eqcomd", xe2)])
                    xv = pf.s("eqeltrd", [xe2, opex_(pf, "( H + 1 )", V)])

                    def yq(pf, e):
                        z3 = pf.s("3jca", [pf.lift(gf), pf.h("l e. NN0"),
                                           pf.h(ZER(GF_, "l"))])
                        fs = pf.s("sylibr", [pf.s("jca", [
                            pf.h("f e. NN0"), pf.lift(nzf)]), elrab_(
                                pf, "z", "f", "NN0", "( NC1st ` z ) =/= 0")])
                        fb = pf.a("tmreallembrfv", [pf.h("D TMReal G"),
                                                    pf.h("f e. NN0"),
                                                    pf.lift(fd)], sub={
                                                        "C": "f"})
                        bb = pf.a("brres", [ai(pf, pf.s("fvex", "", sub={
                            "F": "G", "A": "f"}))], sub={"A": SNZ, "B": "f",
                                                         "R": "G"})
                        fr = pf.s("mpbird", [pf.s("jca", [fs, fb]), bb])
                        oo = pf.a("rtrclorstep", [pf.lift(rv), pf.h(ORF), fr])
                        oo = pf.s("olcd", oo, sub={"ch": f"C = {GF_}"})
                        ds = pf.s("orcd", e, sub={
                            "ch": f"( ( NC1st ` {GF_} ) =/= 0 /\\ E. v "
                                  f"{INR(GF_, 'l', 'v', 'y')} )"})
                        return qq_in(pf, GF_, "l", "y", z3, oo, ds,
                                     ai(pf, pf.s("fvex", "", sub={
                                         "F": "G", "A": "f"})),
                                     vex_(pf, "l"))
                    return fin(pf, st, xv, yq)
                return rex2el(pf, dF, "j", "l", b1)
            return c2a(pf) if which == 2 else c2b(pf)
        return bo(pf)
    return case1(pf) if which == 1 else case2(pf)


BQ0 = f"( ( {BASE} /\\ ( {H3} /\\ {ORF} ) ) /\\ "
C1 = f"{BQ0}X = {X0('f', 'h')} )"
OA = "( o e. " + HBT + " /\\ X = <. ( ( 1st ` o ) + 1 ) , ( 2nd ` o ) >. )"
OB = f"( -. o e. dom {TD} /\\ X = <. ( H + 1 ) , ( 2nd ` o ) >. )"
RO = REACH("D", X0("f", "h"), "o")
C2 = f"{BQ0}( ( NC1st ` f ) =/= 0 /\\ ( {RO} /\\ {OA} ) ) )"
C3 = f"{BQ0}( ( NC1st ` f ) =/= 0 /\\ ( {RO} /\\ {OB} ) ) )"
ITXT = (LTXT + "Lemma for ~ tmloopinv :  a configuration satisfying the "
        "invariant of ~ tmloopinv ")
for lab, cc, wh, tx in (
        ("tmloopinv1", C1, 1, "at the test state is not halting, and its "
         "successor satisfies the invariant."),
        ("tmloopinv2", C2, 2, "inside a round, before the completed machine "
         "halts, is not halting, and its successor satisfies the invariant."),
        ("tmloopinv3", C3, 3, "at the return state is not halting, and its "
         "successor satisfies the invariant.")):
    pf = Pf(cc)
    prelude(pf)
    bodyq(pf, wh)
    thm(lab, ITXT + tx, f"( {cc} -> {GOALI} )", pf)

pf = Pf(f"( {BASE} /\\ {QQ('X')} )")


def _main(pf):
    def l1(pf):
        return pf.a("tmloopinv1", [pf.s("jca", [pf.s("jca", [
            pf.h(BASE), pf.h(f"( {H3} /\\ {ORF} )")]),
            pf.h(f"X = {X0('f', 'h')}")])])

    def l2(pf):
        def bo(pf):
            def a_(pf):
                return pf.a("tmloopinv2", [pf.s("jca", [pf.s("jca", [
                    pf.h(BASE), pf.h(f"( {H3} /\\ {ORF} )")]),
                    pf.s("jca", [pf.h("( NC1st ` f ) =/= 0"),
                                 pf.s("jca", [pf.h(RO), pf.h(OA)])])])])

            def b_(pf):
                return pf.a("tmloopinv3", [pf.s("jca", [pf.s("jca", [
                    pf.h(BASE), pf.h(f"( {H3} /\\ {ORF} )")]),
                    pf.s("jca", [pf.h("( NC1st ` f ) =/= 0"),
                                 pf.s("jca", [pf.h(RO), pf.h(OB)])])])])
            return cases(pf, pf.h(f"( {OA} \\/ {OB} )"), a_, b_)
        return ex1el(pf, pf.h(f"E. v {INR('f', 'h', 'v', 'X')}"), "o", bo)
    return cases(pf, pf.h(DIS), l1, l2)


ex2el(pf, pf.h(QQ("X")), "f", "h", _main)
thm("tmloopinv", LTXT + "Lemma for ~ tmloopndef :  an invariant of the runs "
    "of ` L ` started on a stack outside the domain of ` ( stkWhile `` G ) ` "
    ":  every configuration satisfying it is not halting, and its successor "
    "satisfies it too.",
    f"( ( {BASE} /\\ {QQ('X')} ) -> {GOALI} )", pf)

PU = "{ u | " + QQ("u") + " }"
C = (f"( {HDG} /\\ {HC} /\\ ( -. C e. dom {SW} /\\ "
     f"{REACH('L', X0('C', 'M'), 'w')} ) )")
pf = Pf(C)
base = pf.s("3jca", [pf.h(HDG), pf.h(HC), pf.h(f"-. C e. dom {SW}")])


def elq(pf, v, vv):
    """` ( v e. PU <-> QQ(v) ) ` under the context, vv proves v e. _V."""
    sv = pf.ctx
    pf.ctx = None
    e = pf.s("elabg", sbst(pf, "u", v, QQ("u")), sub={"x": "u", "V": "_V"})
    pf.ctx = sv
    return pf.s("syl", [vv, e])


sv = pf.ctx
pf.ctx = f"( ( {C} /\\ x e. {PU} ) /\\ x {TL} y )"
qx = pf.s("mpbid", [pf.h(f"x e. {PU}"), elq(pf, "x", vex_(pf, "x"))])
inv = pf.a("tmloopinv", [pf.s("jca", [pf.lift(base), qx])], sub={"X": "x"})
iy = pf.a("sp", [pf.s("simprd", inv)])
qy = pf.s("mpd", [pf.h(f"x {TL} y"), iy])
yp = pf.s("mpbird", [qy, elq(pf, "y", vex_(pf, "y"))])
pf.ctx = f"( {C} /\\ x e. {PU} )"
cl = pf.s("alrimiv", pf.s("ex", yp), sub={"x": "y"})
pf.ctx = C
cl = pf.s("ralrimiva", cl)
X0C = X0("C", "M")
orc = ai(pf, pf.s("orci", pf.s("eqid", "", sub={"A": "C"}),
                  sub={"ps": f"C {RT(RS)} C"}))
ds = pf.s("orcd", ai(pf, pf.s("eqid", "", sub={"A": X0C})), sub={
    "ch": f"( ( NC1st ` C ) =/= 0 /\\ E. v {INR('C', 'M', 'v', X0C)} )"})
q0 = qq_in(pf, "C", "M", X0C, pf.h(HC), orc, ds,
           pf.a("elex", [pf.h("C e. NN0")]), pf.a("elex", [pf.h("M e. NN0")]))
p0 = pf.s("mpbird", [q0, elq(pf, X0C, opex_(pf, "0", STK("C", "M")))])
wp = pf.a("tmreachinv", [cl, p0, pf.h(REACH("L", X0C, "w"))],
          sub={"x": "x", "y": "y"})
qw = pf.s("mpbid", [wp, elq(pf, "w", vex_(pf, "w"))])
pf.s("simpld", pf.a("tmloopinv", [pf.s("jca", [base, qw])], sub={"X": "w"}))
thm("tmloopndef", LTXT + "If ` D ` carries out ` G ` , then ` L ` started on "
    "a tape representing a stack ` C ` outside the domain of "
    "` ( stkWhile `` G ) ` never halts.",
    f"( {C} -> w e. dom {TL} )", pf)

pf = Pf(HDG)


def defc(pf):
    return pf.a("tmloopdef", [pf.h(HDG), pf.s("3jca", [
        pf.h("c e. NN0"), pf.h("m e. NN0"), pf.h(ZER("c", "m"))]),
        pf.h(f"c e. dom {SW}")], sub={"C": "c", "M": "m"})


def undefc(pf):
    return pf.a("tmloopndef", [pf.h(HDG), pf.s("3jca", [
        pf.h("c e. NN0"), pf.h("m e. NN0"), pf.h(ZER("c", "m"))]),
        pf.s("jca", [pf.h(f"-. c e. dom {SW}"),
                     pf.h(REACH("L", X0("c", "m"), "w"))])],
        sub={"C": "c", "M": "m"})


realintro(pf, "L", SW, pf.a("tmlooptm", [pf.h(HLP)]),
          ai(pf, pf.s("fvex", "", sub={"F": "stkWhile", "A": "G"})),
          defc, undefc, zv="w")
thm("tmloopreal", LTXT + "If ` D ` carries out ` G ` , then ` L ` carries "
    "out the loop ` ( stkWhile `` G ) ` .",
    f"( {HDG} -> L TMReal {SW} )", pf)

C0 = "D TMReal G"
pf = Pf(C0)
dt = pf.a("tmrealtm", [pf.h(C0)])
bnd = pf.a("tmbnd", [dt])
NB = {"H": "n", "B": "( n + 3 )"}
CMn = tokrep(CM, NB)
SHf = tokrep(SH1, {"F": "f"})
LPn = tokrep(LP, {"E": "e", "H": "n", "B": "( n + 3 )"})
FZn = "( 0 ..^ n )"
BNDn = (f"( dom D C_ ( {FZn} X. NN0 ) /\\ ran D C_ ( ( {FZn} X. {FZn} ) X. "
        f"{TP} ) )")


def bn(pf):
    nn = pf.h("n e. NN")
    n0 = pf.a("nnnn0", [nn])
    N3_ = "( n + 3 )"
    k3 = pf.s("3jca", [ai(pf, pf.s("3z", "")),
                       pf.s("zaddcld", [pf.a("nnz", [nn]),
                                        ai(pf, pf.s("3z", ""))]),
                       pf.a("nn0addge2", [ai(pf, pf.s("3re", "")), n0])])
    k3 = pf.s("sylibr", [k3, pf.s("eluz2", "", sub={"M": "3", "N": N3_})])
    ku = pf.a("uzaddcl", [pf.a("uzid", [pf.a("nnz", [nn])]), pf.a("3nn0")])
    fz = pf.a("fzoss2", [ku], sub={"M": "0"})
    rs = pf.a("xpss1", [pf.a("xpss2", [fz], sub={"C": FZn})], sub={"C": TP})
    rs = pf.s("sstrd", [pf.h(f"ran D C_ ( ( {FZn} X. {FZn} ) X. {TP} )"), rs])
    dv = pf.a("elex", [pf.lift(dt)])
    xv = ai(pf, pf.s("xpex", [
            pf.s("ovex", "", sub={"A": "0", "B": "n", "F": "..^"}),
            pf.s("ovex", "", sub={"A": "0", "B": N3_, "F": "..^"})]))
    mx = pf.a("mptexg", [pf.a("difexg", [xv], sub={"B": "dom D"})],
              sub={"x": "z", "B": "<. <. n , ( 2nd ` z ) >. , 0 >."})
    cv = pf.a("unexg", [dv, mx])
    ef = pf.s("sylib", [cv, pf.s("isset", "", sub={"A": CMn, "x": "f"})])

    def bf(pf):
        nnx = ai(pf, pf.s("xpex", [pf.s("nn0ex", ""), pf.s("nn0ex", "")]))
        rx = pf.a("rabexg", [nnx], sub={
            "x": "p", "ph": "<. ( ( 1st ` p ) - 1 ) , ( 2nd ` p ) >. e. dom f"})
        WQf = "( f ` <. ( ( 1st ` q ) - 1 ) , ( 2nd ` q ) >. )"
        sx = pf.a("mptexg", [rx], sub={
            "x": "q", "B": f"<. <. ( ( 1st ` ( 1st ` {WQf} ) ) + 1 ) , "
                           f"( 2nd ` ( 1st ` {WQf} ) ) >. , ( 2nd ` {WQf} ) >."})
        ee = pf.s("sylib", [sx, pf.s("isset", "", sub={"A": SHf, "x": "e"})])

        def be(pf):
            t0v = ai(pf, pf.s("snex", "", sub={"A": f"<. {OP01} , {OUT1} >."}))
            u1 = pf.a("unexg", [t0v, vex_(pf, "e")])
            rd = ai(pf, pf.s("xpex", [pf.s("snex", "", sub={
                "A": "( n + 1 )"}), pf.s("ovex", "", sub={
                    "A": "0", "B": N3_, "F": "..^"})]))
            rx2 = pf.a("mptexg", [rd], sub={"x": "z", "B": VZ})
            lv = pf.a("unexg", [u1, rx2])
            el = pf.s("sylib", [lv, pf.s("isset", "", sub={"A": LPn,
                                                           "x": "l"})])

            def bl(pf):
                hl = pf.s("3jca", [
                    pf.s("3jca", [pf.lift(dt), pf.h("n e. NN"), pf.lift(k3)]),
                    pf.s("jca", [pf.h(f"dom D C_ ( {FZn} X. NN0 )"),
                                 pf.lift(rs)]),
                    pf.s("3jca", [pf.h(f"f = {CMn}"), pf.h(f"e = {SHf}"),
                                  pf.h(f"l = {LPn}")])])
                r = pf.a("tmloopreal", [pf.s("jca", [pf.h(C0), hl])],
                         sub={"H": "n", "B": N3_, "F": "f", "E": "e",
                              "L": "l"})
                return ex1in(pf, "d", "l", f"d TMReal {SW}", vex_(pf, "l"),
                             r)
            return pf.s("mpd", [el, exel(pf, "l", f"l = {LPn}", bl)])
        return pf.s("mpd", [ee, exel(pf, "e", f"e = {SHf}", be)])
    return pf.s("mpd", [ef, exel(pf, "f", f"f = {CMn}", bf)])


rex1el(pf, bnd, "n", bn)
thm("tmrealwhile", "The functions on stacks carried out by Turing machines "
    "are closed under the loop of stack programs:  if ` D ` carries out "
    "` G ` , some machine carries out ` ( stkWhile `` G ) ` , see "
    "~ df-stkwhile .", f"( {C0} -> E. d d TMReal {SW} )", pf)

# Stack programs.

C = "( E. d d TMReal G /\\ Fun G /\\ dom G C_ NN0 )"
pf = Pf(C)


def body(pf):
    fn = pf.s("sylib", [pf.h("Fun G"), pf.s("funfn", "", sub={"A": "G"})])
    sv = pf.ctx
    pf.ctx = f"( {sv} /\\ x e. dom G )"
    xn = pf.s("sseldd", [pf.h("dom G C_ NN0"), pf.h("x e. dom G")])
    v = pf.a("tmrealfv", [pf.h("j TMReal G"), xn, pf.h("x e. dom G")],
             sub={"D": "j", "C": "x"})
    pf.ctx = sv
    al = pf.s("ralrimiva", v)
    rn = pf.a("fnfvrnss", [fn, al])
    f3 = pf.s("sylib", [fn, pf.s("dffn3", "", sub={"F": "G", "A": "dom G"})])
    sx = pf.a("fssxp", [f3])
    return pf.s("sstrd", [sx, pf.a("xpss12", [pf.h("dom G C_ NN0"), rn])])


ex1el(pf, pf.h("E. d d TMReal G"), "j", body)
thm("tmreallemss", "Lemma for ~ stkrecreal :  a function on stacks carried "
    "out by a machine is a relation on the nonnegative integers.",
    f"( {C} -> G C_ ( NN0 X. NN0 ) )", pf)

_df = DB.asserts["df-stkrec"][1]
_t = DB.parse("wff", _df[1:], DB.globals)
SRB = " ".join(DB.render(_t[1]["B"][1]["A"][1]["ph"]))   # the body in s
_b = DB.parse("wff", SRB.split(), DB.globals)
_o1 = _b[1]["ph"]
_o2 = _b[1]["ps"]
OPS7 = [" ".join(DB.render(x[1]["A"])) for x in (
    _o1[1]["ph"], _o1[1]["ps"], _o1[1]["ch"],
    _o2[1]["ph"][1]["ph"], _o2[1]["ph"][1]["ps"],
    _o2[1]["ps"][1]["ph"], _o2[1]["ps"][1]["ps"])]
assert OPS7[3] == "NC2nd", OPS7


def EXR(x):
    return f"E. d d TMReal {x}"


HOPS = (f"( ( {EXR(OPS7[0])} /\\ {EXR(OPS7[1])} /\\ {EXR(OPS7[2])} ) /\\ "
        f"( ( {EXR(OPS7[3])} /\\ {EXR(OPS7[4])} ) /\\ ( {EXR(OPS7[5])} /\\ "
        f"{EXR(OPS7[6])} ) ) )")
NX = "( NN0 X. NN0 )"
S0 = "{ h e. ~P " + NX + " | E. d d TMReal h }"
C = f"( {HOPS} /\\ G e. StkRec )"
pf = Pf(C)
nx = pf.s("xpex", [pf.s("nn0ex", ""), pf.s("nn0ex", "")])
nxv = ai(pf, nx)


def inS(pf, x, ex_, ss):
    xv = pf.a("ssexg", [ss, nxv])
    pw = pf.s("mpbird", [ss, pf.a("elpwg", [xv], sub={"B": NX})])
    return pf.s("mpbird", [pf.s("jca", [pw, ex_]), ai(pf, elrab_(
        pf, "h", x, f"~P {NX}", "E. d d TMReal h"))])


def unS(pf, x, st):
    """From ` x e. S0 ` gives (subset step, exists step)."""
    e = pf.s("sylib", [st, elrab_(pf, "h", x, f"~P {NX}", "E. d d TMReal h")])
    xv = pf.a("elex", [st])
    ss = pf.s("mpbid", [pf.s("simpld", e), pf.a("elpwg", [xv], sub={"B": NX})])
    return ss, pf.s("simprd", e)


mem = []
for i, o in enumerate(OPS7):
    ex_ = pf.h(EXR(o))
    if o == "NC2nd":
        ss = ai(pf, pf.s("ax-mp", [pf.s("nc2ndf", ""), pf.s(
            "fssxp", "", sub={"F": "NC2nd", "A": "NN0", "B": "NN0"})]))
    else:
        t = pf.parse(o, "class")
        A = " ".join(pf.db.render(t[1]["A"]))
        B = " ".join(pf.db.render(t[1]["B"]))
        x = pf.db.varOf[t[1]["x"][0]]
        fu = ai(pf, pf.s("funmpt", "", sub={"x": x, "A": A, "B": B}))
        dm = ai(pf, pf.s("dmmptss", pf.s("eqid", "", sub={"A": o}),
                         sub={"x": x, "A": A, "B": B}))
        ss = pf.a("tmreallemss", [ex_, fu, dm])
    mem.append(inS(pf, o, ex_, ss))
sv = pf.ctx
pf.ctx = f"( ( {sv} /\\ f e. {S0} ) /\\ g e. {S0} )"
fs, fe = unS(pf, "f", pf.h(f"f e. {S0}"))
gs, ge = unS(pf, "g", pf.h(f"g e. {S0}"))


def bj(pf):
    def bk(pf):
        return pf.a("tmrealco", [pf.h("j TMReal g"), pf.h("k TMReal f")],
                    sub={"D": "j", "F": "g", "E": "k", "G": "f"})
    return ex1el(pf, fe, "k", bk)


ce = ex1el(pf, ge, "j", bj)
dg = pf.s("sstrd", [pf.a("dmss", [gs]), ai(pf, pf.s("dmxpss", "", sub={
    "A": "NN0", "B": "NN0"}))])
rf = pf.s("sstrd", [pf.a("rnss", [fs]), ai(pf, pf.s("rnxpss", "", sub={
    "A": "NN0", "B": "NN0"}))])
cs = pf.s("sstrd", [ai(pf, pf.s("cossxp", "", sub={"A": "f", "B": "g"})),
                    pf.a("xpss12", [dg, rf])])
cm = inS(pf, "( f o. g )", ce, cs)


def bw(pf):
    return pf.a("tmrealwhile", [pf.h("j TMReal f")], sub={"D": "j",
                                                          "G": "f"})


we = ex1el(pf, fe, "j", bw)
swe = pf.a("tmreallemsw", [vex_(pf, "f")], sub={"G": "f"})
rhs = pf.done[swe][1]["ps"][1]["B"]
ph_ = " ".join(pf.db.render(rhs[1]["ph"][1]["ps"]))
ws = pf.s("eqsstrd", [swe, ai(pf, pf.s("opabssxp", "", sub={
    "A": "NN0", "B": "NN0", "ph": ph_}))])
wm = inS(pf, "( stkWhile ` f )", we, ws)
cl = pf.s("jca", [cm, wm])
pf.ctx = f"( {sv} /\\ f e. {S0} )"
cl = pf.s("ralrimiva", cl)
pf.ctx = sv
cl = pf.s("ralrimiva", cl)
bd = pf.s("3jca", [pf.s("3jca", mem[:3]),
                   pf.s("jca", [pf.s("jca", mem[3:5]),
                                pf.s("jca", mem[5:7])]), cl])
s0v = ai(pf, pf.s(
        "ax-mp", [pf.s("pwex", nx), pf.s("rabexg", "", sub={
            "A": f"~P {NX}", "V": "_V", "x": "h",
            "ph": "E. d d TMReal h"})]))
sv2 = pf.ctx
pf.ctx = None
eb = pf.s("elabg", sbst(pf, "s", S0, SRB), sub={"x": "s", "V": "_V"})
pf.ctx = sv2
inn = pf.s("mpbird", [bd, pf.s("syl", [s0v, eb])])
iss = pf.a("intss1", [inn])
iss = pf.s("eqsstrd", [ai(pf, pf.s("df-stkrec", "")), iss])
gs0 = pf.s("sseldd", [iss, pf.h("G e. StkRec")])
pf.s("simprd", pf.s("sylib", [gs0, elrab_(pf, "h", "G", f"~P {NX}",
                                          "E. d d TMReal h")]))
thm("stkrecreal", "Every function computed by a stack program is carried "
    "out by a Turing machine on stacks, provided the seven operations of "
    "~ df-stkrec are.  The proof uses ~ tmrealco and ~ tmrealwhile and the "
    "minimality of ` StkRec ` .", f"( {C} -> {EXR('G')} )", pf)
