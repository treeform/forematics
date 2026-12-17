"""Substitution for free variables in derivations of the sequent calculus
` LKn ` :  images of sequents under ` ( x e. NN0 |-> ( ( FFRewn `` x ) ``
R ) ) ` , closure of derivable sequents under substitution for free
variables and under the shift (Foundation's LK.Derivation.rewrite and
LK.Derivation.shift), formulas without free variables are fixed by such
substitutions, and the consequences for provability ` |-n ` from theories
of sentences:  closure under substitution and generalization on any free
variable."""
import os
import re


AUTHOR = "opus"
LIBRARY = "the Foundation library for Lean"
MOD = "Foundation.FirstOrder.LK.Basic"

S0 = "( SForm ` 0 )"
S1 = "( SForm ` 1 )"
T0 = "( STerm ` 0 )"
F = f"( ~P {S0} i^i Fin )"
M = f"( {T0} ^m NN0 )"
RM = f"R : NN0 --> {T0}"
BOUND = ["a", "b", "d", "k", "n", "p", "q", "r", "s", "t", "u", "w", "x", "y", "z"]


def W(r):
    """The substitution ` r ` for free variables as a function on codes."""
    return f"( x e. NN0 |-> ( ( FFRewn ` x ) ` {r} ) )"


def IM(r, X):
    return f"( {W(r)} \" {X} )"


def FR(A, r="R"):
    return f"( ( FFRewn ` {A} ) ` {r} )"


def SP(r):
    """The substitution used for the premise of the universal rule."""
    return f"( ( FVar ` 0 ) Consn ( TSh o. {r} ) )"


def SUBF(A):
    return f"( 0 ( FSubst ` ( FSh ` {A} ) ) ( FVar ` 0 ) )"


# Statements of existing theorems, read from the snapshot.
_TEXT = []
LEM = {}


def lem(label):
    if label not in LEM:
        if not _TEXT:
            here = os.path.dirname(os.path.abspath(__file__))
            src = os.environ.get(
                "SRC", os.path.join(here, "..", "..", "mm", "set.mm"))
            _TEXT.append(open(src, encoding="utf-8").read())
        m = re.search(r"\n +" + re.escape(label) +
                      r" \$[ap] \|- (.*?) \$[=.]", _TEXT[0], re.S)
        LEM[label] = " ".join(m.group(1).split())
    return LEM[label]


# A parser for the fragment of set.mm syntax used here, extending the one
# of agent_glk with maps-to, composition and class abstractions.
INFIX = {"u.", '"', "`", "i^i", "o."}


def close(t, i, a, b):
    n = 0
    for j in range(i, len(t)):
        if t[j] == a:
            n += 1
        elif t[j] == b:
            n -= 1
            if n == 0:
                return j
    raise ValueError("unbalanced")


def pclass(t, i):
    x = t[i]
    if x == "~P":
        j, a = pclass(t, i + 1)
        return j, ("pw", t[i:j], a)
    if x == "if":
        assert t[i + 1] == "("
        j, w = pwff(t, i + 2)
        assert t[j] == ","
        k, a = pclass(t, j + 1)
        assert t[k] == ","
        l, b = pclass(t, k + 1)
        assert t[l] == ")"
        return l + 1, ("if", t[i:l + 1], w, a, b)
    if x == "{":
        if t[i + 2] == "|":
            j, b = pwff(t, i + 3)
            assert t[j] == "}"
            return j + 1, ("ab", t[i:j + 1], t[i + 1], b)
        j, a = pclass(t, i + 1)
        if t[j] == "}":
            return j + 1, ("sn", t[i:j + 1], a)
        assert t[j] == ","
        k, b = pclass(t, j + 1)
        assert t[k] == "}"
        return k + 1, ("pr", t[i:k + 1], a, b)
    if x == "(":
        if t[i + 2] == "e.":
            j, d = pclass(t, i + 3)
            assert t[j] == "|->"
            k, b = pclass(t, j + 1)
            assert t[k] == ")"
            return k + 1, ("mpt", t[i:k + 1], t[i + 1], d, b)
        j, a = pclass(t, i + 1)
        if t[j] in INFIX:
            k, b = pclass(t, j + 1)
            assert t[k] == ")", t[i:k + 1]
            return k + 1, ("bin", t[i:k + 1], t[j], a, b)
        k, o = pclass(t, j)
        l, b = pclass(t, k)
        assert t[l] == ")", t[i:l + 1]
        return l + 1, ("ov", t[i:l + 1], a, o, b)
    return i + 1, ("atom", [x])


def pwff(t, i):
    x = t[i]
    if x in ("A.", "E."):
        v = t[i + 1]
        assert t[i + 2] == "e."
        j, dom = pclass(t, i + 3)
        k, body = pwff(t, j)
        return k, ("ral" if x == "A." else "rex", t[i:k], v, dom, body)
    if x == "-.":
        j, a = pwff(t, i + 1)
        return j, ("not", t[i:j], a)
    if x == "(":
        e = close(t, i, "(", ")")
        if e + 1 >= len(t) or t[e + 1] not in ("e.", "C_", "=", '"', "Fn",
                                                "|-n", ":"):
            j, a = pwff(t, i + 1)
            op = t[j]
            k, b = pwff(t, j + 1)
            if op == "/\\" and t[k] == "/\\":
                l, c = pwff(t, k + 1)
                assert t[l] == ")"
                return l + 1, ("an3", t[i:l + 1], a, b, c)
            assert t[k] == ")", t[i:k + 1]
            return k + 1, (op, t[i:k + 1], a, b)
    j, a = pclass(t, i)
    rel = t[j]
    if rel == ":":
        k, d = pclass(t, j + 1)
        assert t[k] == "-->"
        l, b = pclass(t, k + 1)
        return l, ("map", t[i:l], a, d, b)
    k, b = pclass(t, j + 1)
    return k, ("rel", t[i:k], rel, a, b)


def parse(text):
    t = text.split()
    j, n = pwff(t, 0)
    assert j == len(t), text
    return n


def txt(n):
    return " ".join(n[1])


def sub(text, var, val):
    return " ".join(val if w == var else w for w in text.split())


class Pf:
    def __init__(self):
        self.steps = []
        self.n = 0

    def s(self, ref, hyps, stmt):
        if isinstance(hyps, str):
            hyps = hyps.split()
        self.n += 1
        name = f"s{self.n}"
        self.steps.append((name, ref, " ".join(hyps), stmt))
        return name


CEQ = {"u.": "uneq12d", '"': "imaeq12d", "`": "fveq12d", "i^i": "ineq12d",
       "o.": "coeq12d"}
WEQ = {"/\\": "anbi12d", "->": "imbi12d", "an3": "3anbi123d",
       "<->": "bibi12d"}
REQ = {"e.": "eleq12d", "C_": "sseq12d", "=": "eqeq12d"}


def ceq(P, ph, n, var, val):
    old = txt(n)
    new = sub(old, var, val)
    if var not in n[1]:
        return new, P.s("eqidd", [], f"|- ( {ph} -> {old} = {old} )")
    k = n[0]
    if k == "atom":
        return new, P.s("id", [], f"|- ( {ph} -> {old} = {new} )")
    if k == "pw":
        h = [ceq(P, ph, n[2], var, val)[1]]
        ref = "pweqd"
    elif k == "sn":
        h = [ceq(P, ph, n[2], var, val)[1]]
        ref = "sneqd"
    elif k == "pr":
        h = [ceq(P, ph, c, var, val)[1] for c in n[2:4]]
        ref = "preq12d"
    elif k == "bin":
        h = [ceq(P, ph, c, var, val)[1] for c in n[3:5]]
        ref = CEQ[n[2]]
    elif k == "mpt":
        assert n[2] != var and var not in n[3][1]
        h = [ceq(P, ph, n[4], var, val)[1]]
        ref = "mpteq2dv"
    elif k == "if":
        h = [weq(P, ph, n[2], var, val)[1]] + [
            ceq(P, ph, c, var, val)[1] for c in n[3:5]]
        ref = "ifbieq12d"
    elif k == "ab":
        assert n[2] != var
        h = [weq(P, ph, n[3], var, val)[1]]
        ref = "abbidv"
    else:
        a, o, b = n[2:5]
        h = [ceq(P, ph, c, var, val)[1] for c in (o, a, b)]
        ref = "oveq123d"
    return new, P.s(ref, h, f"|- ( {ph} -> {old} = {new} )")


def weq(P, ph, n, var, val):
    old = txt(n)
    new = sub(old, var, val)
    stmt = f"|- ( {ph} -> ( {old} <-> {new} ) )"
    if var not in n[1]:
        return new, P.s("biidd", [], stmt)
    k = n[0]
    if k in ("ral", "rex"):
        assert n[2] != var
        b = weq(P, ph, n[4], var, val)[1]
        if var in n[3][1]:
            d = ceq(P, ph, n[3], var, val)[1]
            ref = "raleqbidv" if k == "ral" else "rexeqbidv"
            return new, P.s(ref, [d, b], stmt)
        ref = "ralbidv" if k == "ral" else "rexbidv"
        return new, P.s(ref, [b], stmt)
    if k == "not":
        return new, P.s("notbid", [weq(P, ph, n[2], var, val)[1]], stmt)
    if k == "rel":
        h = [ceq(P, ph, c, var, val)[1] for c in n[3:5]]
        if n[2] in REQ:
            return new, P.s(REQ[n[2]], h, stmt)
        rr_ = ceq(P, ph, cnode(n[2]), var, val)[1]
        return new, P.s("breq123d", [h[0], rr_, h[1]], stmt)
    if k == "map":
        h = [ceq(P, ph, c, var, val)[1] for c in n[2:5]]
        return new, P.s("feq123d", [h[0], h[1], h[2]], stmt)
    h = [weq(P, ph, c, var, val)[1] for c in n[2:]]
    return new, P.s(WEQ[k], h, stmt)


def cnode(x):
    t = x.split()
    j, n = pclass(t, 0)
    assert j == len(t), x
    return n


def conj(parts):
    return parts[0] if len(parts) == 1 else \
        "( " + " /\\ ".join(parts) + " )"


class Ctx:
    """A deduction context with the facts ` ( ctx -> ... ) ` proved."""

    def __init__(self, P, s, parent=None, parts=None):
        self.P, self.s, self.parent, self.facts = P, s, parent, {}
        if parts is not None:
            if len(parts) == 1:
                self.facts[parts[0]] = P.s("id", [], f"|- ( {s} -> {s} )")
            else:
                refs = (["simpl", "simpr"] if len(parts) == 2
                        else ["simp1", "simp2", "simp3"])
                for p, r in zip(parts, refs):
                    self.facts[p] = P.s(r, [], f"|- ( {s} -> {p} )")

    def sub(self, extra):
        c = Ctx(self.P, f"( {self.s} /\\ {extra} )", self)
        c.facts[extra] = self.P.s("simpr", [], f"|- ( {c.s} -> {extra} )")
        return c

    def has(self, rhs):
        return rhs in self.facts or (
            self.parent is not None and self.parent.has(rhs))

    def get(self, rhs):
        if rhs in self.facts:
            return self.facts[rhs]
        if self.parent is None:
            raise KeyError(f"{self.s} -> {rhs}")
        n = self.parent.get(rhs)
        self.add("adantr", [n], rhs)
        return self.facts[rhs]

    def add(self, ref, hyps, rhs):
        hs = [self.get(h) if " " in h else h for h in hyps]
        n = self.P.s(ref, hs, f"|- ( {self.s} -> {rhs} )")
        self.facts[rhs] = n
        return rhs

    def cl(self, ref, rhs, hyps=()):
        n = self.P.s(ref, list(hyps), f"|- {rhs}")
        return self.add("a1i", [n], rhs)

    def cj(self, parts):
        """A conjunction fact from facts, nested lists allowed."""
        ps = [self.cj(p) if isinstance(p, list) else p for p in parts]
        rhs = conj(ps)
        if not self.has(rhs):
            self.add({2: "jca", 3: "3jca"}[len(ps)], ps, rhs)
        return rhs

    def app(self, ref, parts, rhs, hyps=()):
        """Applies the closed theorem ` ref ` to facts ` parts ` (lists for
        nested conjunctions)."""
        ps = [self.cj(p) if isinstance(p, list) else p for p in parts]
        if not ps:
            return self.cl(ref, rhs, hyps)
        if len(ps) == 1:
            c = self.P.s(ref, list(hyps), f"|- ( {ps[0]} -> {rhs} )")
            return self.add("syl", [ps[0], c], rhs)
        c = self.P.s(ref, list(hyps), f"|- ( {conj(ps)} -> {rhs} )")
        r = {2: "syl2anc", 3: "syl3anc"}[len(ps)]
        return self.add(r, list(ps) + [c], rhs)

    def split(self, rhs):
        n = parse(rhs)
        if n[0] == "/\\":
            refs = ["simpld", "simprd"]
        else:
            assert n[0] == "an3"
            refs = ["simp1d", "simp2d", "simp3d"]
        out = []
        for r, c in zip(refs, n[2:]):
            self.add(r, [rhs], txt(c))
            out.append(txt(c))
        return out

    def inst(self, rhs, vals):
        cur = rhs
        for val in vals:
            n = parse(cur)
            assert n[0] == "ral"
            v, dom, body = n[2], txt(n[3]), n[4]
            new, e = weq(self.P, f"{v} = {val}", body, v, val)
            c = self.P.s("rspcv", [e],
                         f"|- ( {val} e. {dom} -> ( {cur} -> {new} ) )")
            self.add("sylc", [f"{val} e. {dom}", cur, c], new)
            cur = new
        return cur

    def fpw(self, a, b):
        cj = f"( {a} C_ {b} /\\ {a} e. Fin )"
        self.add("jca", [f"{a} C_ {b}", f"{a} e. Fin"], cj)
        e = self.P.s("elfpw", [],
                     f"|- ( {a} e. ( ~P {b} i^i Fin ) <-> {cj} )")
        return self.add("sylibr", [cj, e], f"{a} e. ( ~P {b} i^i Fin )")

    def unfpw(self, a, b):
        cj = f"( {a} C_ {b} /\\ {a} e. Fin )"
        e = self.P.s("elfpw", [],
                     f"|- ( {a} e. ( ~P {b} i^i Fin ) <-> {cj} )")
        self.add("sylib", [f"{a} e. ( ~P {b} i^i Fin )", e], cj)
        self.split(cj)

    def nn0(self, x, lvl="0"):
        """` x e. NN0 ` from ` x e. ( SForm `` lvl ) ` ."""
        rhs = f"{x} e. NN0"
        if not self.has(rhs):
            ss = f"( SForm ` {lvl} ) C_ NN0"
            if not self.has(ss):
                self.cl("sformss", ss)
            self.add("sseldd", [ss, f"{x} e. ( SForm ` {lvl} )"], rhs)
        return rhs


def rr(c, body, v, dom, ref="ralrimiva"):
    rhs = f"A. {v} e. {dom} {body}"
    p = c.parent
    n = c.P.s(ref, [c.get(body)], f"|- ( {p.s} -> {rhs} )")
    p.facts[rhs] = n
    return rhs


def mp(c, ref, parts, prems, concl):
    """Applies a rule ` ( parts -> ( prems -> concl ) ) ` in context."""
    pr = conj(prems)
    c.app(ref, parts, f"( {pr} -> {concl} )")
    if len(prems) > 1:
        c.add("jca", prems, pr)
    return c.add("mpd", [pr, f"( {pr} -> {concl} )"], concl)


def ex(c, prem, concl):
    """From ` ( ( c /\\ prem ) -> concl ) ` the fact ` ( prem -> concl ) `
    of the parent."""
    p = c.parent
    rhs = f"( {prem} -> {concl} )"
    p.facts[rhs] = c.P.s("ex", [c.get(concl)], f"|- ( {p.s} -> {rhs} )")
    return rhs


def dvs(t):
    words = set(t["concl"].split())
    for _, h in t["hyps"]:
        words.update(h.split())
    used = set(words)
    for st in t["steps"]:
        if len(st) > 3:
            used.update(st[3].split())
    bv = [v for v in BOUND if v in used]
    cv = sorted(v for v in words if re.fullmatch(r"[A-Z]", v))
    out = []
    if len(bv) > 1:
        out.append("$d " + " ".join(bv) + " $.")
    for b in bv:
        for v in cv:
            out.append(f"$d {b} {v} $.")
    return out


ALL = []


def thm(label, text, concl, steps, lean=None, module=MOD):
    if not concl.startswith("|- "):
        concl = "|- " + concl
    t = dict(label=label, lean=lean, module=module, text=text, hyps=[],
             concl=concl, steps=steps)
    t["dvlines"] = dvs(t)
    ALL.append(t)
    LEM[label] = concl[3:]
    return t


def stmt(c, rhs):
    return f"( {c.s} -> {rhs} )"


def fin(c, rhs):
    """The step proving ` rhs ` under the context of ` c ` ."""
    return c.get(rhs)


# 1. Images of sequents.

WR = W("R")


def lknrwfn():
    P = Pf()
    a = P.s("fvex", [], f"|- {FR('x')} e. _V")
    b = P.s("eqid", [], f"|- {WR} = {WR}")
    P.s("fnmpti", [a, b], f"|- {WR} Fn NN0")
    return thm(
        "lknrwfn",
        "The substitution ` R ` for free variables, as a function on codes "
        "of formulas, is a function on ` NN0 ` .",
        f"{WR} Fn NN0", P.steps)


def lknrwfv():
    P = Pf()
    a = P.s("fveq2", [], "|- ( x = A -> ( FFRewn ` x ) = ( FFRewn ` A ) )")
    a = P.s("fveq1d", [a], f"|- ( x = A -> {FR('x')} = {FR('A')} )")
    b = P.s("eqid", [], f"|- {WR} = {WR}")
    d = P.s("fvex", [], f"|- {FR('A')} e. _V")
    P.s("fvmpt", [a, b, d], f"|- ( A e. NN0 -> ( {WR} ` A ) = {FR('A')} )")
    return thm(
        "lknrwfv",
        "Value of the substitution ` R ` for free variables as a function "
        "on codes.",
        f"( A e. NN0 -> ( {WR} ` A ) = {FR('A')} )", P.steps)


def lknrwsn():
    P = Pf()
    H = "A e. NN0"
    c = Ctx(P, H, parts=[H])
    c.cl("lknrwfn", f"{WR} Fn NN0")
    e1 = f"{{ ( {WR} ` A ) }} = {IM('R', '{ A }')}"
    c.app("fnsnfv", [f"{WR} Fn NN0", H], e1)
    e2 = f"( {WR} ` A ) = {FR('A')}"
    c.app("lknrwfv", [H], e2)
    e3 = f"{{ ( {WR} ` A ) }} = {{ {FR('A')} }}"
    c.add("sneqd", [e2], e3)
    goal = f"{IM('R', '{ A }')} = {{ {FR('A')} }}"
    c.add("eqtr3d", [e1, e3], goal)
    return thm(
        "lknrwsn",
        "Image of a singleton sequent under the substitution ` R ` for "
        "free variables.",
        f"( {H} -> {goal} )", P.steps)


def lknrwpr():
    P = Pf()
    parts = ["A e. NN0", "B e. NN0"]
    H = conj(parts)
    c = Ctx(P, H, parts=parts)
    c.cl("lknrwfn", f"{WR} Fn NN0")
    X = "{ A , B }"
    e1 = f"{IM('R', X)} = {{ ( {WR} ` A ) , ( {WR} ` B ) }}"
    c.app("fnimapr", [f"{WR} Fn NN0", "A e. NN0", "B e. NN0"], e1)
    ea = f"( {WR} ` A ) = {FR('A')}"
    eb = f"( {WR} ` B ) = {FR('B')}"
    c.app("lknrwfv", ["A e. NN0"], ea)
    c.app("lknrwfv", ["B e. NN0"], eb)
    Y = f"{{ {FR('A')} , {FR('B')} }}"
    e2 = f"{{ ( {WR} ` A ) , ( {WR} ` B ) }} = {Y}"
    c.add("preq12d", [ea, eb], e2)
    goal = f"{IM('R', X)} = {Y}"
    c.add("eqtrd", [e1, e2], goal)
    return thm(
        "lknrwpr",
        "Image of a sequent of two formulas under the substitution ` R ` "
        "for free variables.",
        f"( {H} -> {goal} )", P.steps)


def lknrwun():
    P = Pf()
    H = "A e. NN0"
    c = Ctx(P, H, parts=[H])
    U = "( S u. { A } )"
    e1 = f"{IM('R', U)} = ( {IM('R', 'S')} u. {IM('R', '{ A }')} )"
    c.cl("imaundi", e1)
    e2 = f"{IM('R', '{ A }')} = {{ {FR('A')} }}"
    c.app("lknrwsn", [H], e2)
    e3 = (f"( {IM('R', 'S')} u. {IM('R', '{ A }')} ) = ( {IM('R', 'S')} u. "
          f"{{ {FR('A')} }} )")
    c.add("uneq2d", [e2], e3)
    goal = f"{IM('R', U)} = ( {IM('R', 'S')} u. {{ {FR('A')} }} )"
    c.add("eqtrd", [e1, e3], goal)
    return thm(
        "lknrwun",
        "Image of a sequent with one more formula under the substitution "
        "` R ` for free variables.",
        f"( {H} -> {goal} )", P.steps)


def lknrwss():
    P = Pf()
    SN = "( SForm ` N )"
    parts = [RM, f"S C_ {SN}"]
    H = conj(parts)
    c = Ctx(P, H, parts=parts)
    c.cl("lknrwfn", f"{WR} Fn NN0")
    c.app("fnfun", [f"{WR} Fn NN0"], f"Fun {WR}")
    c.app("fndm", [f"{WR} Fn NN0"], f"dom {WR} = NN0")
    c.cl("sformss", f"{SN} C_ NN0")
    c.add("sstrd", [f"S C_ {SN}", f"{SN} C_ NN0"], "S C_ NN0")
    c.add("sseqtrrd", ["S C_ NN0", f"dom {WR} = NN0"], f"S C_ dom {WR}")
    body = f"( {WR} ` y ) e. {SN}"
    al = f"A. y e. S {body}"
    bi = f"( {IM('R', 'S')} C_ {SN} <-> {al} )"
    c.app("funimass4", [f"Fun {WR}", f"S C_ dom {WR}"], bi)
    cy = c.sub("y e. S")
    cy.add("sseldd", [f"S C_ {SN}", "y e. S"], f"y e. {SN}")
    cy.add("sseldd", ["S C_ NN0", "y e. S"], "y e. NN0")
    e = f"( {WR} ` y ) = {FR('y')}"
    cy.app("lknrwfv", ["y e. NN0"], e)
    cy.app("ffrewncl", [f"y e. {SN}", RM], f"{FR('y')} e. {SN}")
    cy.add("eqeltrd", [e, f"{FR('y')} e. {SN}"], body)
    rr(cy, body, "y", "S")
    goal = f"{IM('R', 'S')} C_ {SN}"
    c.add("mpbird", [al, bi], goal)
    return thm(
        "lknrwss",
        "The image of a set of semiformulas of level ` N ` under a "
        "substitution ` R ` of closed terms for the free variables is a "
        "set of semiformulas of level ` N ` , by ~ ffrewncl .",
        f"( {H} -> {goal} )", P.steps)


def lknrwcl():
    P = Pf()
    parts = [RM, f"S e. {F}"]
    H = conj(parts)
    c = Ctx(P, H, parts=parts)
    c.unfpw("S", S0)
    X = IM("R", "S")
    c.app("lknrwss", [RM, f"S C_ {S0}"], f"{X} C_ {S0}")
    c.cl("lknrwfn", f"{WR} Fn NN0")
    c.app("fnfun", [f"{WR} Fn NN0"], f"Fun {WR}")
    c.app("imafi", [f"Fun {WR}", "S e. Fin"], f"{X} e. Fin")
    goal = c.fpw(X, S0)
    return thm(
        "lknrwcl",
        "The image of a sequent under a substitution ` R ` of closed "
        "terms for the free variables is a sequent.",
        f"( {H} -> {goal} )", P.steps)


def lknrwsh():
    P = Pf()
    SN = "( SForm ` N )"
    parts = [RM, f"S C_ {SN}"]
    H = conj(parts)
    c = Ctx(P, H, parts=parts)
    R1 = SP("R")
    W1 = W(R1)
    FS_ = '( FSh " S )'
    L = f"( {W1} \" {FS_} )"
    X = IM("R", "S")
    Rt = f"( FSh \" {X} )"
    c.cl("lknrwfn", f"{W1} Fn NN0")
    c.cl("lknrwfn", f"{WR} Fn NN0")
    c.cl("fshfn", "FSh Fn NN0")
    c.cl("sformss", f"{SN} C_ NN0")
    c.add("sstrd", [f"S C_ {SN}", f"{SN} C_ NN0"], "S C_ NN0")
    pr = f"( {FS_} C_ {SN} /\\ ( FNeg \" S ) C_ {SN} )"
    c.app("prvnleimsh", [f"S C_ {SN}"], pr)
    c.add("simpld", [pr], f"{FS_} C_ {SN}")
    c.add("sstrd", [f"{FS_} C_ {SN}", f"{SN} C_ NN0"], f"{FS_} C_ NN0")
    c.app("lknrwss", [RM, f"S C_ {SN}"], f"{X} C_ {SN}")
    c.add("sstrd", [f"{X} C_ {SN}", f"{SN} C_ NN0"], f"{X} C_ NN0")
    cy = c.sub("y e. _V")
    # Left side.
    E1 = f"E. z e. {FS_} ( {W1} ` z ) = y"
    b1 = f"( y e. {L} <-> {E1} )"
    cy.app("fvelimab", [f"{W1} Fn NN0", f"{FS_} C_ NN0"], b1)
    E2 = f"E. w e. S ( {W1} ` ( FSh ` w ) ) = y"
    h = P.s("fveqeq2", [], f"|- ( z = ( FSh ` w ) -> ( ( {W1} ` z ) = y "
            f"<-> ( {W1} ` ( FSh ` w ) ) = y ) )")
    b2 = f"( {E1} <-> {E2} )"
    cy.app("rexima", ["FSh Fn NN0", "S C_ NN0"], b2, hyps=[h])
    # Right side.
    E3 = f"E. z e. {X} ( FSh ` z ) = y"
    b3 = f"( y e. {Rt} <-> {E3} )"
    cy.app("fvelimab", ["FSh Fn NN0", f"{X} C_ NN0"], b3)
    E4 = f"E. w e. S ( FSh ` ( {WR} ` w ) ) = y"
    h = P.s("fveqeq2", [], f"|- ( z = ( {WR} ` w ) -> ( ( FSh ` z ) = y "
            f"<-> ( FSh ` ( {WR} ` w ) ) = y ) )")
    b4 = f"( {E3} <-> {E4} )"
    cy.app("rexima", [f"{WR} Fn NN0", "S C_ NN0"], b4, hyps=[h])
    # The middle.
    cw = cy.sub("w e. S")
    cw.add("sseldd", [f"S C_ {SN}", "w e. S"], f"w e. {SN}")
    cw.app("sformopshcl", [f"w e. {SN}"], f"( FSh ` w ) e. {SN}")
    cw.nn0("( FSh ` w )", "N")
    cw.nn0("w", "N")
    e1 = f"( {W1} ` ( FSh ` w ) ) = {FR('( FSh ` w )', R1)}"
    cw.app("lknrwfv", ["( FSh ` w ) e. NN0"], e1)
    e2 = f"{FR('( FSh ` w )', R1)} = ( FSh ` {FR('w')} )"
    cw.app("ffrewnfshsp", [f"w e. {SN}", RM], e2)
    e3 = f"( {WR} ` w ) = {FR('w')}"
    cw.app("lknrwfv", ["w e. NN0"], e3)
    e4 = f"( FSh ` ( {WR} ` w ) ) = ( FSh ` {FR('w')} )"
    cw.add("fveq2d", [e3], e4)
    e5 = f"( {W1} ` ( FSh ` w ) ) = ( FSh ` {FR('w')} )"
    cw.add("eqtrd", [e1, e2], e5)
    e6 = f"( {W1} ` ( FSh ` w ) ) = ( FSh ` ( {WR} ` w ) )"
    cw.add("eqtr4d", [e5, e4], e6)
    b5 = (f"( ( {W1} ` ( FSh ` w ) ) = y <-> ( FSh ` ( {WR} ` w ) ) = y )")
    cw.add("eqeq1d", [e6], b5)
    b6 = f"( {E2} <-> {E4} )"
    P_ = P.s("rexbidva", [cw.get(b5)], f"|- ( {cy.s} -> {b6} )")
    cy.facts[b6] = P_
    c1 = f"( y e. {L} <-> {E2} )"
    cy.add("bitrd", [b1, b2], c1)
    c2 = f"( y e. {L} <-> {E4} )"
    cy.add("bitrd", [c1, b6], c2)
    c3 = f"( y e. {Rt} <-> {E4} )"
    cy.add("bitrd", [b3, b4], c3)
    c4 = f"( y e. {L} <-> y e. {Rt} )"
    cy.add("bitr4d", [c2, c3], c4)
    # Remove the trivial hypothesis ` y e. _V ` .
    v = P.s("vex", [], "|- y e. _V")
    i = P.s("a1i", [v], f"|- ( {H} -> y e. _V )")
    m = P.s("mpdan", [i, cy.get(c4)], f"|- ( {H} -> {c4} )")
    c.facts[c4] = m
    goal = f"{L} = {Rt}"
    c.add("eqrdv", [c4], goal)
    return thm(
        "lknrwsh",
        "Substitution for free variables and the shift ` FSh ` of free "
        "variables commute on sets of semiformulas, when the substitution "
        "for the shifted formulas maps the variable 0 to itself and the "
        "others to the shifted terms, by ~ ffrewnfshsp .",
        f"( {H} -> {goal} )", P.steps)


PART1 = [lknrwfn, lknrwfv, lknrwsn, lknrwpr, lknrwun, lknrwss, lknrwcl,
         lknrwsh]
for _f in PART1:
    _f()


# 2. The rules of ` LKn ` are preserved by substitution.

def un1(c, X, A):
    """Fact ` ( W " ( X u. { A } ) ) = ( ( W " X ) u. { A' } ) ` ."""
    rhs = (f"{IM('R', f'( {X} u. {{ {A} }} )')} = ( {IM('R', X)} u. {{ "
           f"{FR(A)} }} )")
    c.app("lknrwun", [f"{A} e. NN0"], rhs)
    return rhs


def rmap(c):
    """Fact ` R e. ( NN0 ^m NN0 ) ` ."""
    rhs = "R e. ( NN0 ^m NN0 )"
    if not c.has(rhs):
        c.app("rznsmap", [RM], rhs)
    return rhs


def sncong(c, X, a, b, e):
    """From ` e : a = b ` , ` ( X u. { a } ) = ( X u. { b } ) ` ."""
    c.add("sneqd", [e], f"{{ {a} }} = {{ {b} }}")
    rhs = f"( {X} u. {{ {a} }} ) = ( {X} u. {{ {b} }} )"
    c.add("uneq2d", [f"{{ {a} }} = {{ {b} }}"], rhs)
    return rhs


def lknrwid():
    P = Pf()
    parts = [RM, f"A e. {S0}"]
    H = conj(parts)
    c = Ctx(P, H, parts=parts)
    NA = "( FNeg ` A )"
    c.nn0("A")
    c.app("sfnegcl", [f"A e. {S0}"], f"{NA} e. {S0}")
    c.nn0(NA)
    X = f"{{ A , {NA} }}"
    A1 = FR("A")
    e1 = f"{IM('R', X)} = {{ {A1} , {FR(NA)} }}"
    c.app("lknrwpr", ["A e. NN0", f"{NA} e. NN0"], e1)
    e2 = f"{FR(NA)} = ( FNeg ` {A1} )"
    c.app("ffrewnneg", [f"A e. {S0}", RM], e2)
    Y = f"{{ {A1} , ( FNeg ` {A1} ) }}"
    e3 = f"{{ {A1} , {FR(NA)} }} = {Y}"
    c.add("preq2d", [e2], e3)
    e4 = f"{IM('R', X)} = {Y}"
    c.add("eqtrd", [e1, e3], e4)
    c.app("ffrewncl", [f"A e. {S0}", RM], f"{A1} e. {S0}")
    c.app("lknid", [f"{A1} e. {S0}"], f"{Y} e. LKn")
    goal = f"{IM('R', X)} e. LKn"
    c.add("eqeltrd", [e4, f"{Y} e. LKn"], goal)
    return thm(
        "lknrwid",
        "The image of an axiom sequent ` { A , ( FNeg `` A ) } ` under a "
        "substitution for free variables is an axiom sequent, by "
        "~ ffrewnneg .  Lemma for ~ lknrw .",
        f"( {H} -> {goal} )", P.steps)


def lknrwtop():
    P = Pf()
    c = Ctx(P, RM, parts=[RM])
    rmap(c)
    c.cl("fctopnn0", "T.n e. NN0")
    e1 = f"{IM('R', '{ T.n }')} = {{ {FR('T.n')} }}"
    c.app("lknrwsn", ["T.n e. NN0"], e1)
    c.app("ffrewntop", ["R e. ( NN0 ^m NN0 )"], f"{FR('T.n')} = T.n")
    c.add("sneqd", [f"{FR('T.n')} = T.n"], f"{{ {FR('T.n')} }} = {{ T.n }}")
    e2 = f"{IM('R', '{ T.n }')} = {{ T.n }}"
    c.add("eqtrd", [e1, f"{{ {FR('T.n')} }} = {{ T.n }}"], e2)
    c.cl("lkntop", "{ T.n } e. LKn")
    goal = f"{IM('R', '{ T.n }')} e. LKn"
    c.add("eqeltrd", [e2, "{ T.n } e. LKn"], goal)
    return thm(
        "lknrwtop",
        "The image of the axiom sequent ` { T.n } ` under a substitution "
        "for free variables is derivable.  Lemma for ~ lknrw .",
        f"( {RM} -> {goal} )", P.steps)


def lknrwwk():
    P = Pf()
    parts = [RM, f"U e. {F}", "S C_ U"]
    H = conj(parts)
    c = Ctx(P, H, parts=parts)
    c.app("lknrwcl", [RM, f"U e. {F}"], f"{IM('R', 'U')} e. {F}")
    c.app("imass2", ["S C_ U"], f"{IM('R', 'S')} C_ {IM('R', 'U')}")
    prem = f"{IM('R', 'S')} e. LKn"
    c1 = c.sub(prem)
    goal = f"{IM('R', 'U')} e. LKn"
    c1.app("lknwk", [prem, f"{IM('R', 'U')} e. {F}",
                     f"{IM('R', 'S')} C_ {IM('R', 'U')}"], goal)
    ex(c1, prem, goal)
    return thm(
        "lknrwwk",
        "Weakening is preserved by substitution for free variables:  "
        "images preserve inclusion.  Lemma for ~ lknrw .",
        f"( {H} -> ( {prem} -> {goal} ) )", P.steps)


def bincase(label, op, k, two):
    P = Pf()
    AB = f"( A e. {S0} /\\ B e. {S0} )"
    parts = [RM, f"S e. {F}", AB]
    H = conj(parts)
    c = Ctx(P, H, parts=parts)
    c.split(AB)
    for v in "AB":
        c.nn0(v)
        c.app("ffrewncl", [f"{v} e. {S0}", RM], f"{FR(v)} e. {S0}")
        c.nn0(FR(v))
    rmap(c)
    A1, B1 = FR("A"), FR("B")
    WS = IM("R", "S")
    c.app("lknrwcl", [RM, f"S e. {F}"], f"{WS} e. {F}")
    if two:
        pre = [f"{IM('R', f'( S u. {{ {v} }} )')} e. LKn" for v in "AB"]
        new = []
        for v, p in zip("AB", pre):
            e = un1(c, "S", v)
            n = f"( {WS} u. {{ {FR(v)} }} ) e. LKn"
            new.append((e, p, n))
        prem = conj(pre)
        c1 = c.sub(prem)
        c1.split(prem)
        for e, p, n in new:
            c1.add("eqeltrrd", [e, p], n)
        prems = [n for _, _, n in new]
    else:
        X = "{ A , B }"
        prem = f"{IM('R', f'( S u. {X} )')} e. LKn"
        c1 = c.sub(prem)
        e1 = f"{IM('R', f'( S u. {X} )')} = ( {WS} u. {IM('R', X)} )"
        c1.cl("imaundi", e1)
        Y = f"{{ {A1} , {B1} }}"
        e2 = f"{IM('R', X)} = {Y}"
        c1.app("lknrwpr", ["A e. NN0", "B e. NN0"], e2)
        e3 = f"( {WS} u. {IM('R', X)} ) = ( {WS} u. {Y} )"
        c1.add("uneq2d", [e2], e3)
        e4 = f"{IM('R', f'( S u. {X} )')} = ( {WS} u. {Y} )"
        c1.add("eqtrd", [e1, e3], e4)
        n = f"( {WS} u. {Y} ) e. LKn"
        c1.add("eqeltrrd", [e4, prem], n)
        prems = [n]
    C1 = f"( {A1} {op} {B1} )"
    out = f"( {WS} u. {{ {C1} }} ) e. LKn"
    mp(c1, "lkn" + k, [f"{WS} e. {F}", f"{A1} e. {S0}", f"{B1} e. {S0}"],
       prems, out)
    C = f"( A {op} B )"
    c1.app(f"fc{k}nn0", ["A e. NN0", "B e. NN0"], f"{C} e. NN0")
    e5 = un1(c1, "S", C)
    e6 = f"{FR(C)} = {C1}"
    c1.app(f"ffrewn{k}", ["R e. ( NN0 ^m NN0 )", ["A e. NN0", "B e. NN0"],
                          [f"{A1} e. NN0", f"{B1} e. NN0"]], e6)
    e7 = sncong(c1, WS, FR(C), C1, e6)
    e8 = f"{IM('R', f'( S u. {{ {C} }} )')} = ( {WS} u. {{ {C1} }} )"
    c1.add("eqtrd", [e5, e7], e8)
    goal = f"{IM('R', f'( S u. {{ {C} }} )')} e. LKn"
    c1.add("eqeltrd", [e8, out], goal)
    ex(c1, prem, goal)
    word = "disjunction" if k == "or" else "conjunction"
    return thm(
        label,
        f"The {word} rule of ~ df-lkn is preserved by substitution for "
        f"free variables, by ~ ffrewn{k} .  Lemma for ~ lknrw .",
        f"( {H} -> ( {prem} -> {goal} ) )", P.steps)


def lknrwcut():
    P = Pf()
    ST = f"( S e. {F} /\\ T e. {F} )"
    parts = [RM, ST, f"A e. {S0}"]
    H = conj(parts)
    c = Ctx(P, H, parts=parts)
    c.split(ST)
    NA = "( FNeg ` A )"
    c.nn0("A")
    c.app("sfnegcl", [f"A e. {S0}"], f"{NA} e. {S0}")
    c.nn0(NA)
    A1 = FR("A")
    c.app("ffrewncl", [f"A e. {S0}", RM], f"{A1} e. {S0}")
    WS, WT = IM("R", "S"), IM("R", "T")
    c.app("lknrwcl", [RM, f"S e. {F}"], f"{WS} e. {F}")
    c.app("lknrwcl", [RM, f"T e. {F}"], f"{WT} e. {F}")
    p1 = f"{IM('R', '( S u. { A } )')} e. LKn"
    p2 = f"{IM('R', f'( T u. {{ {NA} }} )')} e. LKn"
    prem = conj([p1, p2])
    c1 = c.sub(prem)
    c1.split(prem)
    e1 = un1(c1, "S", "A")
    n1 = f"( {WS} u. {{ {A1} }} ) e. LKn"
    c1.add("eqeltrrd", [e1, p1], n1)
    e2 = un1(c1, "T", NA)
    e3 = f"{FR(NA)} = ( FNeg ` {A1} )"
    c1.app("ffrewnneg", [f"A e. {S0}", RM], e3)
    e4 = sncong(c1, WT, FR(NA), f"( FNeg ` {A1} )", e3)
    e5 = (f"{IM('R', f'( T u. {{ {NA} }} )')} = ( {WT} u. {{ ( FNeg ` "
          f"{A1} ) }} )")
    c1.add("eqtrd", [e2, e4], e5)
    n2 = f"( {WT} u. {{ ( FNeg ` {A1} ) }} ) e. LKn"
    c1.add("eqeltrrd", [e5, p2], n2)
    out = f"( {WS} u. {WT} ) e. LKn"
    mp(c1, "lkncut", [f"{WS} e. {F}", f"{WT} e. {F}", f"{A1} e. {S0}"],
       [n1, n2], out)
    e6 = f"{IM('R', '( S u. T )')} = ( {WS} u. {WT} )"
    c1.cl("imaundi", e6)
    goal = f"{IM('R', '( S u. T )')} e. LKn"
    c1.add("eqeltrd", [e6, out], goal)
    ex(c1, prem, goal)
    return thm(
        "lknrwcut",
        "The cut rule of ~ df-lkn is preserved by substitution for free "
        "variables, by ~ ffrewnneg .  Lemma for ~ lknrw .",
        f"( {H} -> ( {prem} -> {goal} ) )", P.steps)


def term1(c, u):
    """From ` u e. ( STerm `` 0 ) ` , ` u e. ( STerm `` 1 ) ` ."""
    P = c.P
    a = P.s("1nn0", [], "|- 1 e. NN0")
    b = P.s("elnn0uz", [], "|- ( 1 e. NN0 <-> 1 e. ( ZZ>= ` 0 ) )")
    d = P.s("mpbi", [a, b], "|- 1 e. ( ZZ>= ` 0 )")
    z = P.s("0nn0", [], "|- 0 e. NN0")
    m = P.s("stermmono", [], "|- ( ( 0 e. NN0 /\\ 1 e. ( ZZ>= ` 0 ) ) -> "
            f"{T0} C_ ( STerm ` 1 ) )")
    f = P.s("mp2an", [z, d, m], f"|- {T0} C_ ( STerm ` 1 )")
    c.add("a1i", [f], f"{T0} C_ ( STerm ` 1 )")
    c.add("sseldd", [f"{T0} C_ ( STerm ` 1 )", f"{u} e. {T0}"],
          f"{u} e. ( STerm ` 1 )")


def lknrwex():
    P = Pf()
    AU = f"( A e. {S1} /\\ U e. {T0} )"
    parts = [RM, f"S e. {F}", AU]
    H = conj(parts)
    c = Ctx(P, H, parts=parts)
    c.split(AU)
    c.nn0("A", "1")
    A1 = FR("A")
    U1 = "( ( TFRewn ` R ) ` U )"
    c.app("ffrewncl", [f"A e. {S1}", RM], f"{A1} e. {S1}")
    c.nn0(A1, "1")
    c.app("tfrewncl", [f"U e. {T0}", RM], f"{U1} e. {T0}")
    WS = IM("R", "S")
    c.app("lknrwcl", [RM, f"S e. {F}"], f"{WS} e. {F}")
    B = "( 0 ( FSubst ` A ) U )"
    B1 = f"( 0 ( FSubst ` {A1} ) {U1} )"
    term1(c, "U")
    c.cl("0nn0", "0 e. NN0")
    c.app("sformopsubstcl", [f"A e. {S1}", "U e. ( STerm ` 1 )",
                             "0 e. NN0"], f"{B} e. {S1}")
    c.nn0(B, "1")
    prem = f"{IM('R', f'( S u. {{ {B} }} )')} e. LKn"
    c1 = c.sub(prem)
    e1 = un1(c1, "S", B)
    e2 = f"{FR(B)} = {B1}"
    c1.app("ffrewnfsb", [f"A e. {S1}", RM, ["U e. ( STerm ` 1 )",
                                           "0 e. NN0"]], e2)
    e3 = sncong(c1, WS, FR(B), B1, e2)
    e4 = f"{IM('R', f'( S u. {{ {B} }} )')} = ( {WS} u. {{ {B1} }} )"
    c1.add("eqtrd", [e1, e3], e4)
    n1 = f"( {WS} u. {{ {B1} }} ) e. LKn"
    c1.add("eqeltrrd", [e4, prem], n1)
    E1 = f"( E.n ` {A1} )"
    out = f"( {WS} u. {{ {E1} }} ) e. LKn"
    mp(c1, "lknexn", [f"{WS} e. {F}", f"{A1} e. {S1}", f"{U1} e. {T0}"],
       [n1], out)
    E = "( E.n ` A )"
    c1.app("fcexnn0", ["A e. NN0"], f"{E} e. NN0")
    e5 = un1(c1, "S", E)
    e6 = f"{FR(E)} = {E1}"
    c1.app("ffrewnex0", [RM, "A e. NN0", f"{A1} e. NN0"], e6)
    e7 = sncong(c1, WS, FR(E), E1, e6)
    e8 = f"{IM('R', f'( S u. {{ {E} }} )')} = ( {WS} u. {{ {E1} }} )"
    c1.add("eqtrd", [e5, e7], e8)
    goal = f"{IM('R', f'( S u. {{ {E} }} )')} e. LKn"
    c1.add("eqeltrd", [e8, out], goal)
    ex(c1, prem, goal)
    return thm(
        "lknrwex",
        "The existential rule of ~ df-lkn is preserved by substitution for "
        "free variables:  the witness ` U ` becomes "
        "` ( ( TFRewn `` R ) `` U ) ` , by ~ ffrewnfsb .  Lemma for "
        "~ lknrw .",
        f"( {H} -> ( {prem} -> {goal} ) )", P.steps)


def lknrwal():
    P = Pf()
    parts = [RM, f"S e. {F}", f"A e. {S1}"]
    H = conj(parts)
    c = Ctx(P, H, parts=parts)
    c.unfpw("S", S0)
    c.nn0("A", "1")
    A1 = FR("A")
    c.app("ffrewncl", [f"A e. {S1}", RM], f"{A1} e. {S1}")
    c.nn0(A1, "1")
    R1 = SP("R")
    W1 = W(R1)
    RM1 = f"{R1} : NN0 --> {T0}"
    c.app("ffrewnspf", [RM], RM1)
    WS = IM("R", "S")
    c.app("lknrwcl", [RM, f"S e. {F}"], f"{WS} e. {F}")
    G = SUBF("A")
    FS_ = '( FSh " S )'
    pre = f"( {FS_} u. {{ {G} }} )"
    prem = f"( {W1} \" {pre} ) e. LKn"
    # The premise formula is a natural number.
    c.app("sformopshcl", [f"A e. {S1}"], f"( FSh ` A ) e. {S1}")
    c.cl("1nn0", "1 e. NN0")
    c.cl("0nn0", "0 e. NN0")
    c.app("stermfvar", ["1 e. NN0", "0 e. NN0"],
          "( FVar ` 0 ) e. ( STerm ` 1 )")
    c.app("sformopsubstcl", [f"( FSh ` A ) e. {S1}",
                             "( FVar ` 0 ) e. ( STerm ` 1 )", "0 e. NN0"],
          f"{G} e. {S1}")
    c.nn0(G, "1")
    c1 = c.sub(prem)
    e1 = (f"( {W1} \" {pre} ) = ( ( {W1} \" {FS_} ) u. {{ {FR(G, R1)} }} )")
    c1.app("lknrwun", [f"{G} e. NN0"], e1)
    e2 = f"( {W1} \" {FS_} ) = ( FSh \" {WS} )"
    c1.app("lknrwsh", [RM, f"S C_ {S0}"], e2)
    G1 = SUBF(A1)
    e3 = f"{FR(G, R1)} = {G1}"
    c1.app("ffrewnfsbsp", [f"A e. {S1}", RM], e3)
    c1.add("sneqd", [e3], f"{{ {FR(G, R1)} }} = {{ {G1} }}")
    e4 = (f"( ( {W1} \" {FS_} ) u. {{ {FR(G, R1)} }} ) = ( ( FSh \" {WS} ) "
          f"u. {{ {G1} }} )")
    c1.add("uneq12d", [e2, f"{{ {FR(G, R1)} }} = {{ {G1} }}"], e4)
    e5 = f"( {W1} \" {pre} ) = ( ( FSh \" {WS} ) u. {{ {G1} }} )"
    c1.add("eqtrd", [e1, e4], e5)
    n1 = f"( ( FSh \" {WS} ) u. {{ {G1} }} ) e. LKn"
    c1.add("eqeltrrd", [e5, prem], n1)
    E1 = f"( A.n ` {A1} )"
    out = f"( {WS} u. {{ {E1} }} ) e. LKn"
    mp(c1, "lknal", [f"{WS} e. {F}", f"{A1} e. {S1}"], [n1], out)
    E = "( A.n ` A )"
    c1.app("fcalnn0", ["A e. NN0"], f"{E} e. NN0")
    e6 = un1(c1, "S", E)
    e7 = f"{FR(E)} = {E1}"
    c1.app("ffrewnal0", [RM, "A e. NN0", f"{A1} e. NN0"], e7)
    e8 = sncong(c1, WS, FR(E), E1, e7)
    e9 = f"{IM('R', f'( S u. {{ {E} }} )')} = ( {WS} u. {{ {E1} }} )"
    c1.add("eqtrd", [e6, e8], e9)
    goal = f"{IM('R', f'( S u. {{ {E} }} )')} e. LKn"
    c1.add("eqeltrd", [e9, out], goal)
    ex(c1, prem, goal)
    return thm(
        "lknrwal",
        "The universal rule of ~ df-lkn is preserved by substitution for "
        "free variables:  the premise is substituted with "
        "` ( ( FVar `` 0 ) Consn ( TSh o. R ) ) ` , which fixes the "
        "eigenvariable, by ~ lknrwsh and ~ ffrewnfsbsp .  Lemma for "
        "~ lknrw .",
        f"( {H} -> ( {prem} -> {goal} ) )", P.steps)


PART2 = [lknrwid, lknrwtop, lknrwwk,
         lambda: bincase("lknrwor", "\\/n", "or", False),
         lambda: bincase("lknrwan", "/\\n", "an", True),
         lknrwcut, lknrwex, lknrwal]
for _f in PART2:
    _f()


# Rule induction.

DSET = f"{{ z | A. r e. {M} {IM('r', 'z')} e. LKn }}"
DL = f"( {DSET} i^i LKn )"
RMr = f"r : NN0 --> {T0}"


def Dp(X, r="r"):
    return f"A. r e. {M} {IM('r', X)} e. LKn"


def lknrwel():
    P = Pf()
    s1 = P.s("elin", [], f"|- ( X e. {DL} <-> ( X e. {DSET} /\\ X e. LKn ) )")
    _, h = weq(P, "z = X", parse(Dp("z")), "z", "X")
    s2 = P.s("elabg", [h], f"|- ( X e. LKn -> ( X e. {DSET} <-> {Dp('X')} "
             ") )")
    s3 = P.s("pm5.32ri", [s2], f"|- ( ( X e. {DSET} /\\ X e. LKn ) <-> ( "
             f"{Dp('X')} /\\ X e. LKn ) )")
    P.s("bitri", [s1, s3], f"|- ( X e. {DL} <-> ( {Dp('X')} /\\ X e. LKn ) )")
    return thm(
        "lknrwel",
        "Membership in the class of derivable sequents all of whose images "
        "under substitutions for free variables are derivable, used for "
        "the rule induction in ~ lknrwind .",
        f"( X e. {DL} <-> ( {Dp('X')} /\\ X e. LKn ) )", P.steps)


def lknrwind():
    P = Pf()
    base = Ctx(P, "T.", parts=["T."])
    eM = P.s("elmap", [P.s("fvex", [], f"|- {T0} e. _V"),
                       P.s("nn0ex", [], "|- NN0 e. _V")],
             f"|- ( r e. {M} <-> {RMr} )")
    els = {}

    def el(X):
        if X not in els:
            els[X] = P.s("lknrwel", [], f"|- ( {X} e. {DL} <-> ( {Dp(X)} "
                         f"/\\ {X} e. LKn ) )")
        return els[X]

    def GL(X):
        return f"( {Dp(X)} /\\ {X} e. LKn )"

    def rctx(c):
        cr = c.sub(f"r e. {M}")
        cr.add("sylib", [f"r e. {M}", eM], RMr)
        return cr

    def ingl(c, X):
        c.add("jca", [Dp(X), f"{X} e. LKn"], GL(X))
        return c.add("sylibr", [GL(X), el(X)], f"{X} e. {DL}")

    def dimp(c, lemma, parts, pres, post):
        cr = rctx(c)
        ps = [f"{IM('r', X)} e. LKn" for X in pres]
        q = f"{IM('r', post)} e. LKn"
        imp = f"( {conj(ps)} -> {q} )"
        cr.app(lemma, parts, imp)
        if len(pres) == 1:
            rhs = f"( {Dp(pres[0])} -> {Dp(post)} )"
            c.facts[rhs] = P.s("ralimdva", [cr.get(imp)],
                               f"|- ( {c.s} -> {rhs} )")
            return rhs
        a = P.s("ralimdva", [cr.get(imp)], f"|- ( {c.s} -> ( A. r e. {M} "
                f"{conj(ps)} -> {Dp(post)} ) )")
        D1, D2 = Dp(pres[0]), Dp(pres[1])
        e = P.s("r19.26", [], f"|- ( A. r e. {M} {conj(ps)} <-> ( {D1} /\\ "
                f"{D2} ) )")
        e = P.s("bicomi", [e], f"|- ( ( {D1} /\\ {D2} ) <-> A. r e. {M} "
                f"{conj(ps)} )")
        rhs = f"( ( {D1} /\\ {D2} ) -> {Dp(post)} )"
        c.facts[rhs] = P.s("biimtrid", [e, a], f"|- ( {c.s} -> {rhs} )")
        return rhs

    def combine(c, dimp_, limp, pres, post):
        rhs = f"( {conj([f'{X} e. {DL}' for X in pres])} -> {post} e. {DL} )"
        if len(pres) == 1:
            X = pres[0]
            a = f"( {GL(X)} -> {GL(post)} )"
            c.add("anim12d", [dimp_, limp], a)
            bb = P.s("imbi12i", [el(X), el(post)], f"|- ( {rhs} <-> {a} )")
            return c.add("sylibr", [a, bb], rhs)
        X, Y = pres
        a = (f"( ( ( {Dp(X)} /\\ {Dp(Y)} ) /\\ ( {X} e. LKn /\\ {Y} e. LKn "
             f") ) -> {GL(post)} )")
        c.add("anim12d", [dimp_, limp], a)
        b4 = P.s("an4", [], f"|- ( ( {GL(X)} /\\ {GL(Y)} ) <-> ( ( {Dp(X)} "
                 f"/\\ {Dp(Y)} ) /\\ ( {X} e. LKn /\\ {Y} e. LKn ) ) )")
        b = f"( ( {GL(X)} /\\ {GL(Y)} ) -> {GL(post)} )"
        c.add("biimtrid", [b4, a], b)
        ab = P.s("anbi12i", [el(X), el(Y)], f"|- ( ( {X} e. {DL} /\\ {Y} e. "
                 f"{DL} ) <-> ( {GL(X)} /\\ {GL(Y)} ) )")
        bb = P.s("imbi12i", [ab, el(post)], f"|- ( {rhs} <-> {b} )")
        return c.add("sylibr", [b, bb], rhs)

    # Axioms.
    c = base.sub(f"p e. {S0}")
    X = "{ p , ( FNeg ` p ) }"
    cr = rctx(c)
    cr.app("lknrwid", [RMr, f"p e. {S0}"], f"{IM('r', X)} e. LKn")
    rr(cr, f"{IM('r', X)} e. LKn", "r", M)
    c.app("lknid", [f"p e. {S0}"], f"{X} e. LKn")
    aid = rr(c, ingl(c, X), "p", S0)
    X = "{ T.n }"
    cr = rctx(base)
    cr.app("lknrwtop", [RMr], f"{IM('r', X)} e. LKn")
    rr(cr, f"{IM('r', X)} e. LKn", "r", M)
    base.cl("lkntop", f"{X} e. LKn")
    atop = ingl(base, X)
    # Weakening.
    st = f"( s e. {DL} /\\ t e. {F} )"
    c = base.sub(st)
    c.split(st)
    c.add("sylib", [f"s e. {DL}", el("s")], GL("s"))
    c.split(GL("s"))
    c2 = c.sub("s C_ t")
    tc = f"( t e. {F} /\\ s C_ t )"
    cw = base.sub(tc)
    cw.split(tc)
    d = dimp(cw, "lknrwwk", [RMr, f"t e. {F}", "s C_ t"], ["s"], "t")
    c2.add("jca", [f"t e. {F}", "s C_ t"], tc)
    c2.add("syl2anc", [c2.get("T."), tc, cw.get(d)], d)
    c2.add("mpd", [Dp("s"), d], Dp("t"))
    c2.app("lknwk", ["s e. LKn", f"t e. {F}", "s C_ t"], "t e. LKn")
    ingl(c2, "t")
    wk = ex(c2, "s C_ t", f"t e. {DL}")
    awk = f"A. s e. {DL} A. t e. {F} {wk}"
    base.facts[awk] = P.s("ralrimivva", [c.get(wk)], f"|- ( T. -> {awk} )")
    # The rules for a sequent ` s ` .
    cs = base.sub(f"s e. {F}")
    pq = f"( p e. {S0} /\\ q e. {S0} )"
    c = cs.sub(pq)
    c.split(pq)
    pre, post = "( s u. { p , q } )", "( s u. { ( p \\/n q ) } )"
    d = dimp(c, "lknrwor", [RMr, f"s e. {F}", [f"p e. {S0}", f"q e. {S0}"]],
             [pre], post)
    l = f"( {pre} e. LKn -> {post} e. LKn )"
    c.app("lknor", [f"s e. {F}", f"p e. {S0}", f"q e. {S0}"], l)
    xo = combine(c, d, l, [pre], post)
    p1, p2 = "( s u. { p } )", "( s u. { q } )"
    post = "( s u. { ( p /\\n q ) } )"
    d = dimp(c, "lknrwan", [RMr, f"s e. {F}", [f"p e. {S0}", f"q e. {S0}"]],
             [p1, p2], post)
    l = f"( ( {p1} e. LKn /\\ {p2} e. LKn ) -> {post} e. LKn )"
    c.app("lknan", [f"s e. {F}", f"p e. {S0}", f"q e. {S0}"], l)
    xa = combine(c, d, l, [p1, p2], post)
    c.add("jca", [xo, xa], f"( {xo} /\\ {xa} )")
    bc = f"A. p e. {S0} A. q e. {S0} ( {xo} /\\ {xa} )"
    cs.facts[bc] = P.s("ralrimivva", [c.get(f"( {xo} /\\ {xa} )")],
                       f"|- ( {cs.s} -> {bc} )")
    # Quantifiers.
    c = cs.sub(f"p e. {S1}")
    pre = "( ( FSh \" s ) u. { ( 0 ( FSubst ` ( FSh ` p ) ) ( FVar ` 0 ) ) } )"
    post = "( s u. { ( A.n ` p ) } )"
    Dk = f"A. k e. {M} {IM('k', pre)} e. LKn"
    _, h = weq(P, "r = k", parse(f"{IM('r', pre)} e. LKn"), "r", "k")
    cb = P.s("cbvralvw", [h], f"|- ( {Dp(pre)} <-> {Dk} )")
    c1 = c.sub(Dk)
    cr = rctx(c1)
    r1 = SP("r")
    cr.app("ffrewnspf", [RMr], f"{r1} : NN0 --> {T0}")
    e1 = P.s("elmap", [P.s("fvex", [], f"|- {T0} e. _V"),
                       P.s("nn0ex", [], "|- NN0 e. _V")],
             f"|- ( {r1} e. {M} <-> {r1} : NN0 --> {T0} )")
    cr.add("sylibr", [f"{r1} : NN0 --> {T0}", e1], f"{r1} e. {M}")
    got = cr.inst(Dk, [r1])
    q = f"{IM('r', post)} e. LKn"
    mp(cr, "lknrwal", [RMr, f"s e. {F}", f"p e. {S1}"], [got], q)
    rr(cr, q, "r", M)
    dk = ex(c1, Dk, Dp(post))
    d = f"( {Dp(pre)} -> {Dp(post)} )"
    c.add("biimtrid", [cb, dk], d)
    l = f"( {pre} e. LKn -> {post} e. LKn )"
    c.app("lknal", [f"s e. {F}", f"p e. {S1}"], l)
    xal = combine(c, d, l, [pre], post)
    cu = c.sub(f"u e. {T0}")
    pre = "( s u. { ( 0 ( FSubst ` p ) u ) } )"
    post = "( s u. { ( E.n ` p ) } )"
    d = dimp(cu, "lknrwex", [RMr, f"s e. {F}", [f"p e. {S1}", f"u e. {T0}"]],
             [pre], post)
    l = f"( {pre} e. LKn -> {post} e. LKn )"
    cu.app("lknexn", [f"s e. {F}", f"p e. {S1}", f"u e. {T0}"], l)
    xex = rr(cu, combine(cu, d, l, [pre], post), "u", T0)
    c.add("jca", [xal, xex], f"( {xal} /\\ {xex} )")
    cc = rr(c, f"( {xal} /\\ {xex} )", "p", S1)
    # Cut.
    tp = f"( t e. {F} /\\ p e. {S0} )"
    c = cs.sub(tp)
    c.split(tp)
    p1, p2 = "( s u. { p } )", "( t u. { ( FNeg ` p ) } )"
    post = "( s u. t )"
    d = dimp(c, "lknrwcut", [RMr, [f"s e. {F}", f"t e. {F}"], f"p e. {S0}"],
             [p1, p2], post)
    l = f"( ( {p1} e. LKn /\\ {p2} e. LKn ) -> {post} e. LKn )"
    c.app("lkncut", [f"s e. {F}", f"t e. {F}", f"p e. {S0}"], l)
    xc = combine(c, d, l, [p1, p2], post)
    dc = f"A. t e. {F} A. p e. {S0} {xc}"
    cs.facts[dc] = P.s("ralrimivva", [c.get(xc)], f"|- ( {cs.s} -> {dc} )")
    cs.add("3jca", [bc, cc, dc], f"( {bc} /\\ {cc} /\\ {dc} )")
    rules = rr(cs, f"( {bc} /\\ {cc} /\\ {dc} )", "s", F)
    base.add("3jca", [aid, atop, awk], f"( {aid} /\\ {atop} /\\ {awk} )")
    prem = f"( ( {aid} /\\ {atop} /\\ {awk} ) /\\ {rules} )"
    base.add("jca", [f"( {aid} /\\ {atop} /\\ {awk} )", rules], prem)
    ind = " ".join(DSET if w == "D" else w for w in lem("lknind2").split())
    assert ind == f"( {prem} -> LKn C_ {DSET} )", (ind, prem)
    goal = f"LKn C_ {DSET}"
    base.app("lknind2", [prem], goal)
    P.s("mptru", [base.get(goal)], f"|- {goal}")
    return thm(
        "lknrwind",
        "Every derivable sequent ~ df-lkn has derivable images under all "
        "substitutions of closed terms for the free variables.  The proof "
        "is by the rule induction ~ lknind2 , with one lemma for each "
        "rule.  Lemma for ~ lknrw .", goal, P.steps)


def lknrw():
    P = Pf()
    parts = ["S e. LKn", RM]
    H = conj(parts)
    c = Ctx(P, H, parts=parts)
    c.cl("lknrwind", f"LKn C_ {DSET}")
    c.add("sseldd", [f"LKn C_ {DSET}", "S e. LKn"], f"S e. {DSET}")
    _, h = weq(P, "z = S", parse(Dp("z")), "z", "S")
    bi = f"( S e. {DSET} <-> {Dp('S')} )"
    c.app("elabg", ["S e. LKn"], bi, hyps=[h])
    c.add("mpbid", [f"S e. {DSET}", bi], Dp("S"))
    e = P.s("elmap", [P.s("fvex", [], f"|- {T0} e. _V"),
                      P.s("nn0ex", [], "|- NN0 e. _V")],
            f"|- ( R e. {M} <-> {RM} )")
    c.add("sylibr", [RM, e], f"R e. {M}")
    goal = c.inst(Dp("S"), ["R"])
    return thm(
        "lknrw",
        "Derivable sequents are closed under substitution for free "
        "variables:  the image of a derivable sequent ` S ` under a "
        "substitution ` R ` of closed terms for the free variables is "
        "derivable.",
        f"( {H} -> {goal} )", P.steps, lean="LK.Derivation.rewrite")


for _f in [lknrwel, lknrwind, lknrw]:
    _f()


# 3. Derivations are closed under the shift.

def lknrwimaeq():
    P = Pf()
    parts = ["F Fn NN0", "G Fn NN0", "S C_ NN0"]
    H = conj(parts)
    c = Ctx(P, H, parts=parts)
    al = "A. y e. S ( F ` y ) = ( G ` y )"
    bi = f"( ( F |` S ) = ( G |` S ) <-> {al} )"
    c.app("fvreseq", [["F Fn NN0", "G Fn NN0"], "S C_ NN0"], bi)
    c1 = c.sub(al)
    c1.add("mpbird", [al, bi], "( F |` S ) = ( G |` S )")
    c1.add("rneqd", ["( F |` S ) = ( G |` S )"],
           "ran ( F |` S ) = ran ( G |` S )")
    d1 = P.s("df-ima", [], '|- ( F " S ) = ran ( F |` S )')
    d2 = P.s("df-ima", [], '|- ( G " S ) = ran ( G |` S )')
    c1.cl("df-ima", '( F " S ) = ran ( F |` S )')
    c1.cl("df-ima", '( G " S ) = ran ( G |` S )')
    goal = '( F " S ) = ( G " S )'
    c1.add("3eqtr4d", ["ran ( F |` S ) = ran ( G |` S )",
                       '( F " S ) = ran ( F |` S )',
                       '( G " S ) = ran ( G |` S )'], goal)
    del d1, d2
    ex(c1, al, goal)
    return thm(
        "lknrwimaeq",
        "Two functions on ` NN0 ` that agree on a set ` S ` of natural "
        "numbers have the same image of ` S ` .",
        f"( {H} -> ( {al} -> {goal} ) )", P.steps)


def lknrwfsh():
    P = Pf()
    H = "S e. LKn"
    c = Ctx(P, H, parts=[H])
    K = "( k e. NN0 |-> ( FVar ` ( k + 1 ) ) )"
    WK = W(K)
    c.cl("ffrewnshf", f"{K} : NN0 --> {T0}")
    c.app("lknrw", [H, f"{K} : NN0 --> {T0}"], f"{IM(K, 'S')} e. LKn")
    c.app("lknsf", [H], f"S C_ {S0}")
    c.cl("sformss", f"{S0} C_ NN0")
    c.add("sstrd", [f"S C_ {S0}", f"{S0} C_ NN0"], "S C_ NN0")
    c.cl("fshfn", "FSh Fn NN0")
    c.cl("lknrwfn", f"{WK} Fn NN0")
    cy = c.sub("y e. S")
    cy.add("sseldd", [f"S C_ {S0}", "y e. S"], f"y e. {S0}")
    cy.nn0("y")
    e1 = f"( FSh ` y ) = {FR('y', K)}"
    cy.app("ffrewnfsh", [f"y e. {S0}"], e1)
    e2 = f"( {WK} ` y ) = {FR('y', K)}"
    cy.app("lknrwfv", ["y e. NN0"], e2)
    e3 = f"( FSh ` y ) = ( {WK} ` y )"
    cy.add("eqtr4d", [e1, e2], e3)
    al = rr(cy, e3, "y", "S")
    goal0 = f"( FSh \" S ) = {IM(K, 'S')}"
    c.app("lknrwimaeq", ["FSh Fn NN0", f"{WK} Fn NN0", "S C_ NN0"],
          f"( {al} -> {goal0} )")
    c.add("mpd", [al, f"( {al} -> {goal0} )"], goal0)
    goal = '( FSh " S ) e. LKn'
    c.add("eqeltrd", [goal0, f"{IM(K, 'S')} e. LKn"], goal)
    return thm(
        "lknrwfsh",
        "Derivable sequents are closed under the shift ` FSh ` of free "
        "variables, by ~ lknrw and ~ ffrewnfsh .",
        f"( {H} -> {goal} )", P.steps, lean="LK.Derivation.shift")


for _f in [lknrwimaeq, lknrwfsh]:
    _f()


# 4. Formulas without free variables are fixed by substitutions.

import agent_gtcl as GT  # noqa: E402
import agent_gfsc as GF  # noqa: E402

for _l in ["tfrewnbvar", "tfrewnfvar", "tfrewnzero", "tfrewnone",
           "tfrewnpln", "tfrewnmun", "tcfvareq", "tcplneq", "tcmuneq",
           "tshfvar", "tshbvar", "tshpln", "tshmun", "stermoptshcl",
           "stermelnn0", "stermdm", "peano2nn0"]:
    GT.LEM[_l] = lem(_l)


def lknrwtfix():
    S = GT.Steps()
    TF = "( TFRewn ` R )"
    ph = "( ( A e. ( STerm ` N ) /\\ ( TSh ` A ) = A ) /\\ R e. V )"
    base = GT.Ctx(S, ph)
    base.add("af", "simpl", "", "( A e. ( STerm ` N ) /\\ ( TSh ` A ) = A )")
    base.add("as", "simpld", base.get("af"), "A e. ( STerm ` N )")
    base.add("fx", "simprd", base.get("af"), "( TSh ` A ) = A")
    base.add("rv", "simpr", "", "R e. V")
    GT.ap(base, "stermdm", ["as"], key="n", A="A", N="N")
    Pt = ("imp", ("eq", ("fv", "TSh", "t"), "t"),
          ("eq", ("fv", ("fv", "TFRewn", "R"), "t"), "t"))

    def px(X):
        return GT.R(GT.sub(Pt, {"t": X}))

    def a1(c, X, st):
        return S.add("a1d", st, f"( {c.s} -> {px(X)} )")

    def bv(c):
        e = GT.ap(c, "tfrewnbvar", ["rv", "a0"], S="R", A="a")
        return a1(c, "( BVar ` a )", e)

    def fv(c):
        X = "( FVar ` a )"
        a1_ = GT.p1(c, "a")
        e1 = GT.ap(c, "tshfvar", ["a0"], A="a")
        b1 = S.add("eqeq1d", e1, f"( {c.s} -> ( ( TSh ` {X} ) = {X} <-> "
                   f"( FVar ` ( a + 1 ) ) = {X} ) )")
        b2 = GT.ap(c, "tcfvareq", [a1_, "a0"], A="( a + 1 )", B="a")
        b3 = S.add("bitrd", f"{b1} {b2}")
        r = S.add("nn0red", c.get("a0"), f"( {c.s} -> a e. RR )")
        lt = S.via("syl", r, "ltp1", "( a e. RR -> a < ( a + 1 ) )")
        ne = S.add("gtned", f"{r} {lt}", f"( {c.s} -> ( a + 1 ) =/= a )")
        nq = S.add("neneqd", ne, f"( {c.s} -> -. ( a + 1 ) = a )")
        n = S.add("mtbird", f"{nq} {b3}")
        return S.add("pm2.21d", n, f"( {c.s} -> {px(X)} )")

    def const(lab, X):
        def f(c):
            e = GT.ap(c, lab, ["rv"], S="R")
            return a1(c, X, e)
        return f

    def op(o, k):
        def f(c):
            X = f"( a {o} b )"
            tree = GT.sub(Pt, {"t": X})

            def body(d):
                ha, hb = GT.shn0(d, "a"), GT.shn0(d, "b")
                l1 = GT.ap(d, f"tsh{k}", ["a0", "b0"], A="a", B="b")
                e2 = S.add("eqtr3d", f"{l1} {d.get('h')}")
                bi = GT.ap(d, f"tc{k}eq", [S.add("jca", f"{d.get(ha)} "
                                                 f"{d.get(hb)}"),
                                           S.add("jca", f"{d.get('a0')} "
                                                 f"{d.get('b0')}")],
                           A="( TSh ` a )", B="( TSh ` b )", C="a", D="b")
                cj = S.add("mpbid", f"{e2} {bi}")
                fa = S.add("simpld", cj)
                fb = S.add("simprd", cj)
                ia = S.add("mpd", f"{fa} {d.get('pa')}")
                ib = S.add("mpd", f"{fb} {d.get('pb')}")
                l2 = GT.ap(d, f"tfrewn{k}", ["rv", "a0", "b0"], S="R",
                           A="a", B="b")
                l3 = S.add("oveq12d", f"{ia} {ib}",
                           f"( {d.s} -> ( ( {TF} ` a ) {o} ( {TF} ` b ) ) "
                           f"= {X} )")
                return S.add("eqtrd", f"{l2} {l3}")
            return GF.intro(c, tree, body)
        return f

    cases = dict(bv=bv, fv=fv, zero=const("tfrewnzero", "0n"),
                 one=const("tfrewnone", "1n"), pln=op("+n", "pln"),
                 mun=op(".n", "mun"))
    st = GT.induct(S, base, "N", Pt, cases, "A", base.get("as"))
    S.add("mpd", f"{base.get('fx')} {st}")
    return thm(
        "lknrwtfix",
        "A semiterm without free variables, that is a semiterm fixed by "
        "the shift ` TSh ` , is not changed by substitution for free "
        "variables.  Proved by structural induction with ~ stermind .",
        f"( {ph} -> ( {TF} ` A ) = A )", S.steps)


for _l in ["fceqeq", "fcneeq", "fclteq", "fcnlteq", "fcaneq", "fcoreq",
           "fcaleq", "fcexeq", "ffrewneq", "ffrewnne", "ffrewnlt",
           "ffrewnnlt", "ffrewnan", "ffrewnor", "ffrewnal0", "ffrewnex0",
           "ffrewntop", "ffrewnbot", "rznsmap", "stermoptshcl",
           "stermelnn0", "sformopshcl", "sfnegdm", "peano2nn0"]:
    GF.LEM[_l] = lem(_l)


def lknrwffix():
    S = GF.Steps()
    AF = "( A e. ( SForm ` N ) /\\ ( FSh ` A ) = A )"
    ph = f"( {AF} /\\ {RM} )"
    base = GT.Ctx(S, ph)
    base.add("af", "simpl", "", AF)
    base.add("fA", "simpld", base.get("af"), "A e. ( SForm ` N )")
    base.add("fx", "simprd", base.get("af"), "( FSh ` A ) = A")
    base.add("rm", "simpr", "", RM)
    GF.ap(base, "sfnegdm", ["fA"], key="nN", A="A", N="N")
    GF.fnn0(base, "A", "N", "fA", "A0")
    GF.ap(base, "rznsmap", ["rm"], key="rv", S="R", L="0")
    P = ("imp", ("eq", ("fv", "FSh", "y"), "y"),
         ("eq", ("fv", ("fv", "FFRewn", "y"), "R"), "y"))
    I = GF.Ind(S, P)
    INJ = {"eq": "fceqeq", "ne": "fcneeq", "lt": "fclteq",
           "nlt": "fcnlteq", "an": "fcaneq", "or": "fcoreq",
           "al": "fcaleq", "ex": "fcexeq"}

    def frnn0(d, v, e):
        """` ( X ` R ) e. NN0 ` from ` e : ( X ` R ) = v ` ."""
        return S.add("eqeltrd", f"{e} {d.get(v + '0')}")

    def atom(c, k, o):
        X = f"( a {o} b )"

        def body(d):
            sh = []
            for v in "ab":
                GF.ap(d, "stermoptshcl", ["s" + v], key="ts" + v, A=v,
                      N="n")
                sh.append(GF.tnn0(d, f"( TSh ` {v} )", "n", "ts" + v,
                                  "t0" + v))
            l1 = GF.ap(d, f"fsh{k}", [["a0", "b0"], sh], A="a", B="b")
            e2 = S.add("eqtr3d", f"{l1} {d.get('h')}")
            bi = GF.ap(d, INJ[k], [sh, ["a0", "b0"]], A="( TSh ` a )",
                       B="( TSh ` b )", C="a", D="b")
            cj = S.add("mpbid", f"{e2} {bi}")
            fx = {"a": S.add("simpld", cj), "b": S.add("simprd", cj)}
            ts, t0 = [], []
            for v in "ab":
                f = GF.ap(d, "lknrwtfix", [[d.get("s" + v), fx[v]], "rv"],
                          A=v, N="n", V="( NN0 ^m NN0 )")
                ts.append(f)
                t0.append(frnn0(d, v, f))
            l2 = GF.ap(d, f"ffrewn{k}", ["rv", ["a0", "b0"], t0], S="R",
                       A="a", B="b")
            TF = "( TFRewn ` R )"
            l3 = S.add("oveq12d", " ".join(ts),
                       f"( {d.s} -> ( ( {TF} ` a ) {o} ( {TF} ` b ) ) "
                       f"= {X} )")
            return S.add("eqtrd", f"{l2} {l3}")
        return GF.intro(c, I.px("n", X), body)

    def const(c, k, X):
        def body(d):
            return GF.ap(d, f"ffrewn{k}", ["rv"], S="R")
        return GF.intro(c, I.px("n", X), body)

    def bin_(c, k, o):
        X = f"( a {o} b )"

        def body(d):
            sh = []
            for v in "ab":
                GF.ap(d, "sformopshcl", ["f" + v], key="F" + v, A=v, N="n")
                sh.append(GF.fnn0(d, f"( FSh ` {v} )", "n", "F" + v,
                                  "F0" + v))
            l1 = GF.ap(d, f"fsh{k}", [["a0", "b0"], sh], A="a", B="b")
            e2 = S.add("eqtr3d", f"{l1} {d.get('h')}")
            bi = GF.ap(d, INJ[k], [sh, ["a0", "b0"]], A="( FSh ` a )",
                       B="( FSh ` b )", C="a", D="b")
            cj = S.add("mpbid", f"{e2} {bi}")
            fx = {"a": S.add("simpld", cj), "b": S.add("simprd", cj)}
            ih, t0 = [], []
            for v in "ab":
                i = S.add("mpd", f"{fx[v]} {d.get('p' + v)}")
                ih.append(i)
                t0.append(frnn0(d, v, i))
            l2 = GF.ap(d, f"ffrewn{k}", ["rv", ["a0", "b0"], t0], S="R",
                       A="a", B="b")
            l3 = S.add("oveq12d", " ".join(ih),
                       f"( {d.s} -> ( {FR('a')} {o} {FR('b')} ) = {X} )")
            return S.add("eqtrd", f"{l2} {l3}")
        return GF.intro(c, I.px("n", X), body)

    def quant(c, k, q, sk):
        X = f"( {q} ` a )"
        N1 = "( n + 1 )"

        def body(d):
            GF.ap(d, "sformopshcl", ["fa"], key="Fa", A="a", N=N1)
            f0 = GF.fnn0(d, "( FSh ` a )", N1, "Fa", "F0a")
            l1 = GF.ap(d, f"fsh{k}", ["a0", f0], A="a")
            e2 = S.add("eqtr3d", f"{l1} {d.get('h')}")
            bi = GF.ap(d, INJ[k], [[f0, "a0"]], A="( FSh ` a )", B="a")
            fx = S.add("mpbid", f"{e2} {bi}")
            i = S.add("mpd", f"{fx} {d.get('pa')}")
            t0 = frnn0(d, "a", i)
            l2 = GF.ap(d, f"ffrewn{k}0", ["rm", "a0", t0], S="R", A="a")
            l3 = S.add("fveq2d", i, f"( {d.s} -> ( {q} ` {FR('a')} ) = "
                       f"{X} )")
            return S.add("eqtrd", f"{l2} {l3}")
        return GF.intro(c, I.px("n", X), body)

    st = I.run(base, dict(atom=atom, const=const, bin=bin_, quant=quant),
               "N", "A", "nN", "fA", "A0")
    S.add("mpd", f"{base.get('fx')} {st}")
    return thm(
        "lknrwffix",
        "A semiformula without free variables, that is a semiformula fixed "
        "by the shift ` FSh ` , is not changed by substitution of closed "
        "terms for free variables.  Proved by structural induction with "
        "~ sformind , using that ` FSh ` commutes with the constructors, "
        "which are one-to-one, and ~ lknrwtfix for the terms.",
        f"( {ph} -> {FR('A')} = A )", S.steps)


lknrwtfix()
GF.LEM["lknrwtfix"] = LEM["lknrwtfix"]
lknrwffix()


# 5. Provability is closed under substitution for free variables.

SENT = f"{{ p e. {S0} | ( FSh ` p ) = p }}"
NS = '( FNeg " S )'


def sentss(c, X):
    """From ` X C_ Sentn ` , ` X C_ ( SForm `` 0 ) ` and ` X C_ NN0 ` ."""
    P = c.P
    d = P.s("df-sentn", [], f"|- Sentn = {SENT}")
    r = P.s("ssrab2", [], f"|- {SENT} C_ {S0}")
    e = P.s("eqsstri", [d, r], f"|- Sentn C_ {S0}")
    c.add("a1i", [e], f"Sentn C_ {S0}")
    c.add("sstrd", [f"{X} C_ Sentn", f"Sentn C_ {S0}"], f"{X} C_ {S0}")
    c.cl("sformss", f"{S0} C_ NN0")
    c.add("sstrd", [f"{X} C_ {S0}", f"{S0} C_ NN0"], f"{X} C_ NN0")


def prvnrwneg():
    P = Pf()
    parts = [RM, "S C_ Sentn"]
    H = conj(parts)
    c = Ctx(P, H, parts=parts)
    sentss(c, "S")
    I_ = "( _I |` NN0 )"
    c.cl("fnegfn", "FNeg Fn NN0")
    c.cl("lknrwfn", f"{WR} Fn NN0")
    c.cl("fnresi", f"{I_} Fn NN0")
    # The negations are natural numbers.
    cx = c.sub(f"y e. {NS}")
    ex_ = "E. p e. S ( FNeg ` p ) = y"
    bi = f"( y e. {NS} <-> {ex_} )"
    cx.app("fvelimab", ["FNeg Fn NN0", "S C_ NN0"], bi)
    cx.add("mpbid", [f"y e. {NS}", bi], ex_)
    cp = cx.sub("p e. S").sub("( FNeg ` p ) = y")
    cp.add("sseldd", [f"S C_ {S0}", "p e. S"], f"p e. {S0}")
    cp.app("sfnegnn0", [f"p e. {S0}"], "( FNeg ` p ) e. NN0")
    cp.add("eqeltrrd", ["( FNeg ` p ) = y", "( FNeg ` p ) e. NN0"],
           "y e. NN0")
    cx.facts["y e. NN0"] = P.s("r19.29a", [cp.get("y e. NN0"), cx.get(ex_)],
                               f"|- ( {cx.s} -> y e. NN0 )")
    i = ex(cx, f"y e. {NS}", "y e. NN0")
    c.add("ssrdv", [i], f"{NS} C_ NN0")
    # Pointwise the substitution is the identity on the negations.
    cp = c.sub("p e. S")
    cp.add("sseldd", ["S C_ Sentn", "p e. S"], "p e. Sentn")
    cj = f"( p e. {S0} /\\ ( FSh ` p ) = p )"
    b = P.s("rznsentel", [], f"|- ( p e. Sentn <-> {cj} )")
    cp.add("sylib", ["p e. Sentn", b], cj)
    cp.split(cj)
    NP = "( FNeg ` p )"
    cp.app("sfnegnn0", [f"p e. {S0}"], f"{NP} e. NN0")
    e1 = f"( {WR} ` {NP} ) = {FR(NP)}"
    cp.app("lknrwfv", [f"{NP} e. NN0"], e1)
    e2 = f"{FR(NP)} = ( FNeg ` {FR('p')} )"
    cp.app("ffrewnneg", [f"p e. {S0}", RM], e2)
    e3 = f"{FR('p')} = p"
    cp.app("lknrwffix", [cj, RM], e3)
    e4 = f"( FNeg ` {FR('p')} ) = {NP}"
    cp.add("fveq2d", [e3], e4)
    e5 = f"( {WR} ` {NP} ) = {NP}"
    cp.add("3eqtrd", [e1, e2, e4], e5)
    e6 = f"( {I_} ` {NP} ) = {NP}"
    cp.app("fvresi", [f"{NP} e. NN0"], e6)
    body = f"( {WR} ` {NP} ) = ( {I_} ` {NP} )"
    cp.add("eqtr4d", [e5, e6], body)
    al = rr(cp, body, "p", "S")
    ALY = f"A. y e. {NS} ( {WR} ` y ) = ( {I_} ` y )"
    _, h = weq(P, f"y = {NP}", parse(f"( {WR} ` y ) = ( {I_} ` y )"), "y",
               NP)
    bi = f"( {ALY} <-> {al} )"
    c.app("ralima", ["FNeg Fn NN0", "S C_ NN0"], bi, hyps=[h])
    c.add("mpbird", [al, bi], ALY)
    e7 = f"{IM('R', NS)} = ( {I_} \" {NS} )"
    c.app("lknrwimaeq", [f"{WR} Fn NN0", f"{I_} Fn NN0", f"{NS} C_ NN0"],
          f"( {ALY} -> {e7} )")
    c.add("mpd", [ALY, f"( {ALY} -> {e7} )"], e7)
    e8 = f"( {I_} \" {NS} ) = {NS}"
    c.app("resiima", [f"{NS} C_ NN0"], e8)
    goal = f"{IM('R', NS)} = {NS}"
    c.add("eqtrd", [e7, e8], goal)
    return thm(
        "prvnrwneg",
        "The negations of a set of sentences are fixed by a substitution "
        "of closed terms for the free variables, by ~ lknrwffix .",
        f"( {H} -> {goal} )", P.steps)


def unprv(c, T, A):
    """From the fact ` T |-n A ` : the context with ` s ` a finite subset
    of ` T ` and the derivable sequent, and the existential fact."""
    P = c.P
    rel = P.s("prvnrel", [], "|- Rel |-n")
    cj = f"( {T} e. _V /\\ {A} e. _V )"
    c.app("brrelex12i", [f"{T} |-n {A}"], cj, hyps=[rel])
    c.split(cj)
    PI = f"( ~P {T} i^i Fin )"
    Q = f'( ( FNeg " s ) u. {{ {A} }} ) e. LKn'
    exq = f"E. s e. {PI} {Q}"
    bi = f"( {T} |-n {A} <-> {exq} )"
    c.app("prvnbr", [f"{T} e. _V", f"{A} e. _V"], bi)
    c.add("mpbid", [f"{T} |-n {A}", bi], exq)
    c1 = c.sub(f"s e. {PI}").sub(Q)
    c1.unfpw("s", T)
    return c1, exq, Q


def reprv(c, c1, exq, T, B):
    """Closes ` T |-n B ` from the fact ` ( ( FNeg " s ) u. { B } ) e. LKn `
    in ` c1 ` ."""
    P = c.P
    PI = f"( ~P {T} i^i Fin )"
    Q = f'( ( FNeg " s ) u. {{ {B} }} ) e. LKn'
    ex2 = f"E. s e. {PI} {Q}"
    c1.app("rspe", [f"s e. {PI}", Q], ex2)
    c1.cl("fvex", f"{B} e. _V")
    bi = f"( {T} |-n {B} <-> {ex2} )"
    c1.app("prvnbr", [f"{T} e. _V", f"{B} e. _V"], bi)
    goal = f"{T} |-n {B}"
    c1.add("mpbird", [ex2, bi], goal)
    n = P.s("r19.29a", [c1.get(goal), c.get(exq)], f"|- ( {c.s} -> {goal} )")
    c.facts[goal] = n
    return goal


def prvnrw():
    P = Pf()
    parts = ["T C_ Sentn", RM, "T |-n A"]
    H = conj(parts)
    c = Ctx(P, H, parts=parts)
    c.app("prvnsf", ["T |-n A"], f"A e. {S0}")
    c.nn0("A")
    c1, exq, Q = unprv(c, "T", "A")
    c1.add("sstrd", ["s C_ T", "T C_ Sentn"], "s C_ Sentn")
    SEQ = '( ( FNeg " s ) u. { A } )'
    c1.app("lknrw", [Q, RM], f"{IM('R', SEQ)} e. LKn")
    ns = '( FNeg " s )'
    e1 = f"{IM('R', SEQ)} = ( {IM('R', ns)} u. {{ {FR('A')} }} )"
    c1.app("lknrwun", ["A e. NN0"], e1)
    e2 = f"{IM('R', ns)} = {ns}"
    c1.app("prvnrwneg", [RM, "s C_ Sentn"], e2)
    e3 = (f"( {IM('R', ns)} u. {{ {FR('A')} }} ) = ( {ns} u. {{ {FR('A')} "
          "} )")
    c1.add("uneq1d", [e2], e3)
    e4 = f"{IM('R', SEQ)} = ( {ns} u. {{ {FR('A')} }} )"
    c1.add("eqtrd", [e1, e3], e4)
    c1.add("eqeltrrd", [e4, f"{IM('R', SEQ)} e. LKn"],
           f"( {ns} u. {{ {FR('A')} }} ) e. LKn")
    goal = reprv(c, c1, exq, "T", FR("A"))
    return thm(
        "prvnrw",
        "Provability from a theory of sentences is closed under "
        "substitution of closed terms for the free variables:  the "
        "negated axioms of a derivation are sentences, fixed by the "
        "substitution by ~ prvnrwneg , and the derivable sequent is "
        "mapped to a derivable sequent by ~ lknrw .",
        f"( {H} -> {goal} )", P.steps)


for _f in [prvnrwneg, prvnrw]:
    _f()


# 6. Generalization on any free variable.

def MI(i="I"):
    """The renaming of free variables that moves ` i ` to 0 and shifts the
    others, ` fun x |-> if x = m then 0 else x + 1 ` in Foundation."""
    return (f"( k e. NN0 |-> if ( k = {i} , ( FVar ` 0 ) , ( FVar ` ( k + "
            "1 ) ) ) )")


def mimap(c, i="I"):
    """Facts ` MI : NN0 --> ( STerm `` 0 ) ` and ` ( MI `` i ) = ( FVar
    `` 0 ) ` from ` i e. NN0 ` ."""
    P = c.P
    Mi = MI(i)
    z = P.s("0nn0", [], "|- 0 e. NN0")
    sf = P.s("stermfvar", [], f"|- ( ( 0 e. NN0 /\\ 0 e. NN0 ) -> ( FVar ` 0 "
             f") e. {T0} )")
    f0 = P.s("mp2an", [z, z, sf], f"|- ( FVar ` 0 ) e. {T0}")
    pk = P.s("peano2nn0", [], "|- ( k e. NN0 -> ( k + 1 ) e. NN0 )")
    sk = P.s("stermfvar", [], f"|- ( ( 0 e. NN0 /\\ ( k + 1 ) e. NN0 ) -> ( "
             f"FVar ` ( k + 1 ) ) e. {T0} )")
    fk = P.s("sylancr", [z, pk, sk], f"|- ( k e. NN0 -> ( FVar ` ( k + 1 ) "
             f") e. {T0} )")
    IF = f"if ( k = {i} , ( FVar ` 0 ) , ( FVar ` ( k + 1 ) ) )"
    ic = P.s("ifcl", [], f"|- ( ( ( FVar ` 0 ) e. {T0} /\\ ( FVar ` ( k + "
             f"1 ) ) e. {T0} ) -> {IF} e. {T0} )")
    h = P.s("sylancr", [f0, fk, ic], f"|- ( k e. NN0 -> {IF} e. {T0} )")
    eq = P.s("eqid", [], f"|- {Mi} = {Mi}")
    fm = P.s("fmpti", [eq, h], f"|- {Mi} : NN0 --> {T0}")
    c.add("a1i", [fm], f"{Mi} : NN0 --> {T0}")
    ci = Ctx(P, f"{i} e. NN0", parts=[f"{i} e. NN0"])
    ck = ci.sub(f"k = {i}")
    ck.app("iftrue", [f"k = {i}"], f"{IF} = ( FVar ` 0 )")
    ci.cl("fvex", "( FVar ` 0 ) e. _V")
    goal = f"( {Mi} ` {i} ) = ( FVar ` 0 )"
    ci.add("fvmptd2", [eq, ck.get(f"{IF} = ( FVar ` 0 )"), f"{i} e. NN0",
                       "( FVar ` 0 ) e. _V"], goal)
    c.add("syl", [f"{i} e. NN0", ci.get(goal)], goal)
    return Mi


def prvnrwgen():
    P = Pf()
    AF = f"( A e. {S1} /\\ ( FSh ` A ) = A )"
    parts = ["T C_ Sentn", AF, "I e. NN0"]
    H = conj(parts)
    c = Ctx(P, H, parts=parts)
    c.split(AF)
    Mi = mimap(c)
    RMi = f"{Mi} : NN0 --> {T0}"
    G = "( 0 ( FSubst ` A ) ( FVar ` I ) )"
    prem = f"T |-n {G}"
    c1 = c.sub(prem)
    c1.app("prvnrw", ["T C_ Sentn", RMi, prem], f"T |-n {FR(G, Mi)}")
    c1.cl("1nn0", "1 e. NN0")
    c1.cl("0nn0", "0 e. NN0")
    c1.app("stermfvar", ["1 e. NN0", "I e. NN0"],
           "( FVar ` I ) e. ( STerm ` 1 )")
    TF = f"( ( TFRewn ` {Mi} ) ` ( FVar ` I ) )"
    e1 = f"{FR(G, Mi)} = ( 0 ( FSubst ` {FR('A', Mi)} ) {TF} )"
    c1.app("ffrewnfsb", [f"A e. {S1}", RMi, ["( FVar ` I ) e. ( STerm ` 1 )",
                                            "0 e. NN0"]], e1)
    e2 = f"{FR('A', Mi)} = A"
    c1.app("lknrwffix", [AF, RMi], e2)
    c1.app("rznsmap", [RMi], f"{Mi} e. ( NN0 ^m NN0 )")
    e3 = f"{TF} = ( {Mi} ` I )"
    c1.app("tfrewnfvar", [f"{Mi} e. ( NN0 ^m NN0 )", "I e. NN0"], e3)
    e4 = f"{TF} = ( FVar ` 0 )"
    c1.add("eqtrd", [e3, f"( {Mi} ` I ) = ( FVar ` 0 )"], e4)
    c1.add("eqcomd", ["( FSh ` A ) = A"], "A = ( FSh ` A )")
    e5 = f"{FR('A', Mi)} = ( FSh ` A )"
    c1.add("eqtrd", [e2, "A = ( FSh ` A )"], e5)
    e6 = f"( FSubst ` {FR('A', Mi)} ) = ( FSubst ` ( FSh ` A ) )"
    c1.add("fveq2d", [e5], e6)
    c1.add("eqidd", [], "0 = 0")
    G1 = SUBF("A")
    e7 = f"( 0 ( FSubst ` {FR('A', Mi)} ) {TF} ) = {G1}"
    c1.add("oveq123d", [e6, "0 = 0", e4], e7)
    e8 = f"{FR(G, Mi)} = {G1}"
    c1.add("eqtrd", [e1, e7], e8)
    bi = f"( T |-n {FR(G, Mi)} <-> T |-n {G1} )"
    c1.add("breq2d", [e8], bi)
    c1.add("mpbid", [f"T |-n {FR(G, Mi)}", bi], f"T |-n {G1}")
    goal = "T |-n ( A.n ` A )"
    c1.app("prvnqgen", ["T C_ Sentn", f"A e. {S1}", f"T |-n {G1}"], goal)
    ex(c1, prem, goal)
    return thm(
        "prvnrwgen",
        "Generalization on any free variable for a theory of sentences:  "
        "if the instance of a formula ` A ` without free variables at the "
        "free variable ` ( FVar `` I ) ` is provable, so is "
        "` ( A.n `` A ) ` .  The substitution that moves the variable "
        "` I ` to 0 and shifts the others turns the instance into the "
        "premise of ~ prvnqgen , by ~ prvnrw , ~ ffrewnfsb and "
        "~ lknrwffix .",
        f"( {H} -> ( {prem} -> {goal} ) )", P.steps)


prvnrwgen()


# 7. Generalization on a free variable that does not occur.

def negss(c, X):
    """From ` X C_ ( SForm `` 0 ) ` , ` ( FNeg " X ) C_ ( SForm `` 0 ) `
    and ` ( FNeg " X ) C_ NN0 ` ."""
    P = c.P
    NX = f'( FNeg " {X} )'
    c.cl("fnegfn", "FNeg Fn NN0")
    if not c.has(f"{S0} C_ NN0"):
        c.cl("sformss", f"{S0} C_ NN0")
    c.add("sstrd", [f"{X} C_ {S0}", f"{S0} C_ NN0"], f"{X} C_ NN0")
    cx = c.sub(f"y e. {NX}")
    ex_ = f"E. q e. {X} ( FNeg ` q ) = y"
    bi = f"( y e. {NX} <-> {ex_} )"
    cx.app("fvelimab", ["FNeg Fn NN0", f"{X} C_ NN0"], bi)
    cx.add("mpbid", [f"y e. {NX}", bi], ex_)
    cp = cx.sub(f"q e. {X}").sub("( FNeg ` q ) = y")
    cp.add("sseldd", [f"{X} C_ {S0}", f"q e. {X}"], f"q e. {S0}")
    cp.app("sfnegcl", [f"q e. {S0}"], f"( FNeg ` q ) e. {S0}")
    cp.add("eqeltrrd", ["( FNeg ` q ) = y", f"( FNeg ` q ) e. {S0}"],
           f"y e. {S0}")
    cx.facts[f"y e. {S0}"] = P.s("r19.29a", [cp.get(f"y e. {S0}"),
                                            cx.get(ex_)],
                                f"|- ( {cx.s} -> y e. {S0} )")
    i = ex(cx, f"y e. {NX}", f"y e. {S0}")
    c.add("ssrdv", [i], f"{NX} C_ {S0}")
    c.add("sstrd", [f"{NX} C_ {S0}", f"{S0} C_ NN0"], f"{NX} C_ NN0")
    return NX


def prvnrwnegsh():
    P = Pf()
    AL = f"A. w e. S {FR('w')} = ( FSh ` w )"
    parts = [RM, f"S C_ {S0}", AL]
    H = conj(parts)
    c = Ctx(P, H, parts=parts)
    negss(c, "S")
    c.cl("lknrwfn", f"{WR} Fn NN0")
    c.cl("fshfn", "FSh Fn NN0")
    cp = c.sub("p e. S")
    cp.add("sseldd", [f"S C_ {S0}", "p e. S"], f"p e. {S0}")
    NP = "( FNeg ` p )"
    cp.app("sfnegnn0", [f"p e. {S0}"], f"{NP} e. NN0")
    e1 = f"( {WR} ` {NP} ) = {FR(NP)}"
    cp.app("lknrwfv", [f"{NP} e. NN0"], e1)
    e2 = f"{FR(NP)} = ( FNeg ` {FR('p')} )"
    cp.app("ffrewnneg", [f"p e. {S0}", RM], e2)
    e3 = f"{FR('p')} = ( FSh ` p )"
    cp.inst(AL, ["p"])
    e4 = f"( FNeg ` {FR('p')} ) = ( FNeg ` ( FSh ` p ) )"
    cp.add("fveq2d", [e3], e4)
    e5 = f"( FSh ` {NP} ) = ( FNeg ` ( FSh ` p ) )"
    cp.app("sfnegopsh", [f"p e. {S0}"], e5)
    body = f"( {WR} ` {NP} ) = ( FSh ` {NP} )"
    e6 = f"( {WR} ` {NP} ) = ( FNeg ` ( FSh ` p ) )"
    cp.add("3eqtrd", [e1, e2, e4], e6)
    cp.add("eqtr4d", [e6, e5], body)
    al = rr(cp, body, "p", "S")
    ALY = f"A. y e. {NS} ( {WR} ` y ) = ( FSh ` y )"
    _, h = weq(P, f"y = {NP}", parse(f"( {WR} ` y ) = ( FSh ` y )"), "y", NP)
    bi = f"( {ALY} <-> {al} )"
    c.app("ralima", ["FNeg Fn NN0", "S C_ NN0"], bi, hyps=[h])
    c.add("mpbird", [al, bi], ALY)
    goal = f"{IM('R', NS)} = ( FSh \" {NS} )"
    c.app("lknrwimaeq", [f"{WR} Fn NN0", "FSh Fn NN0", f"{NS} C_ NN0"],
          f"( {ALY} -> {goal} )")
    c.add("mpd", [ALY, f"( {ALY} -> {goal} )"], goal)
    return thm(
        "prvnrwnegsh",
        "If a substitution ` R ` for free variables acts on each member "
        "of a set ` S ` of formulas as the shift ` FSh ` , it acts on "
        "their negations as the shift, by ~ sfnegopsh .",
        f"( {H} -> {goal} )", P.steps)


def prvnrwnv():
    P = Pf()
    TX = f"( T C_ Sentn /\\ X C_ {S0} )"
    AI = f"( A e. {S1} /\\ I e. NN0 )"
    Mi = MI("I")
    AL = f"A. w e. X {FR('w', Mi)} = ( FSh ` w )"
    FA = f"{FR('A', Mi)} = ( FSh ` A )"
    NV = f"( {AL} /\\ {FA} )"
    parts = [TX, AI, NV]
    H = conj(parts)
    c = Ctx(P, H, parts=parts)
    for x in parts:
        c.split(x)
    mimap(c)
    RMi = f"{Mi} : NN0 --> {T0}"
    U = "( T u. X )"
    sentss(c, "T")
    c.add("unssd", [f"T C_ {S0}", f"X C_ {S0}"], f"{U} C_ {S0}")
    G = "( 0 ( FSubst ` A ) ( FVar ` I ) )"
    prem = f"{U} |-n {G}"
    c1 = c.sub(prem)
    c1.cl("1nn0", "1 e. NN0")
    c1.cl("0nn0", "0 e. NN0")
    c1.app("stermfvar", ["1 e. NN0", "I e. NN0"],
           "( FVar ` I ) e. ( STerm ` 1 )")
    c1.app("sformopsubstcl", [f"A e. {S1}", "( FVar ` I ) e. ( STerm ` 1 )",
                              "0 e. NN0"], f"{G} e. {S1}")
    c1.nn0(G, "1")
    c2, exq, Q = unprv(c1, U, G)
    c2.add("sstrd", [f"s C_ {U}", f"{U} C_ {S0}"], f"s C_ {S0}")
    # Every member of ` s ` is shifted by the substitution.
    cp = c2.sub("p e. s")
    cp.add("sseldd", [f"s C_ {U}", "p e. s"], f"p e. {U}")
    body = f"{FR('p', Mi)} = ( FSh ` p )"
    ct = cp.sub("p e. T")
    ct.add("sseldd", ["T C_ Sentn", "p e. T"], "p e. Sentn")
    cj = f"( p e. {S0} /\\ ( FSh ` p ) = p )"
    b = P.s("rznsentel", [], f"|- ( p e. Sentn <-> {cj} )")
    ct.add("sylib", ["p e. Sentn", b], cj)
    ct.split(cj)
    ct.app("lknrwffix", [cj, RMi], f"{FR('p', Mi)} = p")
    ct.add("eqtr4d", [f"{FR('p', Mi)} = p", "( FSh ` p ) = p"], body)
    cx = cp.sub("p e. X")
    cx.inst(AL, ["p"])
    el = P.s("elun", [], f"|- ( p e. {U} <-> ( p e. T \\/ p e. X ) )")
    cp.add("sylib", [f"p e. {U}", el], "( p e. T \\/ p e. X )")
    cp.add("mpjaodan", [ct.get(body), cx.get(body), "( p e. T \\/ p e. X )"],
           body)
    als = rr(cp, body, "p", "s")
    NSs = '( FNeg " s )'
    WM = W(Mi)
    e1 = f"( {WM} \" {NSs} ) = ( FSh \" {NSs} )"
    c2.app("prvnrwnegsh", [RMi, f"s C_ {S0}", als], e1)
    SEQ = f"( {NSs} u. {{ {G} }} )"
    c2.app("lknrw", [Q, RMi], f"( {WM} \" {SEQ} ) e. LKn")
    e2 = f"( {WM} \" {SEQ} ) = ( ( {WM} \" {NSs} ) u. {{ {FR(G, Mi)} }} )"
    c2.app("lknrwun", [f"{G} e. NN0"], e2)
    TF = f"( ( TFRewn ` {Mi} ) ` ( FVar ` I ) )"
    e3 = f"{FR(G, Mi)} = ( 0 ( FSubst ` {FR('A', Mi)} ) {TF} )"
    c2.app("ffrewnfsb", [f"A e. {S1}", RMi, ["( FVar ` I ) e. ( STerm ` 1 )",
                                            "0 e. NN0"]], e3)
    c2.app("rznsmap", [RMi], f"{Mi} e. ( NN0 ^m NN0 )")
    e4 = f"{TF} = ( {Mi} ` I )"
    c2.app("tfrewnfvar", [f"{Mi} e. ( NN0 ^m NN0 )", "I e. NN0"], e4)
    e5 = f"{TF} = ( FVar ` 0 )"
    c2.add("eqtrd", [e4, f"( {Mi} ` I ) = ( FVar ` 0 )"], e5)
    e6 = f"( FSubst ` {FR('A', Mi)} ) = ( FSubst ` ( FSh ` A ) )"
    c2.add("fveq2d", [FA], e6)
    c2.add("eqidd", [], "0 = 0")
    G1 = SUBF("A")
    e7 = f"( 0 ( FSubst ` {FR('A', Mi)} ) {TF} ) = {G1}"
    c2.add("oveq123d", [e6, "0 = 0", e5], e7)
    e8 = f"{FR(G, Mi)} = {G1}"
    c2.add("eqtrd", [e3, e7], e8)
    c2.add("sneqd", [e8], f"{{ {FR(G, Mi)} }} = {{ {G1} }}")
    e9 = (f"( ( {WM} \" {NSs} ) u. {{ {FR(G, Mi)} }} ) = ( ( FSh \" {NSs} ) "
          f"u. {{ {G1} }} )")
    c2.add("uneq12d", [e1, f"{{ {FR(G, Mi)} }} = {{ {G1} }}"], e9)
    e10 = f"( {WM} \" {SEQ} ) = ( ( FSh \" {NSs} ) u. {{ {G1} }} )"
    c2.add("eqtrd", [e2, e9], e10)
    n1 = f"( ( FSh \" {NSs} ) u. {{ {G1} }} ) e. LKn"
    c2.add("eqeltrrd", [e10, f"( {WM} \" {SEQ} ) e. LKn"], n1)
    negss(c2, "s")
    c2.app("fnfun", ["FNeg Fn NN0"], "Fun FNeg")
    c2.app("imafi", ["Fun FNeg", "s e. Fin"], f"{NSs} e. Fin")
    c2.fpw(NSs, S0)
    B = "( A.n ` A )"
    out = f"( {NSs} u. {{ {B} }} ) e. LKn"
    mp(c2, "lknal", [f"{NSs} e. {F}", f"A e. {S1}"], [n1], out)
    goal = reprv(c1, c2, exq, U, B)
    ex(c1, prem, goal)
    return thm(
        "prvnrwnv",
        "Generalization on a new free variable, for a theory ` T ` of "
        "sentences extended by formulas ` X ` :  if the free variable "
        "` ( FVar `` I ) ` does not occur in the members of ` X ` nor in "
        "` A ` , stated as:  the substitution that moves ` I ` to 0 and "
        "shifts the other variables acts on them as the shift ` FSh ` , "
        "then from the instance of ` A ` at ` ( FVar `` I ) ` follows "
        "` ( A.n `` A ) ` .  This is the provability form of Foundation's "
        "LK.Derivation.generalizeByNewVar.",
        f"( {H} -> ( {prem} -> {goal} ) )", P.steps)


prvnrwnegsh()
prvnrwnv()
