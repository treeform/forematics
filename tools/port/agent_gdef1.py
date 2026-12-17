"""Sigma-1 definable relations ` Sigma1Rel ` :  membership, substitution
and renaming of bound variables in bounded and Sigma-1 formulas, the
semantics of renamings in the standard model, basic members, closure under
converse, intersection, union and composition, the projections of the
Cantor pairing function, and the pairing of two functions.  This follows
the definability of computable functions in the Foundation library for
Lean (Foundation/FirstOrder/Arithmetic/R0/Representation.lean)."""
import re

import agent_gs1p as GS
import agent_ghi as GH
from agent_gr0p import LEM, split_top, conj, chain, eq

AUTHOR = "opus"

W = "( CCfld |`s NN0 )"
Z = "( NN0 X. { 0 } )"
M = "( NN0 ^m NN0 )"
D = f"( ( Base ` {W} ) ^m NN0 )"
X2 = "( NN0 X. NN0 )"
BV = "( BVar ` 0 )"
SETV = ["a", "b", "f", "g", "i", "j", "k", "m", "n", "p", "q", "s", "t",
        "u", "v", "w", "x", "y", "z"]

ALL = []


# Parsing of the fragment of set.mm syntax used here.

CONN = {"/\\", "->", "<->", "\\/"}
SPECIAL = {")", "(", ",", ">.", "}", "|", "`", "A.", "E.", "/\\", "->",
           "<->", "\\/", "-.", "e.", "=", "C_", ":", "-->", "|->", "<."}
TOKREL = {"e.", "=", "C_"}


class PErr(Exception):
    pass


def need(c):
    if not c:
        raise PErr()


def close(t, i, a, b):
    n = 0
    for j in range(i, len(t)):
        if t[j] == a:
            n += 1
        elif t[j] == b:
            n -= 1
            if n == 0:
                return j
    raise PErr()


def pclass(t, i):
    need(i < len(t))
    x = t[i]
    if x == "<.":
        j, a = pclass(t, i + 1)
        need(t[j] == ",")
        k, b = pclass(t, j + 1)
        need(t[k] == ">.")
        return k + 1, ("op", t[i:k + 1], a, b)
    if x == "{":
        e = close(t, i, "{", "}")
        return e + 1, ("opaque", t[i:e + 1])
    if x in ("`'", "dom", "ran"):
        j, a = pclass(t, i + 1)
        return j, ("pre", t[i:j], x, a)
    if x == "(":
        e = close(t, i, "(", ")")
        try:
            j, a = pclass(t, i + 1)
        except (PErr, IndexError):
            return e + 1, ("opaque", t[i:e + 1])
        if j == e:
            return e + 1, ("opaque", t[i:e + 1])
        if t[j] == "`":
            k, b = pclass(t, j + 1)
            need(k == e)
            return k + 1, ("fv", t[i:k + 1], a, b)
        if t[j] in ("|->", "|", ","):
            return e + 1, ("opaque", t[i:e + 1])
        try:
            if t[j] == "(":
                k, o = pclass(t, j)
            else:
                need(t[j] not in SPECIAL)
                k, o = j + 1, ("atom", [t[j]])
            l, b = pclass(t, k)
            need(l == e)
            return l + 1, ("ov", t[i:l + 1], a, o, b)
        except (PErr, IndexError):
            return e + 1, ("opaque", t[i:e + 1])
    need(x not in SPECIAL)
    return i + 1, ("atom", [x])


def pwff(t, i):
    x = t[i]
    if x in ("A.", "E."):
        v = t[i + 1]
        if t[i + 2] == "e.":
            j, dom = pclass(t, i + 3)
            k, body = pwff(t, j)
            return k, ("ral" if x == "A." else "rex", t[i:k], v, dom, body)
        k, body = pwff(t, i + 2)
        return k, ("al" if x == "A." else "ex", t[i:k], v, body)
    if x == "-.":
        k, body = pwff(t, i + 1)
        return k, ("not", t[i:k], body)
    if x == "(":
        try:
            j, a = pwff(t, i + 1)
            op = t[j]
            need(op in CONN)
            k, b = pwff(t, j + 1)
            if op == "/\\" and t[k] == "/\\":
                l, c = pwff(t, k + 1)
                need(t[l] == ")")
                return l + 1, ("an3", t[i:l + 1], a, b, c)
            need(t[k] == ")")
            return k + 1, (op, t[i:k + 1], a, b)
        except (PErr, IndexError):
            pass
    j, a = pclass(t, i)
    if t[j] == ":":
        k, b = pclass(t, j + 1)
        need(t[k] == "-->")
        l, c = pclass(t, k + 1)
        return l, ("fn", t[i:l], a, b, c)
    if t[j] in TOKREL:
        rel = ("atom", [t[j]])
        k = j + 1
    elif t[j] == "(":
        k, rel = pclass(t, j)
    else:
        need(t[j] not in SPECIAL)
        rel = ("atom", [t[j]])
        k = j + 1
    l, b = pclass(t, k)
    return l, ("rel", t[i:l], rel, a, b)


def parse(text):
    t = text.split()
    j, n = pwff(t, 0)
    assert j == len(t), text
    return n


def txt(n):
    return " ".join(n[1])


def sub(text, var, val):
    return " ".join(val if w == var else w for w in text.split())


OVEQ = {"i^i": "ineq12d", "u.": "uneq12d", "X.": "xpeq12d",
        "o.": "coeq12d"}
PREEQ = {"`'": "cnveqd", "dom": "dmeqd", "ran": "rneqd"}
WEQ = {"/\\": "anbi12d", "->": "imbi12d", "<->": "bibi12d",
       "\\/": "orbi12d", "an3": "3anbi123d"}
REQ = {"e.": "eleq12d", "=": "eqeq12d", "C_": "sseq12d"}


def ceq(P, ph, n, var, val):
    """Proves ` ( ph -> X = X' ) ` for the class node ` n ` ."""
    old = txt(n)
    new = sub(old, var, val)
    stmt = f"|- ( {ph} -> {old} = {new} )"
    if var not in n[1]:
        return new, P.s("eqidd", [], f"|- ( {ph} -> {old} = {old} )")
    k = n[0]
    if k == "atom":
        return new, P.s("id", [], stmt)
    if k == "op":
        h = [ceq(P, ph, c, var, val)[1] for c in n[2:4]]
        return new, P.s("opeq12d", h, stmt)
    if k == "pre":
        return new, P.s(PREEQ[n[2]], [ceq(P, ph, n[3], var, val)[1]], stmt)
    if k == "fv":
        if var in n[2][1]:
            h = [ceq(P, ph, c, var, val)[1] for c in n[2:4]]
            return new, P.s("fveq12d", h, stmt)
        return new, P.s("fveq2d", [ceq(P, ph, n[3], var, val)[1]], stmt)
    if k == "ov":
        a, o, b = n[2:5]
        if var in o[1]:
            h = [ceq(P, ph, c, var, val)[1] for c in (o, a, b)]
            return new, P.s("oveq123d", h, stmt)
        h = [ceq(P, ph, c, var, val)[1] for c in (a, b)]
        return new, P.s(OVEQ.get(txt(o), "oveq12d"), h, stmt)
    raise ValueError(f"cannot substitute in {old}")


def weq(P, ph, n, var, val):
    """Proves ` ( ph -> ( W <-> W' ) ) ` for the wff node ` n ` ."""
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
    if k in ("al", "ex"):
        assert n[2] != var
        b = weq(P, ph, n[3], var, val)[1]
        return new, P.s("albidv" if k == "al" else "exbidv", [b], stmt)
    if k == "not":
        return new, P.s("notbid", [weq(P, ph, n[2], var, val)[1]], stmt)
    if k == "fn":
        h = [ceq(P, ph, c, var, val)[1] for c in n[2:5]]
        return new, P.s("feq123d", h, stmt)
    if k == "rel":
        rel, a, b = n[2:5]
        r = txt(rel)
        if r in REQ:
            h = [ceq(P, ph, c, var, val)[1] for c in (a, b)]
            return new, P.s(REQ[r], h, stmt)
        if var in rel[1]:
            h = [ceq(P, ph, c, var, val)[1] for c in (a, rel, b)]
            return new, P.s("breq123d", h, stmt)
        h = [ceq(P, ph, c, var, val)[1] for c in (a, b)]
        return new, P.s("breq12d", h, stmt)
    h = [weq(P, ph, c, var, val)[1] for c in n[2:]]
    return new, P.s(WEQ[k], h, stmt)


def eqhyp(P, text, var, val):
    """Proves ` ( var = val -> ( text <-> text' ) ) ` ."""
    return weq(P, f"{var} = {val}", parse(text), var, val)


# The deduction context.


class C(GS.C):
    """The context of ~ agent_gs1p with sub contexts that remember their
    extra hypothesis, and quantifier instantiation."""

    def sub(self, extra):
        c = C(self.P, f"( {self.s} /\\ {extra} )", self)
        c.extra = extra
        c.facts[extra] = self.P.s("simpr", [], f"|- ( {c.s} -> {extra} )")
        return c

    def split(self, rhs):
        n = parse(rhs)
        if n[0] in ("/\\",):
            refs = ["simpld", "simprd"]
        else:
            assert n[0] == "an3", rhs
            refs = ["simp1d", "simp2d", "simp3d"]
        out = []
        for r, c in zip(refs, n[2:]):
            if not self.has(txt(c)):
                self.add(r, [rhs], txt(c))
            out.append(txt(c))
        return out

    def part(self, rhs, i):
        return self.split(rhs)[i]

    def inst(self, rhs, vals):
        """Instantiates the leading restricted quantifiers of a fact."""
        cur = rhs
        for val in vals:
            n = parse(cur)
            assert n[0] == "ral", cur
            v, dom, body = n[2], txt(n[3]), n[4]
            self.need(f"{val} e. {dom}")
            if val == v:
                new = txt(body)
                c = self.P.s("rsp", [], f"|- ( {cur} -> ( {v} e. {dom} -> "
                             f"{new} ) )")
                self.add("sylc", [cur, f"{v} e. {dom}", c], new)
                cur = new
                continue
            new, e = weq(self.P, f"{v} = {val}", body, v, val)
            c = self.P.s("rspcv", [e],
                         f"|- ( {val} e. {dom} -> ( {cur} -> {new} ) )")
            self.add("sylc", [f"{val} e. {dom}", cur, c], new)
            cur = new
        return cur

    def instal(self, rhs, vals):
        """Instantiates leading quantifiers ` A. v ` at sets."""
        cur = rhs
        for val in vals:
            n = parse(cur)
            assert n[0] == "al"
            v, body = n[2], n[3]
            new, e = weq(self.P, f"{v} = {val}", body, v, val)
            self.need(f"{val} e. _V")
            c = self.P.s("spcgv", [e],
                         f"|- ( {val} e. _V -> ( {cur} -> {new} ) )")
            self.add("sylc", [f"{val} e. _V", cur, c], new)
            cur = new
        return cur

    def mp(self, imp):
        """From ` ( a -> b ) ` and ` a ` , ` b ` ."""
        a, b = split_top(imp, "->")
        self.need(a)
        self.add("mpd", [a, imp], b)
        return b

    def ex(self, extra_ctx, goal):
        extra = extra_ctx.extra
        rhs = f"( {extra} -> {goal} )"
        n = self.P.s("ex", [extra_ctx.get(goal)], f"|- ( {self.s} -> {rhs} )")
        self.facts[rhs] = n
        return rhs

    def gen(self, rhs, vs):
        q = " ".join(f"A. {v}" for v in vs)
        new = f"{q} {rhs}"
        ref = "alrimiv" if len(vs) == 1 else "alrimivv"
        n = self.P.s(ref, [self.get(rhs)], f"|- ( {self.s} -> {new} )")
        self.facts[new] = n
        return new

    def rr(self, body, v, dom):
        """From ` body ` here, with ` v e. dom ` the extra hypothesis, the
        quantified fact in the parent."""
        rhs = f"A. {v} e. {dom} {body}"
        p = self.parent
        n = self.P.s("ralrimiva", [self.get(body)], f"|- ( {p.s} -> {rhs} )")
        p.facts[rhs] = n
        return rhs

    def bi(self, fact, have):
        """From ` ( X <-> Y ) ` and one side, the other side."""
        x, y = split_top(fact, "<->")
        if have == x:
            self.add("mpbid", [x, fact], y)
            return y
        assert have == y
        self.add("mpbird", [y, fact], x)
        return x

    def nn0(self, x):
        rhs = f"{x} e. NN0"
        if self.has(rhs):
            return
        if re.fullmatch(r"\d+", x):
            self.cl(f"{x}nn0", rhs)
            return
        if x in ("1n", "0n"):
            self.auto(rhs)
            return
        t = x.split()
        if t[0] == "(" and t[1] == "E.n" and t[2] == "`":
            self.th("fcexnn0", A=" ".join(t[3:-1]))
            return
        if t[0] == "(":
            try:
                j, n = pclass(t, 0)
            except PErr:
                n = None
            if n and n[0] == "ov" and txt(n[3]) in ("+", "x."):
                lab = "nn0addcl" if txt(n[3]) == "+" else "nn0mulcl"
                self.th(lab, M=txt(n[2]), N=txt(n[4]))
                return
        GS.C.nn0(self, x)

    def auto(self, rhs):
        t = rhs.split()
        if rhs == "1n e. NN0":
            self.cl("tconenn0", rhs)
            return
        if rhs == "0n e. NN0":
            self.cl("tczeronn0", rhs)
            return
        if rhs == f"{W} e. _V":
            self.cl("ovex", rhs)
            return
        if rhs == f"{W} e. SRing":
            self.cl("nn0srg", rhs)
            return
        if rhs == "NN0 e. _V":
            self.cl("nn0ex", rhs)
            return
        if rhs in (f"{Z} e. {M}", f"{Z} e. {D}"):
            zm(self)
            return
        if t[-2:] == ["e.", "_V"]:
            x = " ".join(t[:-2])
            if x in SETV:
                self.cl("vex", rhs)
                return
            k = self.find(f"{x} e. ")
            if k and k != rhs:
                self.add("elexd", [k], rhs)
                return
            if x in ("0", "1", "2", "3"):
                self.cl({"0": "c0ex"}.get(x, f"{x}ex"), rhs)
                return
            if t[0] == "(":
                try:
                    j, n = pclass(t, 0)
                except PErr:
                    n = None
                if x == Z:
                    a = self.P.s("nn0ex", [], "|- NN0 e. _V")
                    b = self.P.s("snex", [], "|- { 0 } e. _V")
                    self.cl("xpex", rhs, [a, b])
                    return
                if n and j == len(t) - 2 and n[0] == "ov" and \
                        txt(n[3]) not in ("X.", "o.", "i^i", "u.", "|`"):
                    self.cl("ovex", rhs)
                    return
                if n and j == len(t) - 2 and n[0] == "fv":
                    self.cl("fvex", rhs)
                    return
        if t[-2:] == ["e.", "CC"]:
            x = " ".join(t[:-2])
            if x in ("1", "2"):
                self.cl("ax-1cn" if x == "1" else "2cn", rhs)
                return
            if t[0] == "(":
                j, n = pclass(t, 0)
                o = txt(n[3]) if n[0] == "ov" else None
                if o in ("+", "x.", "/"):
                    lab = {"+": "addcl", "x.": "mulcl", "/": "divcl"}[o]
                    self.th(lab, A=txt(n[2]), B=txt(n[4]))
                    return
            self.th("nn0cn", A=x)
            return
        m = re.fullmatch(r"(.*) e\. \( STerm ` (.*) \)", rhs)
        if m and m.group(1) == "1n":
            self.th("stermone", N=m.group(2))
            return
        if m and m.group(1) == "0n":
            self.th("stermzero", N=m.group(2))
            return
        GS.C.auto(self, rhs)


def clean(c, parts):
    """A new context whose hypotheses are the known facts ` parts ` of
    ` c ` , for generalizations over variables bound in ` c ` ."""
    for x in parts:
        c.need(x)
    h = conj(parts)
    c.need(h)
    c2 = C(c.P, h, parts=parts)
    for x in parts:
        c2.splitall(x)
    c2.home = c
    return c2


def imp(c2, fact):
    """Imports the fact of the clean context ` c2 ` into its parent."""
    c = c2.home
    return c.add("syl", [c2.s, c2.get(fact)], fact)


def zm(c):
    """The free assignment ` ( NN0 X. { 0 } ) ` is in ` ( NN0 ^m NN0 ) ` ."""
    if c.has(f"{Z} e. {D}"):
        return
    c.cl("0nn0", "0 e. NN0")
    c.th("fconst6g", A="NN0", B="0", C="NN0")
    GS.emap(c, Z)
    e = c.P.s("stdnmap", [], f"|- {M} = {D}")
    c.add("eleqtrdi", [f"{Z} e. {M}", e], f"{Z} e. {D}")


def start(parts):
    P = GS.Pf()
    H = conj(parts)
    c = C(P, H, parts=parts)
    for p in parts:
        c.splitall(p)
    return P, H, c


def dvs(t):
    words = set(t["concl"].split())
    for _, h in t["hyps"]:
        words.update(h.split())
    used = set(words)
    for st in t["steps"]:
        used.update(st[3].split())
    bv = [v for v in SETV if v in used]
    cv = sorted(v for v in words if re.fullmatch(r"[A-Z]", v))
    out = []
    if len(bv) > 1:
        out.append("$d " + " ".join(bv) + " $.")
    for b in bv:
        for v in cv:
            out.append(f"$d {b} {v} $.")
    return out


def thm(label, text, concl, steps, hyps=()):
    assert label.startswith("sigma1r"), label
    t = dict(label=label, lean=None, module=None, text=text,
             hyps=list(hyps), concl=concl, steps=steps)
    t["dvlines"] = dvs(t)
    ALL.append(t)
    LEM[label] = concl[3:]
    return t


def sat(b, a, f=Z):
    return f"{b} ( ( Satn ` {W} ) ` {a} ) {f}"


def tv(b, a, f=Z):
    return f"( {b} ( ( TValn ` {W} ) ` {a} ) {f} )"


def cons(*xs):
    """The list ` ( x0 Consn ( x1 Consn ... ( NN0 X. { 0 } ) ) ) ` ."""
    out = Z
    for x in reversed(xs):
        out = f"( {x} Consn {out} )"
    return out


def defn(p, f):
    """The condition of ~ df-sigma1rel for the formula ` p ` and the
    relation ` f ` ."""
    return (f"( ( 2 Sigma1n {p} /\\ ( FSh ` {p} ) = {p} ) /\\ A. x e. NN0 "
            f"A. y e. NN0 ( {sat(cons('x', 'y'), p)} <-> x {f} y ) )")


def body(f):
    return f"( {f} C_ {X2} /\\ E. p {defn('p', f)} )"


# 1. Membership.

def relel():
    P = GS.Pf()
    d = P.s("df-sigma1rel", [], f"|- Sigma1Rel = {{ f | {body('f')} }}")
    a = P.s("eleq2i", [d], f"|- ( F e. Sigma1Rel <-> F e. "
            f"{{ f | {body('f')} }} )")
    _, e = eqhyp(P, body("f"), "f", "F")
    x = P.s("xpex", ["s0", "s0"], "|- ( NN0 X. NN0 ) e. _V")
    P.steps.insert(0, ("s0", "nn0ex", "", "|- NN0 e. _V"))
    s = P.s("ssex", [x], f"|- ( F C_ {X2} -> F e. _V )")
    t = P.s("adantr", [s], f"|- ( {body('F')} -> F e. _V )")
    b = P.s("elab3g", [e], f"|- ( ( {body('F')} -> F e. _V ) -> ( F e. "
            f"{{ f | {body('f')} }} <-> {body('F')} ) )")
    b2 = P.s("ax-mp", [t, b], f"|- ( F e. {{ f | {body('f')} }} <-> "
             f"{body('F')} )")
    P.s("bitri", [a, b2], f"|- ( F e. Sigma1Rel <-> {body('F')} )")
    return thm(
        "sigma1relel",
        "Membership in the class ` Sigma1Rel ` of Sigma-1 definable "
        "relations, ~ df-sigma1rel .  This part follows the definability "
        "of computable functions in the Foundation library for Lean "
        "(Foundation/FirstOrder/Arithmetic/R0/Representation.lean).",
        f"|- ( F e. Sigma1Rel <-> {body('F')} )", P.steps)


def relss():
    P = GS.Pf()
    a = P.s("sigma1relel", [], f"|- ( F e. Sigma1Rel <-> {body('F')} )")
    P.s("simplbi", [a], f"|- ( F e. Sigma1Rel -> F C_ {X2} )")
    return thm(
        "sigma1relss",
        "A Sigma-1 definable relation is a relation on the nonnegative "
        "integers.",
        f"|- ( F e. Sigma1Rel -> F C_ {X2} )", P.steps)


def full(p, f):
    return f"( {f} C_ {X2} /\\ {defn(p, f)} )"


def relex():
    P = GS.Pf()
    a = P.s("sigma1relel", [], f"|- ( F e. Sigma1Rel <-> {body('F')} )")
    b = P.s("19.42v", [], f"|- ( E. p {full('p', 'F')} <-> {body('F')} )")
    P.s("bitr4i", [a, b], f"|- ( F e. Sigma1Rel <-> E. p {full('p', 'F')} )")
    return thm(
        "sigma1relex",
        "Membership in ` Sigma1Rel ` with the existential quantifier over "
        "the defining formula in front.",
        f"|- ( F e. Sigma1Rel <-> E. p {full('p', 'F')} )", P.steps)


def relig():
    P = GS.Pf()
    H = full("P", "F")
    _, e = eqhyp(P, full("p", "F"), "p", "P")
    r = P.s("sigma1nrel", [], "|- Rel Sigma1n")
    a = P.s("brrelex2i", [r], "|- ( 2 Sigma1n P -> P e. _V )")
    b = P.s("simprll", [],
            f"|- ( {H} -> 2 Sigma1n P )")
    c = P.s("syl", [b, a], f"|- ( {H} -> P e. _V )")
    d = P.s("spcegv", [e], f"|- ( P e. _V -> ( {H} -> E. p "
            f"{full('p', 'F')} ) )")
    g = P.s("mpcom", [c, d], f"|- ( {H} -> E. p {full('p', 'F')} )")
    f = P.s("sigma1relex", [], f"|- ( F e. Sigma1Rel <-> E. p "
            f"{full('p', 'F')} )")
    P.s("sylibr", [g, f], f"|- ( {H} -> F e. Sigma1Rel )")
    return thm(
        "sigma1relig",
        "Introduction rule for ` Sigma1Rel ` :  a relation on the "
        "nonnegative integers is Sigma-1 definable if a given Sigma-1 "
        "formula ` P ` of level 2 without free variables defines it.",
        f"|- ( {H} -> F e. Sigma1Rel )", P.steps)


# 2. Index lists and renamings.

def consat(c, xs, i):
    """Proves ` ( cons ( xs ) ` i ) = xs[i] ` ; returns the fact."""
    lst = cons(*xs)
    if i == 0:
        return c.th("consn0", A=xs[0], B=cons(*xs[1:]), V="_V", W="_V")
    tail = cons(*xs[1:])
    e1 = c.th("consnp1", A=xs[0], B=tail, K=str(i - 1), V="_V", W="_V")
    e2 = consat(c, xs[1:], i - 1)
    e12 = chain(c, e1, e2)
    n = f"( {i - 1} + 1 ) = {i}"
    if not c.has(n):
        c.cl(f"{i - 1}p1e{i}", n)
    f = eq(f"( {lst} ` ( {i - 1} + 1 ) )", f"( {lst} ` {i} )")
    c.add("fveq2d", [n], f)
    r = eq(f"( {lst} ` {i} )", xs[i])
    c.add("eqtr3d", [f, e12], r)
    return r


def ffv(c, f, a, b, x):
    """From ` f : a --> b ` and ` x e. a ` , ` ( f ` x ) e. b ` ."""
    r = f"( {f} ` {x} ) e. {b}"
    c.need(f"{x} e. {a}")
    c.add("ffvelcdmd", [f"{f} : {a} --> {b}", f"{x} e. {a}"], r)
    return r


def mapf(c, x):
    """From ` x e. ( NN0 ^m NN0 ) ` , ` x : NN0 --> NN0 ` ."""
    r = f"{x} : NN0 --> NN0"
    if not c.has(r):
        c.th("elmapi", A=x, B="NN0", C="NN0")
    return r


def bvf():
    h = "R : NN0 --> ( 0 ..^ L )"
    P, H, c = start([h])
    S = "( BVar o. R )"
    c.th("fzossnn0", M="0", N="L")
    c.app("fss", [h, "( 0 ..^ L ) C_ NN0"], "R : NN0 --> NN0")
    c.cl("tcbvarf", "BVar : NN0 --> NN0")
    c.app("fco", ["BVar : NN0 --> NN0", "R : NN0 --> NN0"],
          f"{S} : NN0 --> NN0")
    c.app("ffn", [f"{S} : NN0 --> NN0"], f"{S} Fn NN0")
    ck = c.sub("k e. NN0")
    v = eq(f"( {S} ` k )", "( BVar ` ( R ` k ) )")
    ck.app("fvco3", [h, "k e. NN0"], v)
    rk = "( R ` k )"
    ffv(ck, "R", "NN0", "( 0 ..^ L )", "k")
    e = P.s("elfzo0", [], f"|- ( {rk} e. ( 0 ..^ L ) <-> ( {rk} e. NN0 "
            f"/\\ L e. NN /\\ {rk} < L ) )")
    t3 = f"( {rk} e. NN0 /\\ L e. NN /\\ {rk} < L )"
    ck.add("sylib", [f"{rk} e. ( 0 ..^ L )", e], t3)
    ck.splitall(t3)
    ck.th("nnnn0", A="L")
    bi = ck.th("stermbvar", N="L", A=rk)
    ck.bi(bi, f"{rk} < L")
    body = f"( {S} ` k ) e. ( STerm ` L )"
    ck.add("eqeltrd", [v, f"( BVar ` {rk} ) e. ( STerm ` L )"], body)
    al = ck.rr(body, "k", "NN0")
    goal = f"{S} : NN0 --> ( STerm ` L )"
    bb = P.s("ffnfv", [], f"|- ( {goal} <-> ( {S} Fn NN0 /\\ {al} ) )")
    c.add("sylanbrc", [f"{S} Fn NN0", al, bb], goal)
    return thm(
        "sigma1rbvf",
        "A renaming ` R ` of indices below ` L ` gives a substitution "
        "` ( BVar o. R ) ` of semiterms of level ` L ` .",
        f"|- ( {h} -> {goal} )", P.steps)


def satren():
    h = "R : NN0 --> ( 0 ..^ L )"
    parts = [h, "A e. ( SForm ` N )", f"( B e. {M} /\\ F e. {M} )"
             ]
    P, H, c = start(parts)
    S = "( BVar o. R )"
    c.th("sigma1rbvf", R="R", L="L")
    c.th("fzossnn0", M="0", N="L")
    c.app("fss", [h, "( 0 ..^ L ) C_ NN0"], "R : NN0 --> NN0")
    GS.stdmap(c, "B", "F")
    r = c.th("frewnsat", W=W, S=S, L="L", B="B", F="F", A="A", N="N")
    r = c.mp(r)
    TV = f"( TValn ` {W} )"
    IS = f"( k e. NN0 |-> ( B ( {TV} ` ( {S} ` k ) ) F ) )"
    ck = c.sub("k e. NN0")
    v = eq(f"( {S} ` k )", "( BVar ` ( R ` k ) )")
    ck.app("fvco3", [h, "k e. NN0"], v)
    f1 = eq(f"( {TV} ` ( {S} ` k ) )", f"( {TV} ` ( BVar ` ( R ` k ) ) )")
    ck.add("fveq2d", [v], f1)
    f2 = eq(f"( B ( {TV} ` ( {S} ` k ) ) F )",
            f"( B ( {TV} ` ( BVar ` ( R ` k ) ) ) F )")
    ck.add("oveqd", [f1], f2)
    ffv(ck, "R", "NN0", "NN0", "k")
    f3 = ck.th("tvalnbvar", W=W, V="_V", B="B", F="F", A="( R ` k )")
    f4 = chain(ck, f2, f3)
    m1 = eq(IS, "( k e. NN0 |-> ( B ` ( R ` k ) ) )")
    c.add("mpteq2dva", [ck.get(f4)], m1)
    mapf(c, "B")
    m2 = c.th("fcompt", A="B", B="R", C="NN0", D="NN0", E="NN0", x="k")
    m = eq(IS, "( B o. R )")
    c.add("eqtr4d", [m1, m2], m)
    lhs, mid = split_top(r, "<->")
    f5 = f"( {mid} <-> {sat('( B o. R )', 'A', 'F')} )"
    c.add("breq1d", [m], f5)
    goal = f"( {lhs} <-> {sat('( B o. R )', 'A', 'F')} )"
    c.add("bitrd", [r, f5], goal)
    return thm(
        "sigma1rsatren",
        "Semantics of a renaming of bound variables in the standard model:  "
        "the renaming of a semiformula ` A ` by ` R ` , substituting "
        "` ( BVar `` ( R `` k ) ) ` for ` ( BVar `` k ) ` , holds for the "
        "bound assignment ` B ` exactly when ` A ` holds for "
        "` ( B o. R ) ` , by ~ frewnsat and ~ tvalnbvar .",
        f"|- ( {H} -> {goal} )", P.steps)


def rf():
    parts = ["I e. ( 0 ..^ L )", "J e. ( 0 ..^ L )"]
    P, H, c = start(parts)
    e = P.s("elfzo0", [], "|- ( I e. ( 0 ..^ L ) <-> ( I e. NN0 /\\ "
            "L e. NN /\\ I < L ) )")
    t3 = "( I e. NN0 /\\ L e. NN /\\ I < L )"
    c.add("sylib", ["I e. ( 0 ..^ L )", e], t3)
    c.splitall(t3)
    b = P.s("lbfzo0", [], "|- ( 0 e. ( 0 ..^ L ) <-> L e. NN )")
    c.add("sylibr", ["L e. NN", b], "0 e. ( 0 ..^ L )")
    O = "( 0 ..^ L )"
    c.th("fconst6g", A="NN0", B="0", C=O)
    bi = c.th("elmapg", A=O, B="NN0", C=Z, V="_V", W="_V")
    c.bi(bi, f"{Z} : NN0 --> {O}")
    c.th("consncl", A="J", X=O, B=Z)
    c.th("consncl", A="I", X=O, B=cons("J"))
    goal = f"{cons('I', 'J')} : NN0 --> {O}"
    c.th("elmapi", A=cons("I", "J"), B=O, C="NN0")
    return thm(
        "sigma1rrf",
        "The list ` ( I Consn ( J Consn ( NN0 X. { 0 } ) ) ) ` of two "
        "indices below ` L ` is a renaming of indices below ` L ` .",
        f"|- ( {H} -> {goal} )", P.steps)


def sat2():
    parts = ["P e. ( SForm ` 2 )", f"( B e. {M} /\\ F e. {M} )"
             ]
    P, H, c = start(parts)
    b0, b1 = "( B ` 0 )", "( B ` 1 )"
    C2 = cons(b0, b1)
    mapf(c, "B")
    ffv(c, "B", "NN0", "NN0", "0")
    ffv(c, "B", "NN0", "NN0", "1")
    zm(c)
    c.th("consncl", A=b1, X="NN0", B=Z)
    c.th("consncl", A=b0, X="NN0", B=cons(b1))
    GS.stdmap(c, "B", "F", C2)
    mapf(c, C2)
    c.app("ffn", ["B : NN0 --> NN0"], "B Fn NN0")
    c.app("ffn", [f"{C2} : NN0 --> NN0"], f"{C2} Fn NN0")
    c.th("fzossnn0", M="0", N="2")
    rb = f"( B |` ( 0 ..^ 2 ) ) = ( {C2} |` ( 0 ..^ 2 ) )"
    bi = c.th("fvreseq", F="B", G=C2, A="NN0", B="( 0 ..^ 2 )", x="k")
    al = split_top(bi, "<->")[1]
    bd = f"( B ` k ) = ( {C2} ` k )"
    _, h0 = eqhyp(P, bd, "k", "0")
    _, h1 = eqhyp(P, bd, "k", "1")
    z = P.s("c0ex", [], "|- 0 e. _V")
    o = P.s("1ex", [], "|- 1 e. _V")
    pr = (f"( ( B ` 0 ) = ( {C2} ` 0 ) /\\ ( B ` 1 ) = ( {C2} ` 1 ) )"
          )
    rp = P.s("ralpr", [z, o, h0, h1], f"|- ( A. k e. {{ 0 , 1 }} {bd} <-> "
             f"{pr} )")
    fz = P.s("fzo0to2pr", [], "|- ( 0 ..^ 2 ) = { 0 , 1 }")
    rq = P.s("raleqi", [fz], f"|- ( {al} <-> A. k e. {{ 0 , 1 }} {bd} )")
    rr_ = P.s("bitri", [rq, rp], f"|- ( {al} <-> {pr} )")
    e0 = consat(c, [b0, b1], 0)
    e1 = consat(c, [b0, b1], 1)
    c.add("eqcomd", [e0], eq(b0, f"( {C2} ` 0 )"))
    c.add("eqcomd", [e1], eq(b1, f"( {C2} ` 1 )"))
    c.need(pr)
    c.add("sylibr", [pr, rr_], al)
    c.bi(bi, al)
    goal = c.th("satnireseq", W=W, V="_V", A="P", N="2", B="B", C=C2, F="F")
    return thm(
        "sigma1rsat2",
        "A semiformula of level 2 only depends on the first two values of "
        "the bound assignment, by ~ satnireseq .",
        f"|- ( {H} -> {goal} )", P.steps)


def ren(p, r):
    return f"( ( FRewn ` {p} ) ` ( BVar o. {r} ) )"


def ren2():
    parts = ["P e. ( SForm ` 2 )", "( I e. ( 0 ..^ L ) /\\ J e. ( 0 ..^ L ) )",
             f"( B e. {M} /\\ F e. {M} )"]
    P, H, c = start(parts)
    RL = cons("I", "J")
    O = "( 0 ..^ L )"
    c.th("sigma1rrf", I="I", J="J", L="L")
    r1 = c.th("sigma1rsatren", R=RL, L="L", A="P", N="2", B="B", F="F")
    c.th("fzossnn0", M="0", N="L")
    c.app("fss", [f"{RL} : NN0 --> {O}", f"{O} C_ NN0"], f"{RL} : NN0 --> NN0")
    mapf(c, "B")
    BR = f"( B o. {RL} )"
    c.app("fco", ["B : NN0 --> NN0", f"{RL} : NN0 --> NN0"],
          f"{BR} : NN0 --> NN0")
    GS.emap(c, BR)
    r2 = c.th("sigma1rsat2", P="P", B=BR, F="F")
    vals = []
    for i, v in ((0, "I"), (1, "J")):
        e1 = c.th("fvco3", A="NN0", B="NN0", F="B", G=RL, C=str(i))
        e2 = consat(c, ["I", "J"], i)
        f = eq(f"( B ` ( {RL} ` {i} ) )", f"( B ` {v} )")
        c.add("fveq2d", [e2], f)
        vals.append(chain(c, e1, f))
    a0, a1 = f"( {BR} ` 0 )", f"( {BR} ` 1 )"
    g1 = eq(cons(a1), cons("( B ` J )"))
    c.add("oveq1d", [vals[1]], g1)
    g = eq(cons(a0, a1), cons("( B ` I )", "( B ` J )"))
    c.add("oveq12d", [vals[0], g1], g)
    new = sat(cons("( B ` I )", "( B ` J )"), "P", "F")
    f3 = f"( {split_top(r2, '<->')[1]} <-> {new} )"
    c.add("breq1d", [g], f3)
    goal = f"( {split_top(r1, '<->')[0]} <-> {new} )"
    c.add("3bitrd", [r1, r2, f3], goal)
    return thm(
        "sigma1rren2",
        "Semantics of the renaming of a semiformula of level 2 that sends "
        "the indices 0 and 1 to ` I ` and ` J ` :  it holds for the bound "
        "assignment ` B ` exactly when the semiformula holds for the values "
        "of ` B ` at ` I ` and ` J ` , by ~ sigma1rsatren and "
        "~ sigma1rsat2 .",
        f"|- ( {H} -> {goal} )", P.steps)


# 3. Substitution keeps bounded and Sigma-1 formulas.

def lift(s):
    return f"( {BV} Consn ( TBSh o. {s} ) )"


def shape(kind):
    """The bounded quantifier shape under a substitution into level M."""
    rel, con, q, _, _, frel, fcon, fq = GS.KIND[kind][:8]
    parts = ["A e. ( STerm ` N )", "P e. ( SForm ` ( N + 1 ) )",
             "S : NN0 --> ( STerm ` M )"]
    P, H, c = start(parts)
    at, bdy = GS.bodycl(c, kind)
    L = lift("S")
    lv, lv0 = "( N + 1 )", "( M + 1 )"
    c.th("rznsmap", S="S", L="M")
    c.th("frewnliftf", S="S", M="M")
    c.th("frewnliftcl", S="S", M="M")
    fb, fa, fp = (f"( ( FRewn ` {x} ) ` {L} )" for x in (bdy, at, "P"))
    for x, y in ((bdy, fb), (at, fa), ("P", fp)):
        c.th("frewncl", A=x, N=lv, S=L, M=lv0)
        c.nn0(y)
    e1 = c.th(fq, S="S", A=bdy)
    e2 = c.th(fcon, S=L, A=at, B="P")
    tb = "( TBSh ` A )"
    tl0, tl1 = GS.rw(BV, L), GS.rw(tb, L)
    for x, y in ((BV, tl0), (tb, tl1)):
        c.th("trewncl", A=x, N=lv, S=L, M=lv0)
        c.nn0(y)
    e3 = c.th(frel, S=L, A=BV, B=tb)
    e4 = c.th("trewnbvar", S=L, V=M, A="0")
    e5 = c.th("frewnlift0", S="S", V=M)
    e45 = chain(c, e4, e5)
    e6 = c.th("trewnxlift", A="A", N="N", S="S", M="M")
    at2 = f"( {BV} {rel} ( TBSh ` {GS.rw('A', 'S')} ) )"
    f1 = eq(f"( {tl0} {rel} {tl1} )", at2)
    c.add("oveq12d", [e45, e6], f1)
    ea = chain(c, e3, f1)
    body2 = f"( {at2} {con} {fp} )"
    f2 = eq(f"( {fa} {con} {fp} )", body2)
    c.add("oveq1d", [ea], f2)
    eb = chain(c, e2, f2)
    f3 = eq(f"( {q} ` {fb} )", f"( {q} ` {body2} )")
    c.add("fveq2d", [eb], f3)
    goal = chain(c, e1, f3)
    lab = "sigma1ralsh" if kind == "al" else "sigma1rexsh"
    what = ("bounded universal quantifier" if kind == "al"
            else "bounded existential quantifier")
    return thm(
        lab,
        f"A simultaneous substitution ` S ` of semiterms of any level "
        f"` M ` in a {what} is again a {what}:  the bound is substituted "
        "with ` S ` and the body with the lifted substitution.  This "
        f"generalizes ~ {'rznsalsh' if kind == 'al' else 'rznsexsh'} from "
        "closed terms to any level.",
        f"|- ( {H} -> {goal} )", P.steps)


REL = {"d": "Delta0n", "s": "Sigma1n"}
PRE = {"d": "delta0n", "s": "sigma1n"}
SD = "( ( STerm ` m ) ^m NN0 )"


def prop(k, a):
    return (f"A. m e. NN0 A. s e. {SD} m {REL[k]} "
            f"( ( FRewn ` {a} ) ` s )")


def propj(k, a):
    return (f"A. j e. NN0 A. g e. ( ( STerm ` j ) ^m NN0 ) j {REL[k]} "
            f"( ( FRewn ` {a} ) ` g )")


def toj(c, k, a):
    """From the substitution property of ` a ` , the same with the bound
    variables renamed to ` j ` and ` g ` ."""
    r = propj(k, a)
    if c.has(r):
        return r
    P = c.P
    b0 = f"m {REL[k]} ( ( FRewn ` {a} ) ` s )"
    b1 = sub(b0, "s", "g")
    _, h1 = eqhyp(P, b0, "s", "g")
    i1 = P.s("cbvralvw", [h1], f"|- ( A. s e. {SD} {b0} <-> A. g e. {SD} "
             f"{b1} )")
    i2 = P.s("ralbii", [i1], f"|- ( {prop(k, a)} <-> A. m e. NN0 A. g e. "
             f"{SD} {b1} )")
    o = f"A. g e. {SD} {b1}"
    _, h2 = eqhyp(P, o, "m", "j")
    i3 = P.s("cbvralvw", [h2], f"|- ( A. m e. NN0 {o} <-> {r} )")
    i4 = P.s("bitri", [i2, i3], f"|- ( {prop(k, a)} <-> {r} )")
    c.add("sylib", [prop(k, a), i4], r)
    return r


def rd(k):
    return f"{{ <. i , f >. | {prop(k, 'f')} }}"


def gg(k):
    return f"( {rd(k)} i^i {REL[k]} )"


def dxel(k):
    P = GS.Pf()
    R = REL[k]
    pr = "<. N , A >."
    PR = prop(k, "A")
    e1 = P.s("elin", [], f"|- ( {pr} e. {gg(k)} <-> ( {pr} e. {rd(k)} /\\ "
             f"{pr} e. {R} ) )")
    e2 = P.s("df-br", [], f"|- ( N {R} A <-> {pr} e. {R} )")
    e2b = P.s("bicomi", [e2], f"|- ( {pr} e. {R} <-> N {R} A )")
    e3 = P.s("anbi2i", [e2b], f"|- ( ( {pr} e. {rd(k)} /\\ {pr} e. {R} ) "
             f"<-> ( {pr} e. {rd(k)} /\\ N {R} A ) )")
    e4 = P.s("ancom", [], f"|- ( ( {pr} e. {rd(k)} /\\ N {R} A ) <-> ( N "
             f"{R} A /\\ {pr} e. {rd(k)} ) )")
    _, h1 = eqhyp(P, prop(k, "f"), "i", "N")
    _, h2 = eqhyp(P, prop(k, "f"), "f", "A")
    VV = "( N e. _V /\\ A e. _V )"
    o = P.s("opelopabg", [h1, h2], f"|- ( {VV} -> ( {pr} e. {rd(k)} <-> "
            f"{PR} ) )")
    r = P.s(PRE[k] + "rel", [], f"|- Rel {R}")
    x = P.s("brrelex12i", [r], f"|- ( N {R} A -> {VV} )")
    y = P.s("syl", [x, o], f"|- ( N {R} A -> ( {pr} e. {rd(k)} <-> {PR} ) )")
    z = P.s("pm5.32i", [y], f"|- ( ( N {R} A /\\ {pr} e. {rd(k)} ) <-> ( N "
            f"{R} A /\\ {PR} ) )")
    goal = f"( {pr} e. {gg(k)} <-> ( N {R} A /\\ {PR} ) )"
    P.s("3bitri", [e1, e3, e4], f"|- ( {pr} e. {gg(k)} <-> ( N {R} A /\\ "
        f"{pr} e. {rd(k)} ) )")
    last = P.steps[-1][0]
    P.s("bitri", [last, z], f"|- {goal}")
    word = "bounded" if k == "d" else "Sigma-1"
    return thm(
        f"sigma1r{'d0' if k == 'd' else 's1'}el",
        f"Lemma for ~ sigma1r{'d0' if k == 'd' else 's1'}sb :  membership "
        f"in the class of {word} formulas all of whose substitution "
        f"instances are {word} formulas of the target level.",
        f"|- {goal}", P.steps)


def gin(c, k, N, A):
    """From ` N rel A ` and the substitution property, the pair is in G."""
    el = f"sigma1r{'d0' if k == 'd' else 's1'}el"
    bi = c.th(el, N=N, A=A)
    rhs = split_top(bi, "<->")[1]
    c.need(rhs)
    return c.bi(bi, rhs)


def gout(c, k, N, A):
    el = f"sigma1r{'d0' if k == 'd' else 's1'}el"
    bi = c.th(el, N=N, A=A)
    rhs = c.bi(bi, split_top(bi, "<->")[0])
    c.splitall(rhs)
    sf = c.th(PRE[k] + "sf", N=N, A=A)
    c.splitall(sf)
    c.nn0(A)


def msub(c):
    """The sub context with ` m e. NN0 ` and ` s ` a substitution into
    level ` m ` ."""
    cm = c.sub("m e. NN0")
    cs = cm.sub(f"s e. {SD}")
    cs.th("elmapi", A="s", B="( STerm ` m )", C="NN0")
    cs.th("rznsmap", S="s", L="m")
    return cm, cs


def mgen(cm, cs, k, a):
    """Generalizes ` m rel ( ( FRewn ` a ) ` s ) ` over m and s."""
    g = f"m {REL[k]} ( ( FRewn ` {a} ) ` s )"
    b = cs.rr(g, "s", SD)
    return cm.rr(b, "m", "NN0")


def fin(cs, k, a, eqn, new):
    """From ` eqn ` : ` ( ( FRewn ` a ) ` s ) = new ` and ` m rel new ` ."""
    cs.add("breqtrrd", [f"m {REL[k]} {new}", eqn],
           f"m {REL[k]} ( ( FRewn ` {a} ) ` s )")


ATOMS = {"=n": ("frewneq", "delta0neq"), "=/=n": ("frewnne", "delta0nne"),
         "<n": ("frewnlt", "delta0nlt"), "-.<n": ("frewnnlt", "delta0nnlt")}


def cbs(k):
    R, pre = REL[k], PRE[k]

    def atom(c, leaf):
        op = leaf.split()[5]
        fl, dl = ATOMS[op]
        a = f"( x {op} y )"
        c.th(dl, A="x", B="y", N="n")
        cm, cs = msub(c)
        X, Y = GS.rw("x", "s"), GS.rw("y", "s")
        for v in ("x", "y"):
            cs.th("trewncl", A=v, N="n", S="s", M="m")
        e = cs.th(fl, S="s", A="x", B="y")
        new = split_eq(e)[1]
        cs.th(dl, A=X, B=Y, N="m")
        fin(cs, k, a, e, new)
        mgen(cm, cs, k, a)
        gin(c, k, "n", a)

    def const(c, leaf):
        f = leaf.split()[3]
        lab = "delta0ntop" if f == "T.n" else "delta0nbot"
        c.th(lab, N="n")
        cm, cs = msub(c)
        e = cs.th("frewntop" if f == "T.n" else "frewnbot", S="s")
        cs.th(lab, N="m")
        fin(cs, k, f, e, f)
        mgen(cm, cs, k, f)
        gin(c, k, "n", f)

    def bin_(c, leaves):
        gout(c, k, "n", "p")
        gout(c, k, "n", "q")
        toj(c, k, "p")
        toj(c, k, "q")
        c2 = clean(c, ["( p e. NN0 /\\ q e. NN0 )",
                       f"( {propj(k, 'p')} /\\ {propj(k, 'q')} )"])
        cm, cs = msub(c2)
        for v in ("p", "q"):
            cs.inst(propj(k, v), ["m", "s"])
            fv = f"( ( FRewn ` {v} ) ` s )"
            cs.splitall(cs.th(pre + "sf", N="m", A=fv))
            cs.nn0(fv)
        for op, lab, fl in (("/\\n", "an", "frewnan"),
                            ("\\/n", "or", "frewnor")):
            a = f"( p {op} q )"
            c.th(pre + lab, N="n", A="p", B="q")
            e = cs.th(fl, S="s", A="p", B="q")
            new = split_eq(e)[1]
            cs.th(pre + lab, N="m", A="( ( FRewn ` p ) ` s )",
                  B="( ( FRewn ` q ) ` s )")
            fin(cs, k, a, e, new)
            imp(c2, mgen(cm, cs, k, a))
            gin(c, k, "n", a)

    def bq(c, leaves):
        n1 = "( n + 1 )"
        c.th("peano2nn0", N="n")
        gout(c, k, n1, "p")
        toj(c, k, "p")
        c2 = clean(c, ["t e. ( STerm ` n )", "p e. ( SForm ` ( n + 1 ) )",
                       propj(k, "p")])
        cm, cs = msub(c2)
        cs.th("peano2nn0", N="m")
        L = lift("s")
        cs.th("frewnliftel", S="s", M="m")
        cs.inst(propj(k, "p"), ["( m + 1 )", L])
        fp = f"( ( FRewn ` p ) ` {L} )"
        cs.splitall(cs.th(pre + "sf", N="( m + 1 )", A=fp))
        u = GS.rw("t", "s")
        cs.th("trewncl", A="t", N="n", S="s", M="m")
        for kind, lab, sh in (("al", "bal", "sigma1ralsh"),
                              ("ex", "bex", "sigma1rexsh")):
            rel, con, q = GS.KIND[kind][:3]
            a = f"( {q} ` ( ( {BV} {rel} ( TBSh ` t ) ) {con} p ) )"
            c.th(pre + lab, U="t", N="n", A="p")
            e = cs.th(sh, A="t", N="n", P="p", S="s", M="m")
            new = split_eq(e)[1]
            cs.th(pre + lab, U=u, N="m", A=fp)
            fin(cs, k, a, e, new)
            imp(c2, mgen(cm, cs, k, a))
            gin(c, k, "n", a)

    def s1(c, goal):
        c.th("sigma1nd0", N="n", A="p")
        cm, cs = msub(c)
        fp = "( ( FRewn ` p ) ` s )"
        cs.th("sigma1rd0sb", S="s", M="m", N="n", A="p")
        cs.th("sigma1nd0", N="m", A=fp)
        mgen(cm, cs, k, "p")
        gin(c, k, "n", "p")

    def s2(c, goal):
        n1 = "( n + 1 )"
        c.th("peano2nn0", N="n")
        gout(c, k, n1, "p")
        a = "( E.n ` p )"
        c.th("sigma1nexn", N="n", A="p")
        toj(c, k, "p")
        c2 = clean(c, ["p e. ( SForm ` ( n + 1 ) )", propj(k, "p")])
        cm, cs = msub(c2)
        cs.th("peano2nn0", N="m")
        L = lift("s")
        cs.th("frewnliftel", S="s", M="m")
        cs.inst(propj(k, "p"), ["( m + 1 )", L])
        fp = f"( ( FRewn ` p ) ` {L} )"
        cs.splitall(cs.th(pre + "sf", N="( m + 1 )", A=fp))
        cs.nn0(fp)
        e = cs.th("frewnex", S="s", A="p")
        cs.th("sigma1nexn", N="m", A=fp)
        fin(cs, k, a, e, f"( E.n ` {fp} )")
        imp(c2, mgen(cm, cs, k, a))
        gin(c, k, "n", a)

    return dict(atom=atom, const=const, bin=bin_, bq=bq, s1=s1, s2=s2)


def split_eq(s):
    t = s.split()
    depth = 0
    for i, x in enumerate(t):
        if x in ("(", "{"):
            depth += 1
        elif x in (")", "}"):
            depth -= 1
        elif x == "=" and depth == 0:
            return " ".join(t[:i]), " ".join(t[i + 1:])
    raise ValueError(s)


def closure(P, k, G, cb):
    """Proves the closure condition of ` k ` for ` G ` with callbacks, as
    in ~ agent_ghi ."""
    ph = GH.phi(k, G)
    tree = parse(ph)
    bd = tree[4]
    C1, C2, C3 = bd[2:]
    c0 = C(P, "n e. NN0", parts=["n e. NN0"])
    if k == "d":
        atoms, consts = C1[2], C1[3]
        cx = c0.sub("x e. ( STerm ` n )")
        cy = cx.sub("y e. ( STerm ` n )")
        inner = atoms[4][4]
        for half in inner[2:]:
            for leaf in half[2:]:
                cb["atom"](cy, txt(leaf))
            cy.add("jca", [txt(x) for x in half[2:]], txt(half))
        cy.add("jca", [txt(x) for x in inner[2:]], txt(inner))
        b = cy.rr(txt(inner), "y", "( STerm ` n )")
        cx.rr(b, "x", "( STerm ` n )")
        for leaf in consts[2:]:
            cb["const"](c0, txt(leaf))
        c0.add("jca", [txt(x) for x in consts[2:]], txt(consts))
        c0.add("jca", [txt(atoms), txt(consts)], txt(C1))
    else:
        for i, S in enumerate(C1[2:]):
            imp = S[3]
            cs = c0.sub(txt(imp[2]))
            cb["s" + str(i + 1)](cs, txt(imp[3]))
            c0.ex(cs, txt(imp[3]))
            c0.gen(txt(imp), ["p"])
        c0.add("jca", [txt(x) for x in C1[2:]], txt(C1))
    imp = C2[3][3]
    cb2 = c0.sub(txt(imp[2]))
    cb2.split(txt(imp[2]))
    cb["bin"](cb2, [txt(x) for x in imp[3][2:]])
    cb2.add("jca", [txt(x) for x in imp[3][2:]], txt(imp[3]))
    c0.ex(cb2, txt(imp[3]))
    c0.gen(txt(imp), ["p", "q"])
    ct = c0.sub("t e. ( STerm ` n )")
    imp = C3[4][3]
    cq = ct.sub(txt(imp[2]))
    cb["bq"](cq, [txt(x) for x in imp[3][2:]])
    cq.add("jca", [txt(x) for x in imp[3][2:]], txt(imp[3]))
    ct.ex(cq, txt(imp[3]))
    a = ct.gen(txt(imp), ["p"])
    ct.rr(a, "t", "( STerm ` n )")
    c0.add("3jca", [txt(x) for x in (C1, C2, C3)], txt(bd))
    P.s("rgen", [c0.get(txt(bd))], f"|- {ph}")
    return ph


def clos(k):
    P = GS.Pf()
    ph = closure(P, k, gg(k), cbs(k))
    word = "bounded" if k == "d" else "Sigma-1"
    return thm(
        f"sigma1r{'d0' if k == 'd' else 's1'}cl",
        f"Lemma for ~ sigma1r{'d0' if k == 'd' else 's1'}sb :  the {word} "
        f"formulas all of whose substitution instances are {word} formulas "
        f"satisfy the closure condition of ~ {GH.DF[k]} .",
        f"|- {ph}", P.steps)


def sb(k):
    R = REL[k]
    parts = ["S : NN0 --> ( STerm ` M )", f"N {R} A"]
    P, H, c = start(parts)
    tag = "d0" if k == "d" else "s1"
    cl = c.cl(f"sigma1r{tag}cl", GH.phi(k, gg(k)))
    ss = f"{R} C_ {rd(k)}"
    c.th(PRE[k] + "ind2", R=rd(k))
    pr = "<. N , A >."
    b = P.s("df-br", [], f"|- ( N {R} A <-> {pr} e. {R} )")
    c.add("sylib", [f"N {R} A", b], f"{pr} e. {R}")
    c.add("sseldd", [ss, f"{pr} e. {R}"], f"{pr} e. {rd(k)}")
    gout_ = c.th(f"sigma1r{tag}el", N="N", A="A")
    e = P.s("elin", [], f"|- ( {pr} e. {gg(k)} <-> ( {pr} e. {rd(k)} /\\ "
            f"{pr} e. {R} ) )")
    c.need(f"( {pr} e. {rd(k)} /\\ {pr} e. {R} )")
    c.add("sylibr", [f"( {pr} e. {rd(k)} /\\ {pr} e. {R} )", e],
          f"{pr} e. {gg(k)}")
    rhs = c.bi(gout_, f"{pr} e. {gg(k)}")
    c.splitall(rhs)
    ffv(c, "S", "NN0", "( STerm ` M )", "0")
    c.th("stermdm", A="( S ` 0 )", N="M")
    bi = c.th("elmapg", A="( STerm ` M )", B="NN0", C="S", V="_V", W="_V")
    c.bi(bi, "S : NN0 --> ( STerm ` M )")
    goal = c.inst(prop(k, "A"), ["M", "S"])
    word = "bounded formula" if k == "d" else "Sigma-1 formula"
    return thm(
        f"sigma1r{tag}sb",
        f"A simultaneous substitution of semiterms of level ` M ` for the "
        f"bound variables of a {word} gives a {word} of level ` M ` .  "
        f"Proved by rule induction ~ {PRE[k]}ind2 .",
        f"|- ( {H} -> {goal} )", P.steps)


def fshth():
    parts = ["A e. ( SForm ` N )", "S : NN0 --> ( STerm ` M )",
             "( ( TSh o. S ) = S /\\ ( FSh ` A ) = A )"]
    P, H, c = start(parts)
    e1 = c.th("frewnxfsh", A="A", N="N", S="S", M="M")
    f = eq("( FRewn ` ( FSh ` A ) )", "( FRewn ` A )")
    c.add("fveq2d", ["( FSh ` A ) = A"], f)
    g = eq("( ( FRewn ` ( FSh ` A ) ) ` ( TSh o. S ) )",
           "( ( FRewn ` A ) ` S )")
    c.add("fveq12d", [f, "( TSh o. S ) = S"], g)
    goal = chain(c, e1, g)
    return thm(
        "sigma1rfsh",
        "A simultaneous substitution of semiterms without free variables "
        "(fixed by ` TSh ` ) in a semiformula without free variables gives "
        "a semiformula without free variables, by ~ frewnxfsh .",
        f"|- ( {H} -> {goal} )", P.steps)


def tshbv():
    h = "R : NN0 --> NN0"
    P, H, c = start([h])
    S = "( BVar o. R )"
    c.cl("tcbvarf", "BVar : NN0 --> NN0")
    c.app("fco", ["BVar : NN0 --> NN0", h], f"{S} : NN0 --> NN0")
    c.app("ffn", [f"{S} : NN0 --> NN0"], f"{S} Fn NN0")
    c.cl("tshfn", "TSh Fn NN0")
    co = f"( TSh o. {S} )"
    c.app("fnfco", ["TSh Fn NN0", f"{S} : NN0 --> NN0"], f"{co} Fn NN0")
    ck = c.sub("k e. NN0")
    e1 = eq(f"( {co} ` k )", f"( TSh ` ( {S} ` k ) )")
    ck.app("fvco3", [f"{S} : NN0 --> NN0", "k e. NN0"], e1)
    v = eq(f"( {S} ` k )", "( BVar ` ( R ` k ) )")
    ck.app("fvco3", [h, "k e. NN0"], v)
    e2 = eq(f"( TSh ` ( {S} ` k ) )", "( TSh ` ( BVar ` ( R ` k ) ) )")
    ck.add("fveq2d", [v], e2)
    ffv(ck, "R", "NN0", "NN0", "k")
    e3 = ck.th("tshbvar", A="( R ` k )")
    e = chain(ck, e1, e2, e3)
    last = eq(f"( {co} ` k )", f"( {S} ` k )")
    ck.add("eqtr4d", [e, v], last)
    goal = eq(co, S)
    P.s("eqfnfvd", [c.get(f"{co} Fn NN0"), c.get(f"{S} Fn NN0"),
                    ck.get(last)], f"|- ( {h} -> {goal} )")
    return thm(
        "sigma1rtshbv",
        "A renaming of bound variables has no free variables:  it is "
        "fixed by the shift ` TSh ` , by ~ tshbvar .",
        f"|- ( {h} -> {goal} )", P.steps)


def rens():
    parts = ["N Sigma1n A", "( FSh ` A ) = A", "R : NN0 --> ( 0 ..^ L )"]
    P, H, c = start(parts)
    S = "( BVar o. R )"
    Q = ren("A", "R")
    c.th("sigma1rbvf", R="R", L="L")
    c.th("sigma1rs1sb", S=S, M="L", N="N", A="A")
    c.splitall(c.th("sigma1nsf", N="N", A="A"))
    c.th("fzossnn0", M="0", N="L")
    c.app("fss", ["R : NN0 --> ( 0 ..^ L )", "( 0 ..^ L ) C_ NN0"],
          "R : NN0 --> NN0")
    c.th("sigma1rtshbv", R="R")
    c.th("sigma1rfsh", A="A", N="N", S=S, M="L")
    goal = f"( L Sigma1n {Q} /\\ ( FSh ` {Q} ) = {Q} )"
    c.need(goal)
    return thm(
        "sigma1rrens",
        "A renaming of the bound variables of a Sigma-1 formula without "
        "free variables into indices below ` L ` is a Sigma-1 formula of "
        "level ` L ` without free variables.",
        f"|- ( {H} -> {goal} )", P.steps)


# 4. Evaluation of concrete formulas.

def asg(c, xs):
    """Proves that the list of the values ` xs ` (natural numbers) is an
    assignment, in ` ( NN0 ^m NN0 ) ` and in the standard model."""
    e = cons(*xs)
    if c.has(f"{e} e. {D}"):
        return e
    zm(c)
    for i in range(len(xs) - 1, -1, -1):
        c.need(f"{xs[i]} e. NN0")
        c.th("consncl", A=xs[i], X="NN0", B=cons(*xs[i + 1:]))
    ee = c.P.s("stdnmap", [], f"|- {M} = {D}")
    c.add("eleqtrdi", [f"{e} e. {M}", ee], f"{e} e. {D}")
    c.need(f"( {e} e. {D} /\\ {Z} e. {D} )")
    return e


SOP = {"+n": ("tvalnpln", "stdnadd", "+g", "+", "nn0addcl"),
       ".n": ("tvalnmun", "stdnmul", ".r", "x.", "nn0mulcl")}


def tval(c, xs, t):
    """Proves ` ( E ( ( TValn ` W ) ` t ) Z ) = v ` for the assignment
    ` E ` listing ` xs ` ; returns ( v , fact )."""
    E = asg(c, xs)
    lhs = tv(E, t)
    m = re.fullmatch(r"\( BVar ` (\d) \)", t)
    if m:
        i = int(m.group(1))
        e1 = c.th("tvalnbvar", W=W, V="_V", B=E, F=Z, A=str(i))
        e2 = consat(c, list(xs), i)
        return xs[i], chain(c, e1, e2)
    if t in ("1n", "0n"):
        lab, st, v = (("tvalnone", "stdn1", "1") if t == "1n"
                      else ("tvalnzero", "stdn0", "0"))
        e1 = c.th(lab, W=W, V="_V", B=E, F=Z)
        e2 = c.P.s(st, [], f"|- {v} = {split_eq(e1)[1]}")
        c.add("eqtr4di", [e1, e2], eq(lhs, v))
        return v, eq(lhs, v)
    t2 = t.split()
    j, a = pclass(t2, 1)
    o = t2[j]
    k, b = pclass(t2, j + 1)
    A, B = txt(a), txt(b)
    lab, st, g, op, cl = SOP[o]
    e1 = c.th(lab, W=W, V="_V", B=E, F=Z, A=A, C=B)
    va, ea = tval(c, xs, A)
    vb, eb = tval(c, xs, B)
    gg_ = f"( {g} ` {W} )"
    if not c.has(eq(gg_, op)):
        s1 = c.P.s(st, [], f"|- {op} = {gg_}")
        s2 = c.P.s("eqcomi", [s1], f"|- {gg_} = {op}")
        c.add("a1i", [s2], eq(gg_, op))
    new = f"( {va} {op} {vb} )"
    f = eq(split_eq(e1)[1], new)
    c.add("oveq123d", [eq(gg_, op), ea, eb], f)
    c.need(f"{new} e. NN0")
    return new, chain(c, e1, f)


def ev(c, xs, f, a="w"):
    """Proves ` ( sat ( E , f ) <-> m ) ` ; returns ( m , fact )."""
    E = asg(c, xs)
    lhs = sat(E, f)
    mem = f"( {E} e. {D} /\\ {Z} e. {D} )"
    t = f.split()
    if t[0] == "(" and t[2] == "`" and t[1] == "E.n":
        bd = " ".join(t[3:-1])
        c.nn0(bd)
        e1 = c.th("satnexb", W=W, V="_V", A=bd, B=E, F=Z, a=a)
        q = split_top(split_top(e1, "<->")[1], "/\\")
        qd = " /\\ ".join(q[1:]) if len(q) > 2 else q[1]
        bq = f"( {qd} <-> ( {mem} /\\ {qd} ) )"
        c.add("biantrurd", [mem], bq)
        c.add("bitr4d", [e1, bq], f"( {lhs} <-> {qd} )")
        inner = sat(f"( {a} Consn {E} )", bd)
        sb = c.P.s("stdnbas", [], f"|- NN0 = ( Base ` {W} )")
        rq = c.P.s("rexeqi", [sb], f"|- ( E. {a} e. NN0 {inner} <-> {qd} )")
        c.add("bitr4di", [f"( {lhs} <-> {qd} )", rq],
              f"( {lhs} <-> E. {a} e. NN0 {inner} )")
        ca = c.sub(f"{a} e. NN0")
        nxt = {"w": "b", "b": "a", "a": "z"}[a]
        mb, fb = ev(ca, [a] + list(xs), bd, nxt)
        assert split_top(fb, "<->")[0] == inner
        rb = f"( E. {a} e. NN0 {inner} <-> E. {a} e. NN0 {mb} )"
        c.add("rexbidva", [ca.get(fb)], rb)
        mean = f"E. {a} e. NN0 {mb}"
        c.add("bitrd", [f"( {lhs} <-> E. {a} e. NN0 {inner} )", rb],
              f"( {lhs} <-> {mean} )")
        return mean, f"( {lhs} <-> {mean} )"
    t2 = t
    j, x = pclass(t2, 1)
    o = t2[j]
    k, y = pclass(t2, j + 1)
    A, B = txt(x), txt(y)
    if o in ("/\\n", "\\/n"):
        c.nn0(A)
        c.nn0(B)
        lab = "satnanb" if o == "/\\n" else "satnorb"
        e1 = c.th(lab, W=W, V="_V", A=A, C=B, B=E, F=Z)
        ma, fa = ev(c, xs, A, a)
        mb, fb = ev(c, xs, B, a)
        con = "/\\" if o == "/\\n" else "\\/"
        mean = f"( {ma} {con} {mb} )"
        f2 = f"( {split_top(e1, '<->')[1]} <-> {mean} )"
        c.add("anbi12d" if o == "/\\n" else "orbi12d", [fa, fb], f2)
        c.add("bitrd", [e1, f2], f"( {lhs} <-> {mean} )")
        return mean, f"( {lhs} <-> {mean} )"
    lab = {"=n": "satneqb", "<n": "satnltb"}[o]
    c.nn0(A)
    c.nn0(B)
    e1 = c.th(lab, W=W, V="_V", A=A, C=B, B=E, F=Z)
    r0 = split_top(split_top(e1, "<->")[1], "/\\")[1]
    bq = f"( {r0} <-> ( {mem} /\\ {r0} ) )"
    c.add("biantrurd", [mem], bq)
    c.add("bitr4d", [e1, bq], f"( {lhs} <-> {r0} )")
    va, ea = tval(c, xs, A)
    vb, eb = tval(c, xs, B)
    if o == "=n":
        mean = f"{va} = {vb}"
        f2 = f"( {r0} <-> {mean} )"
        c.add("eqeq12d", [ea, eb], f2)
    else:
        mid = f"{va} ( lt ` {W} ) {vb}"
        f1 = f"( {r0} <-> {mid} )"
        c.add("breq12d", [ea, eb], f1)
        f3 = c.th("stdnlt", A=va, B=vb)
        mean = f"{va} < {vb}"
        f2 = f"( {r0} <-> {mean} )"
        c.add("bitrd", [f1, f3], f2)
    c.add("bitrd", [f"( {lhs} <-> {r0} )", f2], f"( {lhs} <-> {mean} )")
    return mean, f"( {lhs} <-> {mean} )"


def tsh(c, t):
    """Proves ` ( TSh ` t ) = t ` and ` ( TSh ` t ) e. NN0 ` ."""
    r = eq(f"( TSh ` {t} )", t)
    if c.has(r):
        return r
    m = re.fullmatch(r"\( BVar ` (\d) \)", t)
    if m:
        c.th("tshbvar", A=m.group(1))
    elif t in ("1n", "0n"):
        c.cl("tshone" if t == "1n" else "tshzero", r)
    else:
        t2 = t.split()
        j, a = pclass(t2, 1)
        o = t2[j]
        k, b = pclass(t2, j + 1)
        A, B = txt(a), txt(b)
        e1 = c.th({"+n": "tshpln", ".n": "tshmun"}[o], A=A, B=B)
        ra, rb = tsh(c, A), tsh(c, B)
        f = eq(split_eq(e1)[1], t)
        c.add("oveq12d", [ra, rb], f)
        chain(c, e1, f)
    c.nn0(t)
    c.add("eqeltrd", [r, f"{t} e. NN0"], f"( TSh ` {t} ) e. NN0")
    return r


def fsh(c, f):
    """Proves ` ( FSh ` f ) = f ` and ` ( FSh ` f ) e. NN0 ` ."""
    r = eq(f"( FSh ` {f} )", f)
    t = f.split()
    if t[0] == "(" and t[2] == "`" and t[1] in ("E.n", "A.n"):
        bd = " ".join(t[3:-1])
        rb = fsh(c, bd)
        e1 = c.th("fshex" if t[1] == "E.n" else "fshal", A=bd)
        g = eq(split_eq(e1)[1], f)
        c.add("fveq2d", [rb], g)
        chain(c, e1, g)
    else:
        j, a = pclass(t, 1)
        o = t[j]
        k, b = pclass(t, j + 1)
        A, B = txt(a), txt(b)
        if o in ("/\\n", "\\/n"):
            ra, rb = fsh(c, A), fsh(c, B)
            lab = "fshan" if o == "/\\n" else "fshor"
        else:
            ra, rb = tsh(c, A), tsh(c, B)
            lab = {"=n": "fsheq", "<n": "fshlt"}[o]
        e1 = c.th(lab, A=A, B=B)
        g = eq(split_eq(e1)[1], f)
        c.add("oveq12d", [ra, rb], g)
        chain(c, e1, g)
    c.nn0(f)
    c.add("eqeltrd", [r, f"{f} e. NN0"], f"( FSh ` {f} ) e. NN0")
    return r


def sig(c, n, f):
    """Proves ` n Sigma1n f ` for a concrete formula and numeral ` n ` ."""
    r = f"{n} Sigma1n {f}"
    t = f.split()
    if t[0] == "(" and t[2] == "`" and t[1] == "E.n":
        bd = " ".join(t[3:-1])
        n1 = str(int(n) + 1)
        sig(c, n1, bd)
        e = f"( {n} + 1 ) = {n1}"
        if not c.has(e):
            c.cl(f"{n}p1e{n1}", e)
        b = f"( ( {n} + 1 ) Sigma1n {bd} <-> {n1} Sigma1n {bd} )"
        c.add("breq1d", [e], b)
        c.bi(b, f"{n1} Sigma1n {bd}")
        c.th("sigma1nexn", N=n, A=bd)
        return r
    j, a = pclass(t, 1)
    o = t[j]
    k, b = pclass(t, j + 1)
    A, B = txt(a), txt(b)
    if o in ("/\\n", "\\/n"):
        sig(c, n, A)
        sig(c, n, B)
        c.th("sigma1nan" if o == "/\\n" else "sigma1nor", N=n, A=A, B=B)
        return r
    lab = {"=n": "delta0neq", "<n": "delta0nlt"}[o]
    c.th(lab, A=A, B=B, N=n)
    c.th("sigma1nd0", N=n, A=f)
    return r


def member(label, F, f, ss, mean, text):
    """Proves ` F e. Sigma1Rel ` for the concrete formula ` f ` :
    ` ss ( c ) ` proves ` F C_ ( NN0 X. NN0 ) ` , and ` mean ( c , m ) `
    proves ` ( m <-> x F y ) ` for the meaning ` m ` of ` f ` ."""
    P, H, c = start(["T."])
    ss(c)
    sig(c, "2", f)
    fsh(c, f)
    cx = c.sub("x e. NN0")
    cy = cx.sub("y e. NN0")
    m, e = ev(cy, ["x", "y"], f)
    e2 = mean(cy, m)
    g = f"( {sat(cons('x', 'y'), f)} <-> x {F} y )"
    cy.add("bitrd", [e, e2], g)
    a = cy.rr(g, "y", "NN0")
    cx.rr(a, "x", "NN0")
    c.need(full(f, F))
    c.th("sigma1relig", F=F, P=f)
    P.s("mptru", [c.get(f"{F} e. Sigma1Rel")], f"|- {F} e. Sigma1Rel")
    return thm(label, text, f"|- {F} e. Sigma1Rel", P.steps)


def b(i):
    return f"( BVar ` {i} )"


def idm():
    F = "( _I |` NN0 )"

    def ss(c):
        c.cl("idssxp", f"{F} C_ {X2}")

    def mean(c, m):
        vy = c.P.s("vex", [], "|- y e. _V")
        e1 = c.P.s("brresi", [vy], f"|- ( x {F} y <-> ( x e. NN0 /\\ x _I y ) )")
        e2 = c.th("ideqg", A="x", B="y", V="_V")
        a = f"( x _I y <-> ( x e. NN0 /\\ x _I y ) )"
        c.add("biantrurd", ["x e. NN0"], a)
        c.add("bitr3d", [e2, a], f"( x = y <-> ( x e. NN0 /\\ x _I y ) )")
        g = f"( x = y <-> x {F} y )"
        c.add("bitr4di", ["( x = y <-> ( x e. NN0 /\\ x _I y ) )", e1], g)
        return g
    return member(
        "sigma1rid", F, f"( {b(0)} =n {b(1)} )", ss, mean,
        "The identity function on the nonnegative integers is Sigma-1 "
        "definable, by the equation of the two indices.")


def zerom():
    def ss(c):
        c.cl("0nn0", "0 e. NN0")
        c.th("snssi", A="0", B="NN0")
        c.th("xpss2", A="{ 0 }", B="NN0", C="NN0")

    def mean(c, m):
        e1 = c.P.s("brxp", [], f"|- ( x {Z} y <-> ( x e. NN0 /\\ y e. "
                   "{ 0 } ) )")
        e2 = c.P.s("velsn", [], "|- ( y e. { 0 } <-> y = 0 )")
        e3 = c.P.s("anbi2i", [e2], "|- ( ( x e. NN0 /\\ y e. { 0 } ) <-> "
                   "( x e. NN0 /\\ y = 0 ) )")
        e4 = c.P.s("bitri", [e1, e3], f"|- ( x {Z} y <-> ( x e. NN0 /\\ "
                   "y = 0 ) )")
        a = "( y = 0 <-> ( x e. NN0 /\\ y = 0 ) )"
        c.add("biantrurd", ["x e. NN0"], a)
        g = f"( y = 0 <-> x {Z} y )"
        c.add("bitr4di", [a, e4], g)
        return g
    return member(
        "sigma1r0", Z, f"( {b(1)} =n 0n )", ss, mean,
        "The constant zero function on the nonnegative integers is Sigma-1 "
        "definable.")


def sucm():
    F = "( n e. NN0 |-> ( n + 1 ) )"

    def ss(c):
        P = c.P
        d = P.s("eqid", [], f"|- {F} = {F}")
        p = P.s("peano2nn0", [], "|- ( n e. NN0 -> ( n + 1 ) e. NN0 )")
        f = P.s("fmpti", [d, p], f"|- {F} : NN0 --> NN0")
        c.add("a1i", [f], f"{F} : NN0 --> NN0")
        c.app("fssxp", [f"{F} : NN0 --> NN0"], f"{F} C_ {X2}")
        c.app("ffn", [f"{F} : NN0 --> NN0"], f"{F} Fn NN0")

    def mean(c, m):
        P = c.P
        e = P.s("oveq1", [], "|- ( n = x -> ( n + 1 ) = ( x + 1 ) )")
        d = P.s("eqid", [], f"|- {F} = {F}")
        o = P.s("ovex", [], "|- ( x + 1 ) e. _V")
        v = P.s("fvmpt", [e, d, o], f"|- ( x e. NN0 -> ( {F} ` x ) = "
                "( x + 1 ) )")
        c.add("syl", ["x e. NN0", v], f"( {F} ` x ) = ( x + 1 )")
        bi = c.th("fnbrfvb", F=F, A="NN0", B="x", C="y")
        g1 = f"( ( {F} ` x ) = y <-> ( x + 1 ) = y )"
        c.add("eqeq1d", [f"( {F} ` x ) = ( x + 1 )"], g1)
        a = "( y = ( x + 1 ) <-> ( x + 1 ) = y )"
        c.cl("eqcom", a)
        g = f"( y = ( x + 1 ) <-> x {F} y )"
        h = f"( y = ( x + 1 ) <-> ( {F} ` x ) = y )"
        c.add("bitr4d", [a, g1], h)
        c.add("bitrd", [h, bi], g)
        return g
    return member(
        "sigma1rsuc", F, f"( {b(1)} =n ( {b(0)} +n 1n ) )", ss, mean,
        "The successor function on the nonnegative integers is Sigma-1 "
        "definable.")


def ltm():
    F = f"( < i^i {X2} )"

    def ss(c):
        c.cl("inss2", f"{F} C_ {X2}")

    def mean(c, m):
        P = c.P
        e1 = P.s("brin", [], f"|- ( x {F} y <-> ( x < y /\\ x {X2} y ) )")
        e2 = P.s("brxp", [], f"|- ( x {X2} y <-> ( x e. NN0 /\\ y e. NN0 ) )")
        e3 = P.s("anbi2i", [e2], f"|- ( ( x < y /\\ x {X2} y ) <-> ( x < y "
                 "/\\ ( x e. NN0 /\\ y e. NN0 ) ) )")
        e4 = P.s("bitri", [e1, e3], f"|- ( x {F} y <-> ( x < y /\\ ( x e. "
                 "NN0 /\\ y e. NN0 ) ) )")
        c.need("( x e. NN0 /\\ y e. NN0 )")
        a = "( x < y <-> ( x < y /\\ ( x e. NN0 /\\ y e. NN0 ) ) )"
        c.add("biantrud", ["( x e. NN0 /\\ y e. NN0 )"], a)
        g = f"( x < y <-> x {F} y )"
        c.add("bitr4di", [a, e4], g)
        return g
    return member(
        "sigma1rlt", F, f"( {b(0)} <n {b(1)} )", ss, mean,
        "The strict order on the nonnegative integers is Sigma-1 "
        "definable.")


# 5. Closure properties.

def uvf(a, f):
    bd = f"( {sat(cons('u', 'v'), a)} <-> u {f} v )"
    return f"A. u e. NN0 A. v e. NN0 {bd}"


def defs(c, a, f, x, y):
    """From the defining property of the formula ` a ` for ` f ` (a known
    fact), ` ( sat ( ( x , y ) , a ) <-> x f y ) ` ."""
    touv(c, a, f)
    return c.inst(uvf(a, f), [x, y])


def touv(c, a, f):
    bd = f"( {sat(cons('x', 'y'), a)} <-> x {f} y )"
    al = f"A. x e. NN0 A. y e. NN0 {bd}"
    b1 = sub(bd, "x", "u")
    b2 = sub(b1, "y", "v")
    uv = f"A. u e. NN0 A. v e. NN0 {b2}"
    if not c.has(uv):
        _, h1 = eqhyp(c.P, bd, "x", "u")
        _, h2 = eqhyp(c.P, b1, "y", "v")
        cb = c.P.s("cbvral2vw", [h1, h2], f"|- ( {al} <-> {uv} )")
        c.add("sylib", [al, cb], uv)
    return uv


def idx(c, i, L):
    """Proves ` i e. ( 0 ..^ L ) ` for numerals."""
    r = f"{i} e. ( 0 ..^ {L} )"
    if c.has(r):
        return r
    t3 = f"( {i} e. NN0 /\\ {L} e. NN /\\ {i} < {L} )"
    c.cl(f"{L}nn", f"{L} e. NN")
    c.need(t3)
    e = c.P.s("elfzo0", [], f"|- ( {r} <-> {t3} )")
    c.add("sylibr", [t3, e], r)
    return r


def rensyn(c, a, i, j, L, n="2"):
    """Facts on the renaming of ` a ` by the indices ` i ` , ` j ` below
    ` L ` ; returns the renamed formula."""
    R = cons(i, j)
    idx(c, i, L)
    idx(c, j, L)
    c.th("sigma1rrf", I=i, J=j, L=L)
    c.splitall(c.th("sigma1rrens", N=n, A=a, R=R, L=L))
    q = ren(a, R)
    c.splitall(c.th("sigma1nsf", N=L, A=q))
    c.nn0(q)
    return q


def rensat(c, xs, a, i, j, L):
    """Proves ` ( sat ( E , ren ) <-> sat ( ( xs_i , xs_j ) , a ) ) ` ."""
    E = asg(c, xs)
    zm(c)
    idx(c, str(i), L)
    idx(c, str(j), L)
    c.need(f"( {E} e. {M} /\\ {Z} e. {M} )")
    r = c.th("sigma1rren2", P=a, I=str(i), J=str(j), L=L, B=E, F=Z)
    ei = consat(c, list(xs), i)
    ej = consat(c, list(xs), j)
    g1 = eq(cons(f"( {E} ` {j} )"), cons(xs[j]))
    c.add("oveq1d", [ej], g1)
    g = eq(cons(f"( {E} ` {i} )", f"( {E} ` {j} )"), cons(xs[i], xs[j]))
    c.add("oveq12d", [ei, g1], g)
    new = sat(cons(xs[i], xs[j]), a)
    f = f"( {split_top(r, '<->')[1]} <-> {new} )"
    c.add("breq1d", [g], f)
    goal = f"( {split_top(r, '<->')[0]} <-> {new} )"
    c.add("bitrd", [r, f], goal)
    return goal


def fshab(c, a):
    """From ` ( FSh ` a ) = a ` , ` ( FSh ` a ) e. NN0 ` ."""
    c.nn0(a)
    c.add("eqeltrd", [eq(f"( FSh ` {a} )", a), f"{a} e. NN0"],
          f"( FSh ` {a} ) e. NN0")


def fshbin(c, op, a, b):
    """` ( FSh ` ( a op b ) ) = ( a op b ) ` from the parts."""
    fshab(c, a)
    fshab(c, b)
    e1 = c.th("fshan" if op == "/\\n" else "fshor", A=a, B=b)
    f = f"( {a} {op} {b} )"
    g = eq(split_eq(e1)[1], f)
    c.add("oveq12d", [eq(f"( FSh ` {a} )", a), eq(f"( FSh ` {b} )", b)], g)
    return chain(c, e1, g)


def lift1(label, lem, F, H, text):
    P = GS.Pf()
    a = P.s("sigma1relex", [], f"|- ( {F} e. Sigma1Rel <-> E. p "
            f"{full('p', F)} )")
    l = P.s(lem, [], f"|- ( {full('p', F)} -> {H} e. Sigma1Rel )")
    e = P.s("exlimiv", [l], f"|- ( E. p {full('p', F)} -> {H} e. "
            "Sigma1Rel )")
    P.s("sylbi", [a, e], f"|- ( {F} e. Sigma1Rel -> {H} e. Sigma1Rel )")
    return thm(label, text, f"|- ( {F} e. Sigma1Rel -> {H} e. Sigma1Rel )",
               P.steps)


def lift2(label, lem, H, text):
    P = GS.Pf()
    fp, gq = full("p", "F"), full("q", "G")
    a = P.s("sigma1relex", [], f"|- ( F e. Sigma1Rel <-> E. p {fp} )")
    b = P.s("sigma1relex", [], f"|- ( G e. Sigma1Rel <-> E. q {gq} )")
    ab = P.s("anbi12i", [a, b], f"|- ( ( F e. Sigma1Rel /\\ G e. Sigma1Rel "
             f") <-> ( E. p {fp} /\\ E. q {gq} ) )")
    e = P.s("eeanv", [], f"|- ( E. p E. q ( {fp} /\\ {gq} ) <-> ( E. p "
            f"{fp} /\\ E. q {gq} ) )")
    l = P.s(lem, [], f"|- ( ( {fp} /\\ {gq} ) -> {H} e. Sigma1Rel )")
    x = P.s("exlimivv", [l], f"|- ( E. p E. q ( {fp} /\\ {gq} ) -> {H} e. "
            "Sigma1Rel )")
    y = P.s("sylbir", [e, x], f"|- ( ( E. p {fp} /\\ E. q {gq} ) -> {H} e. "
            "Sigma1Rel )")
    goal = f"( ( F e. Sigma1Rel /\\ G e. Sigma1Rel ) -> {H} e. Sigma1Rel )"
    P.s("sylbi", [ab, y], f"|- {goal}")
    return thm(label, text, f"|- {goal}", P.steps)


def semctx(c):
    cx = c.sub("x e. NN0")
    cy = cx.sub("y e. NN0")
    return cx, cy


def finish(P, c, cx, cy, f, H, g):
    """From ` g ` : ` ( sat -> x H y ) ` in ` cy ` , membership of H."""
    a = cy.rr(g, "y", "NN0")
    imp(cx.parent, cx.rr(a, "x", "NN0"))
    c.need(full(f, H))
    return c.th("sigma1relig", F=H, P=f)


def cnvlem():
    P, H, c = start([full("P", "F")])
    F2 = "`' F"
    c.app("cnvss", [f"F C_ {X2}"], f"{F2} C_ `' {X2}")
    x = P.s("cnvxp", [], f"|- `' {X2} = {X2}")
    c.add("sseqtrdi", [f"{F2} C_ `' {X2}", x], f"{F2} C_ {X2}")
    c.splitall(c.th("sigma1nsf", N="2", A="P"))
    q = rensyn(c, "P", "1", "0", "2")
    touv(c, "P", "F")
    cx, cy = semctx(clean(c, ["P e. ( SForm ` 2 )", uvf("P", "F")]))
    e1 = rensat(cy, ["x", "y"], "P", 1, 0, "2")
    e2 = defs(cy, "P", "F", "y", "x")
    vx = P.s("vex", [], "|- x e. _V")
    vy = P.s("vex", [], "|- y e. _V")
    e3 = P.s("brcnv", [vx, vy], f"|- ( x {F2} y <-> y F x )")
    g0 = f"( {sat(cons('x', 'y'), q)} <-> y F x )"
    cy.add("bitrd", [e1, e2], g0)
    g = f"( {sat(cons('x', 'y'), q)} <-> x {F2} y )"
    cy.add("bitr4di", [g0, e3], g)
    goal = finish(P, c, cx, cy, q, F2, g)
    return thm(
        "sigma1rcnvlem",
        "Lemma for ~ sigma1rcnv :  the converse is defined by the formula "
        "with the two indices exchanged.",
        f"|- ( {H} -> {goal} )", P.steps)


def binlem(kind):
    P, H, c = start([full("P", "F"), full("Q", "G")])
    op, con, R = (("/\\n", "/\\", "i^i") if kind == "in"
                  else ("\\/n", "\\/", "u."))
    Hh = f"( F {R} G )"
    f = f"( P {op} Q )"
    if kind == "in":
        c.app("ssinss1", [f"F C_ {X2}"], f"{Hh} C_ {X2}")
    else:
        u = P.s("unss", [], f"|- ( ( F C_ {X2} /\\ G C_ {X2} ) <-> {Hh} C_ "
                f"{X2} )")
        c.need(f"( F C_ {X2} /\\ G C_ {X2} )")
        c.add("sylib", [f"( F C_ {X2} /\\ G C_ {X2} )", u], f"{Hh} C_ {X2}")
    for a in ("P", "Q"):
        c.splitall(c.th("sigma1nsf", N="2", A=a))
    c.th("sigma1nan" if kind == "in" else "sigma1nor", N="2", A="P", B="Q")
    fshbin(c, op, "P", "Q")
    touv(c, "P", "F")
    touv(c, "Q", "G")
    cx, cy = semctx(clean(c, [
        "( P e. ( SForm ` 2 ) /\\ Q e. ( SForm ` 2 ) )",
        f"( {uvf('P', 'F')} /\\ {uvf('Q', 'G')} )"]))
    E = asg(cy, ["x", "y"])
    e1 = cy.th("satnanb" if kind == "in" else "satnorb", W=W, V="_V", A="P",
               C="Q", B=E, F=Z)
    e2 = defs(cy, "P", "F", "x", "y")
    e3 = defs(cy, "Q", "G", "x", "y")
    m = f"( x F y {con} x G y )"
    f2 = f"( {split_top(e1, '<->')[1]} <-> {m} )"
    cy.add("anbi12d" if kind == "in" else "orbi12d", [e2, e3], f2)
    g0 = f"( {sat(E, f)} <-> {m} )"
    cy.add("bitrd", [e1, f2], g0)
    b = P.s("brin" if kind == "in" else "brun", [], f"|- ( x {Hh} y <-> "
            f"{m} )")
    g = f"( {sat(E, f)} <-> x {Hh} y )"
    cy.add("bitr4di", [g0, b], g)
    goal = finish(P, c, cx, cy, f, Hh, g)
    what = "intersection" if kind == "in" else "union"
    return thm(
        f"sigma1r{kind}lem",
        f"Lemma for ~ sigma1r{kind} :  the {what} is defined by the "
        f"{'conjunction' if kind == 'in' else 'disjunction'} of the "
        "defining formulas.",
        f"|- ( {H} -> {goal} )", P.steps)


def exsat(c, xs, bd, a):
    """For ` sat ( E , ( E.n ` bd ) ) ` , proves ` ( lhs <-> E. a e. NN0
    inner ) ` ; returns ( inner , fact , sub context for ` a ` )."""
    E = asg(c, xs)
    lhs = sat(E, f"( E.n ` {bd} )")
    mem = f"( {E} e. {D} /\\ {Z} e. {D} )"
    c.nn0(bd)
    e1 = c.th("satnexb", W=W, V="_V", A=bd, B=E, F=Z, a=a)
    q = split_top(split_top(e1, "<->")[1], "/\\")
    qd = q[1]
    bq = f"( {qd} <-> ( {mem} /\\ {qd} ) )"
    c.add("biantrurd", [mem], bq)
    c.add("bitr4d", [e1, bq], f"( {lhs} <-> {qd} )")
    inner = sat(f"( {a} Consn {E} )", bd)
    sb = c.P.s("stdnbas", [], f"|- NN0 = ( Base ` {W} )")
    rq = c.P.s("rexeqi", [sb], f"|- ( E. {a} e. NN0 {inner} <-> {qd} )")
    r = f"( {lhs} <-> E. {a} e. NN0 {inner} )"
    c.add("bitr4di", [f"( {lhs} <-> {qd} )", rq], r)
    return inner, r, c.sub(f"{a} e. NN0")


def colem():
    P, H, c = start([full("P", "F"), full("Q", "G")])
    Hh = "( G o. F )"
    c.cl("cossxp", f"{Hh} C_ ( dom F X. ran G )")
    c.app("dmss", [f"F C_ {X2}"], f"dom F C_ dom {X2}")
    c.cl("dmxpss", f"dom {X2} C_ NN0")
    c.add("sstrd", [f"dom F C_ dom {X2}", f"dom {X2} C_ NN0"],
          "dom F C_ NN0")
    c.app("rnss", [f"G C_ {X2}"], f"ran G C_ ran {X2}")
    c.cl("rnxpss", f"ran {X2} C_ NN0")
    c.add("sstrd", [f"ran G C_ ran {X2}", f"ran {X2} C_ NN0"],
          "ran G C_ NN0")
    c.app("xpss12", ["dom F C_ NN0", "ran G C_ NN0"],
          f"( dom F X. ran G ) C_ {X2}")
    c.add("sstrd", [f"{Hh} C_ ( dom F X. ran G )",
                    f"( dom F X. ran G ) C_ {X2}"], f"{Hh} C_ {X2}")
    for a in ("P", "Q"):
        c.splitall(c.th("sigma1nsf", N="2", A=a))
    p1 = rensyn(c, "P", "1", "0", "3")
    q1 = rensyn(c, "Q", "0", "2", "3")
    bd = f"( {p1} /\\n {q1} )"
    c.th("sigma1nan", N="3", A=p1, B=q1)
    c.cl("2p1e3", "( 2 + 1 ) = 3")
    b = f"( ( 2 + 1 ) Sigma1n {bd} <-> 3 Sigma1n {bd} )"
    c.add("breq1d", ["( 2 + 1 ) = 3"], b)
    c.bi(b, f"3 Sigma1n {bd}")
    f = f"( E.n ` {bd} )"
    c.th("sigma1nexn", N="2", A=bd)
    e = fshbin(c, "/\\n", p1, q1)
    fshab(c, bd)
    e1 = c.th("fshex", A=bd)
    g = eq(split_eq(e1)[1], f)
    c.add("fveq2d", [e], g)
    chain(c, e1, g)
    touv(c, "P", "F")
    touv(c, "Q", "G")
    cx, cy = semctx(clean(c, [
        "( P e. ( SForm ` 2 ) /\\ Q e. ( SForm ` 2 ) )",
        f"( {uvf('P', 'F')} /\\ {uvf('Q', 'G')} )",
        f"( F C_ {X2} /\\ ( {p1} e. NN0 /\\ {q1} e. NN0 ) )"]))
    inner, r, cw = exsat(cy, ["x", "y"], bd, "w")
    xs = ["w", "x", "y"]
    E3 = asg(cw, xs)
    a1 = cw.th("satnanb", W=W, V="_V", A=p1, C=q1, B=E3, F=Z)
    s1 = rensat(cw, xs, "P", 1, 0, "3")
    t1 = defs(cw, "P", "F", "x", "w")
    u1 = chain_bi(cw, s1, t1)
    s2 = rensat(cw, xs, "Q", 0, 2, "3")
    t2 = defs(cw, "Q", "G", "w", "y")
    u2 = chain_bi(cw, s2, t2)
    m = "( x F w /\\ w G y )"
    f2 = f"( {split_top(a1, '<->')[1]} <-> {m} )"
    cw.add("anbi12d", [u1, u2], f2)
    g2 = chain_bi(cw, a1, f2)
    rb = f"( E. w e. NN0 {inner} <-> E. w e. NN0 {m} )"
    cy.add("rexbidva", [cw.get(g2)], rb)
    g3 = chain_bi(cy, r, rb)
    # Drop the restriction ` w e. NN0 ` .
    cy.add("ssbrd", [f"F C_ {X2}"], f"( x F w -> x {X2} w )")
    bx = P.s("brxp", [], f"|- ( x {X2} w <-> ( x e. NN0 /\\ w e. NN0 ) )")
    cy.add("imbitrdi", [f"( x F w -> x {X2} w )", bx],
           "( x F w -> ( x e. NN0 /\\ w e. NN0 ) )")
    sr = P.s("simpr", [], "|- ( ( x e. NN0 /\\ w e. NN0 ) -> w e. NN0 )")
    cy.add("syl6", ["( x F w -> ( x e. NN0 /\\ w e. NN0 ) )", sr],
           "( x F w -> w e. NN0 )")
    cy.add("adantrd", ["( x F w -> w e. NN0 )"], f"( {m} -> w e. NN0 )")
    p4 = f"( {m} <-> ( w e. NN0 /\\ {m} ) )"
    cy.add("pm4.71rd", [f"( {m} -> w e. NN0 )"], p4)
    ex = f"( E. w {m} <-> E. w ( w e. NN0 /\\ {m} ) )"
    cy.add("exbidv", [p4], ex)
    dr = P.s("df-rex", [], f"|- ( E. w e. NN0 {m} <-> E. w ( w e. NN0 /\\ "
             f"{m} ) )")
    vx = P.s("vex", [], "|- x e. _V")
    vy = P.s("vex", [], "|- y e. _V")
    bc = P.s("brco", [vx, vy], f"|- ( x {Hh} y <-> E. w {m} )")
    h1 = f"( x {Hh} y <-> E. w ( w e. NN0 /\\ {m} ) )"
    s5 = P.s("a1i", [bc], f"|- ( {cy.s} -> ( x {Hh} y <-> E. w {m} ) )")
    cy.facts[f"( x {Hh} y <-> E. w {m} )"] = s5
    cy.add("bitrd", [f"( x {Hh} y <-> E. w {m} )", ex], h1)
    h2 = f"( x {Hh} y <-> E. w e. NN0 {m} )"
    cy.add("bitr4di", [h1, dr], h2)
    gl = f"( {split_top(g3, '<->')[0]} <-> x {Hh} y )"
    cy.add("bitr4d", [g3, h2], gl)
    goal = finish(P, c, cx, cy, f, Hh, gl)
    return thm(
        "sigma1rcolem",
        "Lemma for ~ sigma1rco :  the composition is defined by the "
        "existential quantifier over the middle value of the conjunction "
        "of the two defining formulas, renamed to the indices ` 1 , 0 ` "
        "and ` 0 , 2 ` .",
        f"|- ( {H} -> {goal} )", P.steps)


def chain_bi(c, f1, f2):
    a = split_top(f1, "<->")[0]
    b = split_top(f2, "<->")[1]
    r = f"( {a} <-> {b} )"
    c.add("bitrd", [f1, f2], r)
    return r


# 6. Cantor pairing.

def ncp():
    P, H, c = start(["A e. NN0", "B e. NN0", "C e. NN0"])
    S = "( A + B )"
    N1 = f"( {S} + 1 )"
    V = "( A NCPair B )"
    c.th("ncpaircl", A="A", B="B")
    e1 = c.th("ncpairval", A="A", B="B")
    e2 = c.th("bcn2", N=N1)
    e3 = c.th("pncan", A=S, B="1")
    f1 = eq(f"( {N1} x. ( {N1} - 1 ) )", f"( {N1} x. {S} )")
    c.add("oveq2d", [e3], f1)
    e4 = c.th("mulcom", A=N1, B=S)
    Y = f"( {S} x. {N1} )"
    f2 = chain(c, f1, e4)
    f3 = eq(f"( ( {N1} x. ( {N1} - 1 ) ) / 2 )", f"( {Y} / 2 )")
    c.add("oveq1d", [f2], f3)
    f4 = chain(c, e2, f3)
    f5 = eq(f"( ( {N1} _C 2 ) + B )", f"( ( {Y} / 2 ) + B )")
    c.add("oveq1d", [f4], f5)
    ev_ = chain(c, e1, f5)
    g1 = eq(f"( 2 x. {V} )", f"( 2 x. ( ( {Y} / 2 ) + B ) )")
    c.add("oveq2d", [ev_], g1)
    g2 = c.th("adddi", A="2", B=f"( {Y} / 2 )", C="B")
    g3 = c.th("divcan2", A=Y, B="2")
    g4 = eq(f"( ( 2 x. ( {Y} / 2 ) ) + ( 2 x. B ) )", f"( {Y} + ( 2 x. B ) )")
    c.add("oveq1d", [g3], g4)
    g = chain(c, g1, g2, g4)
    bi = c.th("mulcan", A="C", B=V, C="2")
    h = f"( ( 2 x. C ) = ( 2 x. {V} ) <-> ( 2 x. C ) = ( {Y} + ( 2 x. B ) ) )"
    c.add("eqeq2d", [g], h)
    k1 = f"( C = {V} <-> ( 2 x. C ) = ( {Y} + ( 2 x. B ) ) )"
    c.add("bitr3d", [bi, h], k1)
    c.cl("1p1e2", "( 1 + 1 ) = 2")
    o1 = eq("( ( 1 + 1 ) x. C )", "( 2 x. C )")
    c.add("oveq1d", ["( 1 + 1 ) = 2"], o1)
    o2 = eq("( ( 1 + 1 ) x. B )", "( 2 x. B )")
    c.add("oveq1d", ["( 1 + 1 ) = 2"], o2)
    o3 = eq(f"( {Y} + ( ( 1 + 1 ) x. B ) )", f"( {Y} + ( 2 x. B ) )")
    c.add("oveq2d", [o2], o3)
    rhs = f"( ( 1 + 1 ) x. C ) = ( {Y} + ( ( 1 + 1 ) x. B ) )"
    q = f"( {rhs} <-> ( 2 x. C ) = ( {Y} + ( 2 x. B ) ) )"
    c.add("eqeq12d", [o1, o3], q)
    goal = f"( C = {V} <-> {rhs} )"
    c.add("bitr4d", [k1, q], goal)
    return thm(
        "sigma1rncp",
        "The graph of the Cantor pairing function ~ df-ncpair as a "
        "polynomial equation without division:  ` C ` is the code of the "
        "pair of ` A ` and ` B ` exactly when twice ` C ` is "
        "` ( A + B ) x. ( A + B + 1 ) ` plus twice ` B ` .",
        f"|- ( {H} -> {goal} )", P.steps)


def nclem(j):
    P, H, c = start(["A e. NN0", "B e. NN0"])
    nm, other = ("NC1st", "NC2nd") if j == 1 else ("NC2nd", "NC1st")
    pr = "( B NCPair w )" if j == 1 else "( w NCPair B )"
    ex_ = f"E. w e. NN0 A = {pr}"
    c.cl("nc1stf" if j == 1 else "nc2ndf", f"{nm} : NN0 --> NN0")
    c.app("ffn", [f"{nm} : NN0 --> NN0"], f"{nm} Fn NN0")
    bi = c.th("fnbrfvb", F=nm, A="NN0", B="A", C="B")
    fa = f"( {nm} ` A ) = B"
    cw = c.sub("w e. NN0")
    cq = cw.sub(f"A = {pr}")
    e1 = eq(f"( {nm} ` A )", f"( {nm} ` {pr} )")
    cq.add("fveq2d", [f"A = {pr}"], e1)
    if j == 1:
        e2 = cq.th("nc1stpair", A="B", B="w")
    else:
        e2 = cq.th("nc2ndpair", A="w", B="B")
    chain(cq, e1, e2)
    imp = cw.ex(cq, fa)
    P.s("rexlimdva", [cw.get(imp)], f"|- ( {H} -> ( {ex_} -> {fa} ) )")
    c.facts[f"( {ex_} -> {fa} )"] = P.steps[-1][0]
    cb = c.sub(fa)
    o = f"( {other} ` A )"
    cb.th("nc2ndcl" if j == 1 else "nc1stcl", N="A")
    e3 = cb.th("ncpair1st2nd", N="A")
    wit = f"( B NCPair {o} )" if j == 1 else f"( {o} NCPair B )"
    f = eq(split_eq(e3)[0], wit)
    cb.add("oveq1d" if j == 1 else "oveq2d", [fa], f)
    cb.add("eqtr3d", [e3, f], f"A = {wit}")
    _, h = eqhyp(P, f"A = {pr}", "w", o)
    cb.app("rspcev", [f"{o} e. NN0", f"A = {wit}"], ex_, hyps=[h])
    c.ex(cb, ex_)
    r = f"( {ex_} <-> {fa} )"
    c.add("impbid", [f"( {ex_} -> {fa} )", f"( {fa} -> {ex_} )"], r)
    goal = f"( {ex_} <-> A {nm} B )"
    c.add("bitrd", [r, bi], goal)
    what = "first" if j == 1 else "second"
    return thm(
        f"sigma1rnc{j}lem",
        f"The graph of the {what} projection ~ df-nc{'1st' if j == 1 else '2nd'} "
        "of the Cantor pairing:  ` A ` codes a pair whose "
        f"{what} component is ` B ` .",
        f"|- ( {H} -> {goal} )", P.steps)


def ncm(j):
    nm = "NC1st" if j == 1 else "NC2nd"
    a, bb = (b(2), b(0)) if j == 1 else (b(0), b(2))
    s_ = f"( {a} +n {bb} )"
    two = "( 1n +n 1n )"
    f = (f"( E.n ` ( ( {two} .n {b(1)} ) =n ( ( {s_} .n ( {s_} +n 1n ) ) "
         f"+n ( {two} .n {b(0) if j == 1 else b(2)} ) ) ) )")

    def ss(c):
        c.cl("nc1stf" if j == 1 else "nc2ndf", f"{nm} : NN0 --> NN0")
        c.app("fssxp", [f"{nm} : NN0 --> NN0"], f"{nm} C_ {X2}")

    def mean(c, m):
        cw = c.sub("w e. NN0")
        A, B = ("y", "w") if j == 1 else ("w", "y")
        r = cw.th("sigma1rncp", A=A, B=B, C="x")
        x1, x2 = split_top(r, "<->")
        cw.add("bicomd", [r], f"( {x2} <-> {x1} )")
        rb = f"( {m} <-> E. w e. NN0 {x1} )"
        assert m == f"E. w e. NN0 {x2}", (m, x2)
        c.add("rexbidva", [cw.get(f"( {x2} <-> {x1} )")], rb)
        e = c.th(f"sigma1rnc{j}lem", A="x", B="y")
        g = f"( {m} <-> x {nm} y )"
        c.add("bitrd", [rb, e], g)
        return g
    what = "first" if j == 1 else "second"
    return member(
        f"sigma1rnc{j}", nm, f, ss, mean,
        f"The {what} projection of the Cantor pairing function is Sigma-1 "
        "definable:  ` x ` codes a pair with ` y ` as its "
        f"{what} component, there is a ` w ` with twice ` x ` equal to "
        "the polynomial of ~ sigma1rncp .")


MPT = "( n e. ( dom F i^i dom G ) |-> ( ( F ` n ) NCPair ( G ` n ) ) )"
RHS = "( ( `' NC1st o. F ) i^i ( `' NC2nd o. G ) )"


def cofv():
    P, H, c = start(["Fun F", "( A e. V /\\ B e. W )"])
    e1 = c.th("brcog", A="A", B="B", C="`' R", D="F", V="V", W="W", x="a")
    fa = "( F ` A )"
    f1 = c.th("funbrfv2b", F="F", A="A", B="a")
    f2 = c.th("brcnvg", A="a", B="B", C="_V", D="W", R="R")
    l1 = f"( ( A e. dom F /\\ {fa} = a ) /\\ B R a )"
    s1 = f"( ( A F a /\\ a `' R B ) <-> {l1} )"
    c.add("anbi12d", [f1, f2], s1)
    r1 = f"( A e. dom F /\\ ( a = {fa} /\\ B R a ) )"
    a1 = P.s("anass", [], f"|- ( {l1} <-> ( A e. dom F /\\ ( {fa} = a /\\ "
             "B R a ) ) )")
    a2 = P.s("eqcom", [], f"|- ( {fa} = a <-> a = {fa} )")
    a3 = P.s("anbi1i", [a2], f"|- ( ( {fa} = a /\\ B R a ) <-> ( a = {fa} "
             "/\\ B R a ) )")
    a4 = P.s("anbi2i", [a3], f"|- ( ( A e. dom F /\\ ( {fa} = a /\\ B R a "
             f") ) <-> {r1} )")
    a5 = P.s("bitri", [a1, a4], f"|- ( {l1} <-> {r1} )")
    s2 = f"( ( A F a /\\ a `' R B ) <-> {r1} )"
    c.add("bitrdi", [s1, a5], s2)
    s3 = f"( E. a ( A F a /\\ a `' R B ) <-> E. a {r1} )"
    c.add("exbidv", [s2], s3)
    b1 = P.s("19.42v", [], f"|- ( E. a {r1} <-> ( A e. dom F /\\ E. a ( a "
             f"= {fa} /\\ B R a ) ) )")
    fv = P.s("fvex", [], f"|- {fa} e. _V")
    h = P.s("breq2", [], f"|- ( a = {fa} -> ( B R a <-> B R {fa} ) )")
    b2 = P.s("ceqsexv", [fv, h], f"|- ( E. a ( a = {fa} /\\ B R a ) <-> "
             f"B R {fa} )")
    b3 = P.s("anbi2i", [b2], f"|- ( ( A e. dom F /\\ E. a ( a = {fa} /\\ "
             f"B R a ) ) <-> ( A e. dom F /\\ B R {fa} ) )")
    b4 = P.s("bitri", [b1, b3], f"|- ( E. a {r1} <-> ( A e. dom F /\\ "
             f"B R {fa} ) )")
    goal = f"( A ( `' R o. F ) B <-> ( A e. dom F /\\ B R {fa} ) )"
    s4 = chain_bi(c, e1, s3)
    c.add("bitrdi", [s4, b4], goal)
    return thm(
        "sigma1rcofv",
        "The composition of a function ` F ` with the converse of a "
        "relation ` R ` relates ` A ` to ` B ` exactly when ` A ` is in "
        "the domain and ` R ` relates ` B ` to the value of ` F ` .",
        f"|- ( {H} -> {goal} )", P.steps)


def prpeq():
    parts = [f"( F C_ {X2} /\\ G C_ {X2} )", "( Fun F /\\ Fun G )"]
    P, H, c = start(parts)
    DOM = "( dom F i^i dom G )"
    Vx = "( ( F ` x ) NCPair ( G ` x ) )"
    # The left side.
    fm = P.s("funmpt", [], f"|- Fun {MPT}")
    rm0 = P.s("funrel", [], f"|- ( Fun {MPT} -> Rel {MPT} )")
    rm = P.s("ax-mp", [fm, rm0], f"|- Rel {MPT}")
    c.add("a1i", [rm], f"Rel {MPT}")
    rc = P.s("relco", [], "|- Rel ( `' NC1st o. F )")
    ri0 = P.s("relin1", [], f"|- ( Rel ( `' NC1st o. F ) -> Rel {RHS} )")
    ri = P.s("ax-mp", [rc, ri0], f"|- Rel {RHS}")
    c.add("a1i", [ri], f"Rel {RHS}")
    l1 = P.s("funbrfv2b", [], f"|- ( Fun {MPT} -> ( x {MPT} y <-> ( x e. "
             f"dom {MPT} /\\ ( {MPT} ` x ) = y ) ) )")
    l2 = P.s("ax-mp", [fm, l1], f"|- ( x {MPT} y <-> ( x e. dom {MPT} /\\ "
             f"( {MPT} ` x ) = y ) )")
    ov = P.s("ovex", [], "|- ( ( F ` n ) NCPair ( G ` n ) ) e. _V")
    ed = P.s("eqid", [], f"|- {MPT} = {MPT}")
    dm = P.s("dmmpti", [ov, ed], f"|- dom {MPT} = {DOM}")
    l3 = P.s("eleq2i", [dm], f"|- ( x e. dom {MPT} <-> x e. {DOM} )")
    l4 = P.s("anbi1i", [l3], f"|- ( ( x e. dom {MPT} /\\ ( {MPT} ` x ) = y "
             f") <-> ( x e. {DOM} /\\ ( {MPT} ` x ) = y ) )")
    hn = P.s("fveq2", [], "|- ( n = x -> ( F ` n ) = ( F ` x ) )")
    hg = P.s("fveq2", [], "|- ( n = x -> ( G ` n ) = ( G ` x ) )")
    hv = P.s("oveq12d", [hn, hg], f"|- ( n = x -> ( ( F ` n ) NCPair ( G ` "
             f"n ) ) = {Vx} )")
    ox = P.s("ovex", [], f"|- {Vx} e. _V")
    fv = P.s("fvmpt", [hv, ed, ox], f"|- ( x e. {DOM} -> ( {MPT} ` x ) = "
             f"{Vx} )")
    l5 = P.s("eqeq1d", [fv], f"|- ( x e. {DOM} -> ( ( {MPT} ` x ) = y <-> "
             f"{Vx} = y ) )")
    l6 = P.s("pm5.32i", [l5], f"|- ( ( x e. {DOM} /\\ ( {MPT} ` x ) = y ) "
             f"<-> ( x e. {DOM} /\\ {Vx} = y ) )")
    LL = f"( x e. {DOM} /\\ {Vx} = y )"
    l7 = P.s("3bitri", [l2, l4, l6], f"|- ( x {MPT} y <-> {LL} )")
    # The right side.
    r1 = c.th("sigma1rcofv", F="F", R="NC1st", A="x", B="y", V="_V",
              W="_V")
    r2 = c.th("sigma1rcofv", F="G", R="NC2nd", A="x", B="y", V="_V",
              W="_V")
    c1, c2 = (split_top(r, "<->")[1] for r in (r1, r2))
    RR = f"( {c1} /\\ {c2} )"
    br = P.s("brin", [], f"|- ( x {RHS} y <-> ( x ( `' NC1st o. F ) y /\\ "
             "x ( `' NC2nd o. G ) y ) )")
    s1 = f"( ( x ( `' NC1st o. F ) y /\\ x ( `' NC2nd o. G ) y ) <-> {RR} )"
    c.add("anbi12d", [r1, r2], s1)
    s2 = f"( x {RHS} y <-> {RR} )"
    c.add("bitrid", [br, s1], s2)
    # The middle equivalence.
    c.cl("nc1stf", "NC1st : NN0 --> NN0")
    c.cl("nc2ndf", "NC2nd : NN0 --> NN0")
    for nm in ("NC1st", "NC2nd"):
        c.app("ffn", [f"{nm} : NN0 --> NN0"], f"{nm} Fn NN0")
        c.app("fssxp", [f"{nm} : NN0 --> NN0"], f"{nm} C_ {X2}")
    d = c.sub(LL)
    d.splitall(LL)
    d.app("elinel1", [f"x e. {DOM}"], "x e. dom F")
    d.app("elinel2", [f"x e. {DOM}"], "x e. dom G")
    vals = {}
    for Fn_ in ("F", "G"):
        fx = f"( {Fn_} ` x )"
        bi = d.th("funfvbrb", F=Fn_, A="x")
        d.bi(bi, f"x e. dom {Fn_}")
        d.add("ssbrd", [f"{Fn_} C_ {X2}"], f"( x {Fn_} {fx} -> x {X2} {fx} )")
        d.mp(f"( x {Fn_} {fx} -> x {X2} {fx} )")
        bx = P.s("brxp", [], f"|- ( x {X2} {fx} <-> ( x e. NN0 /\\ {fx} e. "
                 "NN0 ) )")
        d.add("sylib", [f"x {X2} {fx}", bx], f"( x e. NN0 /\\ {fx} e. NN0 )")
        d.splitall(f"( x e. NN0 /\\ {fx} e. NN0 )")
        vals[Fn_] = fx
    d.add("eqcomd", [f"{Vx} = y"], f"y = {Vx}")
    d.th("ncpaircl", A="( F ` x )", B="( G ` x )")
    d.add("eqeltrd", [f"y = {Vx}", f"{Vx} e. NN0"], "y e. NN0")
    for nm, lab, Fn_ in (("NC1st", "nc1stpair", "F"),
                         ("NC2nd", "nc2ndpair", "G")):
        e1 = eq(f"( {nm} ` y )", f"( {nm} ` {Vx} )")
        d.add("fveq2d", [f"y = {Vx}"], e1)
        e2 = d.th(lab, A="( F ` x )", B="( G ` x )")
        e = chain(d, e1, e2)
        bi = d.th("fnbrfvb", F=nm, A="NN0", B="y", C=vals[Fn_])
        d.bi(bi, e)
    d.need(RR)
    c.ex(d, RR)
    e = c.sub(RR)
    e.splitall(RR)
    e.add("elind", ["x e. dom F", "x e. dom G"], f"x e. {DOM}")
    e.add("ssbrd", [f"NC1st C_ {X2}"],
          f"( y NC1st ( F ` x ) -> y {X2} ( F ` x ) )")
    e.mp(f"( y NC1st ( F ` x ) -> y {X2} ( F ` x ) )")
    bx = P.s("brxp", [], f"|- ( y {X2} ( F ` x ) <-> ( y e. NN0 /\\ "
             "( F ` x ) e. NN0 ) )")
    e.add("sylib", [f"y {X2} ( F ` x )", bx],
          "( y e. NN0 /\\ ( F ` x ) e. NN0 )")
    e.splitall("( y e. NN0 /\\ ( F ` x ) e. NN0 )")
    eqs = []
    for nm, Fn_ in (("NC1st", "F"), ("NC2nd", "G")):
        bi = e.th("fnbrfvb", F=nm, A="NN0", B="y", C=f"( {Fn_} ` x )")
        eqs.append(e.bi(bi, f"y {nm} ( {Fn_} ` x )"))
    e3 = e.th("ncpair1st2nd", N="y")
    f = eq(split_eq(e3)[0], Vx)
    e.add("oveq12d", eqs, f)
    e.add("eqtr3d", [f, e3], f"{Vx} = y")
    e.need(LL)
    c.ex(e, LL)
    mid = f"( {LL} <-> {RR} )"
    c.add("impbid", [f"( {LL} -> {RR} )", f"( {RR} -> {LL} )"], mid)
    m2 = f"( x {MPT} y <-> {RR} )"
    c.add("bitrid", [l7, mid], m2)
    m3 = f"( x {MPT} y <-> x {RHS} y )"
    c.add("bitr4d", [m2, s2], m3)
    goal = eq(MPT, RHS)
    P.s("eqbrrdv", [c.get(f"Rel {MPT}"), c.get(f"Rel {RHS}"), c.get(m3)],
        f"|- ( {H} -> {goal} )")
    return thm(
        "sigma1rprpeq",
        "The pairing of two functions on the nonnegative integers, in the "
        "form of ~ df-prpair , as the intersection of compositions with the "
        "converses of the projections ~ df-nc1st and ~ df-nc2nd .",
        f"|- ( {H} -> {goal} )", P.steps)


def prp():
    parts = ["( F e. Sigma1Rel /\\ G e. Sigma1Rel )", "( Fun F /\\ Fun G )"]
    P, H, c = start(parts)
    for v in ("F", "G"):
        c.th("sigma1relss", F=v)
    e = c.th("sigma1rprpeq", F="F", G="G")
    for j, nm in ((1, "NC1st"), (2, "NC2nd")):
        c.cl(f"sigma1rnc{j}", f"{nm} e. Sigma1Rel")
        c.th("sigma1rcnv", F=nm)
    c.th("sigma1rco", F="F", G="`' NC1st")
    c.th("sigma1rco", F="G", G="`' NC2nd")
    c.th("sigma1rin", F="( `' NC1st o. F )", G="( `' NC2nd o. G )")
    goal = f"{MPT} e. Sigma1Rel"
    c.add("eqeltrd", [e, f"{RHS} e. Sigma1Rel"], goal)
    thm("sigma1rprpair",
        "The pairing of two Sigma-1 definable functions, in the form of "
        "~ df-prpair , is Sigma-1 definable, by ~ sigma1rprpeq , ~ sigma1rnc1 "
        ", ~ sigma1rnc2 , ~ sigma1rcnv , ~ sigma1rco and ~ sigma1rin .",
        f"|- ( {H} -> {goal} )", P.steps)
    P, H, c = start(parts)
    g = c.th("sigma1rprpair", F="F", G="G")
    e = c.th("prpairval", F="F", G="G", V="_V", W="_V")
    goal = "( F prPair G ) e. Sigma1Rel"
    c.add("eqeltrd", [e, g], goal)
    return thm(
        "sigma1rprpairop",
        "The operation ` prPair ` of the computability part applied to two "
        "Sigma-1 definable functions gives a Sigma-1 definable function, "
        "by ~ sigma1rprpair and ~ prpairval .",
        f"|- ( {H} -> {goal} )", P.steps)


def lem():
    F = f"( <_ i^i {X2} )"

    def ss(c):
        c.cl("inss2", f"{F} C_ {X2}")

    def mean(c, m):
        P = c.P
        e1 = P.s("brin", [], f"|- ( x {F} y <-> ( x <_ y /\\ x {X2} y ) )")
        e2 = P.s("brxp", [], f"|- ( x {X2} y <-> ( x e. NN0 /\\ y e. NN0 ) )")
        e3 = P.s("anbi2i", [e2], f"|- ( ( x <_ y /\\ x {X2} y ) <-> ( x <_ y "
                 "/\\ ( x e. NN0 /\\ y e. NN0 ) ) )")
        e4 = P.s("bitri", [e1, e3], f"|- ( x {F} y <-> ( x <_ y /\\ ( x e. "
                 "NN0 /\\ y e. NN0 ) ) )")
        c.need("( x e. NN0 /\\ y e. NN0 )")
        le = c.th("nn0leltp1", M="x", N="y")
        a = "( x <_ y <-> ( x <_ y /\\ ( x e. NN0 /\\ y e. NN0 ) ) )"
        c.add("biantrud", ["( x e. NN0 /\\ y e. NN0 )"], a)
        g0 = f"( x <_ y <-> x {F} y )"
        c.add("bitr4di", [a, e4], g0)
        g = f"( {m} <-> x {F} y )"
        c.add("bitr3d", [le, g0], g)
        return g
    return member(
        "sigma1rle", F, f"( {b(0)} <n ( {b(1)} +n 1n ) )", ss, mean,
        "The order ` <_ ` on the nonnegative integers is Sigma-1 "
        "definable, as ` x < ( y + 1 ) ` .")


relel()
relss()
relex()
relig()
bvf()
satren()
rf()
sat2()
ren2()
shape('al')
shape('ex')
for _k in ('d', 's'):
    dxel(_k)
    clos(_k)
    sb(_k)
fshth()
tshbv()
rens()
idm()
zerom()
sucm()
ltm()
lem()
cnvlem()
lift1("sigma1rcnv", "sigma1rcnvlem", "F", "`' F",
      "The converse of a Sigma-1 definable relation is Sigma-1 definable:  "
      "exchange the two indices of the defining formula by a renaming.")
binlem("in")
lift2("sigma1rin", "sigma1rinlem", "( F i^i G )",
      "The intersection of two Sigma-1 definable relations is Sigma-1 "
      "definable.")
binlem("un")
lift2("sigma1run", "sigma1runlem", "( F u. G )",
      "The union of two Sigma-1 definable relations is Sigma-1 "
      "definable.")
colem()
lift2("sigma1rco", "sigma1rcolem", "( G o. F )",
      "The composition of two Sigma-1 definable relations is Sigma-1 "
      "definable:  ` x ( G o. F ) z ` holds when some ` y ` has ` x F y ` "
      "and ` y G z ` , an unbounded existential quantifier over a "
      "conjunction, by ~ sigma1rcolem .")
ncp()
nclem(1)
nclem(2)
ncm(1)
ncm(2)
cofv()
prpeq()
prp()
