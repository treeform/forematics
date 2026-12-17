"""Coded finite sets ` LSetn ` , coded derivation steps ` Dcn ` and the set
` Drvn ` of codes of derivations of the sequent calculus:  basic facts,
the rules, rule induction, and the agreement of coded derivations with the
derivable sequents ` LKn ` and with provability."""
AUTHOR = "opus"
MOD = "Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.Basic"

S0 = "( SForm ` 0 )"
S1 = "( SForm ` 1 )"
ST0 = "( STerm ` 0 )"
F = f"( ~P {S0} i^i Fin )"
BOUND = ["a", "b", "c", "d", "e", "g", "h", "i", "j", "k", "l", "m",
         "p", "q", "s", "t", "u", "v", "w", "x", "y", "z"]
CLASSES = ["A", "B", "D", "E", "G", "H", "L", "R", "S", "T", "U", "V", "W",
           "X", "Y"]


def sub(text, var, val):
    """Replaces the token ` var ` by ` val ` ."""
    return " ".join(val if w == var else w for w in text.split())


def subs(text, pairs):
    """Replaces several tokens at once."""
    m = dict(pairs)
    return " ".join(m.get(w, w) for w in text.split())


# Parsing of the fragment of set.mm syntax used here.
INFIX = {"u.", '"', "`", "i^i", "\\", "X.", "|`"}
PREFIX = {"~P": "pweqd", "ran": "rneqd", "|^|": "inteqd", "dom": "dmeqd"}
RELS = {"e.", "C_", "=", "=/=", "<", "<_", "|-n", "C."}
CONN = {"/\\", "\\/", "->", "<->"}


def close(t, i, a, b):
    """Index of the bracket closing the one at ` i ` ."""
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
    """Parses a class at ` i ` ; returns (end, node)."""
    x = t[i]
    if x in PREFIX:
        j, a = pclass(t, i + 1)
        return j, ("pre", t[i:j], x, a)
    if x == "{":
        if t[i + 2] == "|":
            j, w = pwff(t, i + 3)
            assert t[j] == "}"
            return j + 1, ("ab", t[i:j + 1], t[i + 1], w)
        j, a = pclass(t, i + 1)
        if t[j] == "}":
            return j + 1, ("sn", t[i:j + 1], a)
        assert t[j] == ","
        k, b = pclass(t, j + 1)
        assert t[k] == "}"
        return k + 1, ("pr", t[i:k + 1], a, b)
    if x == "(":
        if t[i + 2] == "e.":
            j, a = pclass(t, i + 3)
            if t[j] == "|->":
                k, b = pclass(t, j + 1)
                assert t[k] == ")"
                return k + 1, ("mpt", t[i:k + 1], t[i + 1], a, b)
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
    """Parses a wff at ` i ` ; returns (end, node)."""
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
        j, a = pwff(t, i + 1)
        return j, ("not", t[i:j], a)
    if x == "T.":
        return i + 1, ("tru", [x])
    if x == "(":
        e = close(t, i, "(", ")")
        if e + 1 >= len(t) or t[e + 1] not in RELS:
            j, a = pwff(t, i + 1)
            op = t[j]
            assert op in CONN, (op, t[i:e + 1])
            k, b = pwff(t, j + 1)
            if op in ("/\\", "\\/") and t[k] == op:
                l, c = pwff(t, k + 1)
                assert t[l] == ")"
                return l + 1, ("an3" if op == "/\\" else "or3",
                               t[i:l + 1], a, b, c)
            assert t[k] == ")", t[i:k + 1]
            return k + 1, (op, t[i:k + 1], a, b)
    j, a = pclass(t, i)
    rel = t[j]
    k, b = pclass(t, j + 1)
    return k, ("rel", t[i:k], rel, a, b)


def parse(text):
    t = text.split()
    j, n = pwff(t, 0)
    assert j == len(t), text
    return n


def txt(n):
    return " ".join(n[1])


def part(text, i):
    """The ` i ` -th conjunct of a conjunction, as text."""
    n = parse(text)
    assert n[0] in ("/\\", "an3"), text
    return txt(n[2 + i])


def instt(text, vals):
    """Instantiates leading restricted universal quantifiers, as text."""
    for val in vals:
        n = parse(text)
        assert n[0] == "ral", text
        text = sub(txt(n[4]), n[2], val)
    return text


def cons(text):
    """The consequent of an implication, as text."""
    n = parse(text)
    assert n[0] == "->", text
    return txt(n[3])


def ant(text):
    n = parse(text)
    assert n[0] == "->", text
    return txt(n[2])


def conjt(parts):
    """A conjunction of two or three parts as text."""
    if len(parts) == 1:
        return parts[0]
    return "( " + " /\\ ".join(parts) + " )"


class Pf:
    """A list of worksheet steps with fresh step names."""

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
       "\\": "difeq12d", "X.": "xpeq12d", "|`": "reseq12d"}
WEQ = {"/\\": "anbi12d", "->": "imbi12d", "\\/": "orbi12d",
       "<->": "bibi12d", "an3": "3anbi123d", "or3": "3orbi123d"}
REQ = {"e.": "eleq12d", "C_": "sseq12d", "=": "eqeq12d", "=/=": "neeq12d"}


def ceq(P, ph, n, var, val):
    """Proves ` ( ph -> X = X' ) ` for the class node ` n ` ."""
    old = txt(n)
    new = sub(old, var, val)
    if var not in n[1]:
        return new, P.s("eqidd", [], f"|- ( {ph} -> {old} = {old} )")
    k = n[0]
    stmt = f"|- ( {ph} -> {old} = {new} )"
    if k == "atom":
        return new, P.s("id", [], stmt)
    if k == "pre":
        h = [ceq(P, ph, n[3], var, val)[1]]
        ref = PREFIX[n[2]]
    elif k == "sn":
        h = [ceq(P, ph, n[2], var, val)[1]]
        ref = "sneqd"
    elif k == "pr":
        h = [ceq(P, ph, c, var, val)[1] for c in n[2:4]]
        ref = "preq12d"
    elif k == "ab":
        assert n[2] != var
        h = [weq(P, ph, n[3], var, val)[1]]
        ref = "abbidv"
    elif k == "mpt":
        assert n[2] != var
        if var in n[3][1]:
            h = [ceq(P, ph, c, var, val)[1] for c in n[3:5]]
            ref = "mpteq12dv"
        else:
            h = [ceq(P, ph, n[4], var, val)[1]]
            ref = "mpteq2dv"
    elif k == "bin":
        h = [ceq(P, ph, c, var, val)[1] for c in n[3:5]]
        ref = CEQ[n[2]]
    else:
        a, o, b = n[2:5]
        h = [ceq(P, ph, c, var, val)[1] for c in (o, a, b)]
        ref = "oveq123d"
    return new, P.s(ref, h, stmt)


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
    if k == "rel":
        h = [ceq(P, ph, c, var, val)[1] for c in n[3:5]]
        if n[2] in REQ:
            return new, P.s(REQ[n[2]], h, stmt)
        return new, P.s("breq12d", h, stmt)
    h = [weq(P, ph, c, var, val)[1] for c in n[2:]]
    return new, P.s(WEQ[k], h, stmt)


def eqhyp(P, text, var, val):
    """Proves ` ( var = val -> ( text <-> text' ) ) ` ."""
    return weq(P, f"{var} = {val}", parse(text), var, val)


def ceqhyp(P, text, var, val):
    """Proves ` ( var = val -> X = X' ) ` for a class ` text ` ."""
    t = text.split()
    j, n = pclass(t, 0)
    assert j == len(t)
    return ceq(P, f"{var} = {val}", n, var, val)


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

    def sub(self, extra, split=False):
        c = Ctx(self.P, f"( {self.s} /\\ {extra} )", self)
        c.facts[extra] = self.P.s("simpr", [], f"|- ( {c.s} -> {extra} )")
        if split:
            c.splitall(extra)
        return c

    def has(self, rhs):
        if rhs in self.facts:
            return True
        return self.parent is not None and self.parent.has(rhs)

    def get(self, rhs):
        if rhs in self.facts:
            return self.facts[rhs]
        if self.parent is None:
            raise KeyError(f"{self.s} -> {rhs}")
        n = self.parent.get(rhs)
        return self.add("adantr", [n], rhs)

    def add(self, ref, hyps, rhs):
        hs = [self.get(h) if " " in h else h for h in hyps]
        n = self.P.s(ref, hs, f"|- ( {self.s} -> {rhs} )")
        self.facts[rhs] = n
        return n

    def cl(self, ref, rhs, hyps=()):
        """Adds a closed fact, weakened into the context."""
        if self.has(rhs):
            return self.get(rhs)
        n = self.P.s(ref, list(hyps), f"|- {rhs}")
        return self.add("a1i", [n], rhs)

    def use(self, c, parts, rhs):
        """Applies the closed step ` c ` , ` ( ( parts ) -> rhs ) ` ."""
        if len(parts) == 1:
            return self.add("syl", [parts[0], c], rhs)
        r = {2: "syl2anc", 3: "syl3anc"}[len(parts)]
        return self.add(r, list(parts) + [c], rhs)

    def app(self, ref, parts, rhs, hyps=()):
        """Applies the closed theorem ` ref ` to known facts."""
        if len(parts) == 1:
            c = self.P.s(ref, list(hyps), f"|- ( {parts[0]} -> {rhs} )")
        else:
            an = " /\\ ".join(parts)
            c = self.P.s(ref, list(hyps), f"|- ( ( {an} ) -> {rhs} )")
        return self.use(c, parts, rhs)

    def appc(self, ref, h, rhs, hyps=()):
        """Applies ` ( h -> rhs ) ` where ` h ` is a nested conjunction."""
        self.conj(h)
        c = self.P.s(ref, list(hyps), f"|- ( {h} -> {rhs} )")
        return self.add("syl", [h, c], rhs)

    def conj(self, text):
        """Proves a (nested) conjunction from its parts."""
        if self.has(text):
            return self.get(text)
        n = parse(text)
        if n[0] == "/\\":
            a, b = txt(n[2]), txt(n[3])
            self.conj(a)
            self.conj(b)
            return self.add("jca", [a, b], text)
        if n[0] == "an3":
            ps = [txt(c) for c in n[2:5]]
            for p in ps:
                self.conj(p)
            return self.add("3jca", ps, text)
        return self.get(text)

    def split(self, rhs):
        """Adds the conjuncts of a known conjunction as facts."""
        n = parse(rhs)
        if n[0] == "/\\":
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

    def splitall(self, rhs):
        n = parse(rhs)
        if n[0] in ("/\\", "an3"):
            for c in self.split(rhs):
                self.splitall(c)

    def part(self, rhs, i):
        return self.split(rhs)[i]

    def inst(self, rhs, vals):
        """Instantiates the leading restricted quantifiers of a fact."""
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

    def mp(self, imp):
        """From the known fact ` ( H -> C ) ` and ` H ` , the fact ` C ` ."""
        n = parse(imp)
        assert n[0] == "->"
        h, c = txt(n[2]), txt(n[3])
        self.conj(h)
        self.add("mpd", [h, imp], c)
        return c

    def rexi(self, ex, val):
        """Proves ` ex ` = ` E. x e. A body ` from ` val e. A ` and body."""
        n = parse(ex)
        assert n[0] == "rex"
        v, dom = n[2], txt(n[3])
        new, e = weq(self.P, f"{v} = {val}", n[4], v, val)
        r = self.P.s("rspcev", [e],
                     f"|- ( ( {val} e. {dom} /\\ {new} ) -> {ex} )")
        return self.use(r, [f"{val} e. {dom}", new], ex)

    def rename(self, ex, w):
        """From the known ` E. x e. A body ` , the same with ` w ` for ` x ` ."""
        n = parse(ex)
        v, dom = n[2], txt(n[3])
        new, e = weq(self.P, f"{v} = {w}", n[4], v, w)
        rhs = f"E. {w} e. {dom} {new}"
        b = self.P.s("cbvrexvw", [e], f"|- ( {ex} <-> {rhs} )")
        self.add("sylib", [ex, b], rhs)
        return rhs

    def rexe(self, ex, fn, w=None):
        """Uses the known ` E. x e. A body ` :  ` fn(c2) ` proves a goal in
        the context with ` x e. A ` and ` body ` ; returns the goal.  With
        ` w ` the bound variable is renamed to ` w ` first."""
        if w is None and parse(ex)[2] in self.s.split():
            used = set(self.s.split()) | set(ex.split())
            w = next(x for x in ("j", "k", "m", "c", "w", "y", "z")
                     if x not in used)
        if w is not None:
            ex = self.rename(ex, w)
        n = parse(ex)
        assert n[0] == "rex"
        v, dom, body = n[2], txt(n[3]), txt(n[4])
        c1 = self.sub(f"{v} e. {dom}")
        c2 = c1.sub(body)
        g = fn(c2)
        assert v not in g.split(), (v, g)
        a = self.P.s("ex", [c2.get(g)], f"|- ( {c1.s} -> ( {body} -> {g} ) )")
        b = self.P.s("rexlimdva", [a], f"|- ( {self.s} -> ( {ex} -> {g} ) )")
        self.add("mpd", [ex, b], g)
        return g

    def ded(self, c2, g):
        """From ` g ` in the child context ` c2 = self.sub(h) ` , the fact
        ` ( h -> g ) ` ."""
        h = c2.s[len(self.s) + 6:-2]
        assert c2.s == f"( {self.s} /\\ {h} )"
        self.add("ex", [c2.get(g)], f"( {h} -> {g} )")
        return f"( {h} -> {g} )"

    def eq(self, a, b):
        """The fact ` a = b ` , from a known ` a = b ` or ` b = a ` ."""
        if self.has(f"{a} = {b}"):
            return f"{a} = {b}"
        if self.has(f"{b} = {a}"):
            self.add("eqcomd", [f"{b} = {a}"], f"{a} = {b}")
            return f"{a} = {b}"
        raise KeyError(f"{a} = {b}")

    def trans(self, *terms):
        """From known equalities between consecutive terms, the first equals
        the last."""
        for k in range(1, len(terms)):
            self.eq(terms[k - 1], terms[k])
        acc = f"{terms[0]} = {terms[1]}"
        for k in range(2, len(terms)):
            new = f"{terms[0]} = {terms[k]}"
            if not self.has(new):
                self.add("eqtrd", [acc, f"{terms[k - 1]} = {terms[k]}"], new)
            acc = new
        return acc


def rr(c, body, v, dom, ref="ralrimiva"):
    """From ` ( ( ph /\\ v e. dom ) -> body ) ` in ` c ` , the parent fact."""
    rhs = f"A. {v} e. {dom} {body}"
    p = c.parent
    n = c.P.s(ref, [c.get(body)], f"|- ( {p.s} -> {rhs} )")
    p.facts[rhs] = n
    return rhs


def intro(c, text, leaf):
    """Proves ` text ` in ` c ` by introducing conjunctions, restricted
    universal quantifiers and implications; ` leaf(c, text) ` proves the
    rest."""
    if c.has(text):
        return c.get(text)
    n = parse(text)
    k = n[0]
    if k in ("/\\", "an3"):
        ps = [txt(x) for x in n[2:]]
        for p in ps:
            intro(c, p, leaf)
        return c.add("jca" if k == "/\\" else "3jca", ps, text)
    if k == "ral":
        v, dom, body = n[2], txt(n[3]), txt(n[4])
        c2 = c.sub(f"{v} e. {dom}")
        intro(c2, body, leaf)
        rr(c2, body, v, dom)
        return c.get(text)
    if k == "->":
        h, g = txt(n[2]), txt(n[3])
        c2 = c.sub(h, split=True)
        intro(c2, g, leaf)
        return c.add("ex", [c2.get(g)], text)
    leaf(c, text)
    return c.get(text)


def dvs(theorem):
    """Distinct variable lines for the bound variables used."""
    words = set(theorem["concl"].split())
    for _, h in theorem["hyps"]:
        words.update(h.split())
    used = set()
    for st in theorem["steps"]:
        used.update(st[3].split())
    used |= words
    bv = [v for v in BOUND if v in used]
    cv = [v for v in CLASSES if v in words]
    out = []
    if len(bv) > 1:
        out.append("$d " + " ".join(bv) + " $.")
    for b in bv:
        for c in cv:
            out.append(f"$d {b} {c} $.")
    return out


def thm(label, text, concl, steps, hyps=()):
    t = dict(label=label, lean=None, module=MOD, text=text,
             hyps=list(hyps), concl=concl, steps=steps)
    t["dvlines"] = dvs(t)
    return t


# Coded finite sets.

LSV = "( ran ( i e. NN0 |-> ( L NCNth i ) ) \\ { 0 } )"
LSL = "( ran ( i e. NN0 |-> ( l NCNth i ) ) \\ { 0 } )"
DFL = f"|- LSetn = ( l e. NN0 |-> {LSL} )"


def lsel(L, A="A", i="i"):
    """The membership statement of ~ lsetnel for ` L ` , ` A ` ."""
    return (f"( {A} e. ( LSetn ` {L} ) <-> ( {A} =/= 0 /\\ "
            f"E. {i} e. NN0 {A} = ( {L} NCNth {i} ) ) )")


def lsetnval():
    P = Pf()
    _, e = ceqhyp(P, LSL, "l", "L")
    df = P.s("df-lsetn", [], DFL)
    mp = "( i e. NN0 |-> ( L NCNth i ) )"
    a = P.s("nn0ex", [], "|- NN0 e. _V")
    b = P.s("mptexg", [], f"|- ( NN0 e. _V -> {mp} e. _V )")
    c = P.s("ax-mp", [a, b], f"|- {mp} e. _V")
    d = P.s("rnexg", [], f"|- ( {mp} e. _V -> ran {mp} e. _V )")
    f = P.s("ax-mp", [c, d], f"|- ran {mp} e. _V")
    g = P.s("difexg", [], f"|- ( ran {mp} e. _V -> {LSV} e. _V )")
    h = P.s("ax-mp", [f, g], f"|- {LSV} e. _V")
    P.s("fvmpt", [e, df, h], f"|- ( L e. NN0 -> ( LSetn ` L ) = {LSV} )")
    return thm(
        "lsetnval",
        "Value of the coded finite set:  the nonzero entries of the "
        "sequence coded by ` L ` .",
        f"|- ( L e. NN0 -> ( LSetn ` L ) = {LSV} )", P.steps)


def lsetnel():
    P = Pf()
    c = Ctx(P, "L e. NN0", parts=["L e. NN0"])
    c.app("lsetnval", ["L e. NN0"], f"( LSetn ` L ) = {LSV}")
    a = c.add("eleq2d", [f"( LSetn ` L ) = {LSV}"],
              f"( A e. ( LSetn ` L ) <-> A e. {LSV} )")
    mp = "( i e. NN0 |-> ( L NCNth i ) )"
    rng = f"ran {mp}"
    ex = "E. i e. NN0 A = ( L NCNth i )"
    e1 = P.s("eldifsn", [], f"|- ( A e. {LSV} <-> ( A e. {rng} /\\ "
             "A =/= 0 ) )")
    eq = P.s("eqid", [], f"|- {mp} = {mp}")
    o = P.s("ovex", [], "|- ( L NCNth i ) e. _V")
    r = P.s("rgenw", [o], "|- A. i e. NN0 ( L NCNth i ) e. _V")
    e2 = P.s("elrnmptg", [eq], "|- ( A. i e. NN0 ( L NCNth i ) e. _V -> "
             f"( A e. {rng} <-> {ex} ) )")
    e3 = P.s("ax-mp", [r, e2], f"|- ( A e. {rng} <-> {ex} )")
    e4 = P.s("anbi1i", [e3], f"|- ( ( A e. {rng} /\\ A =/= 0 ) <-> "
             f"( {ex} /\\ A =/= 0 ) )")
    e5 = P.s("ancom", [], f"|- ( ( {ex} /\\ A =/= 0 ) <-> "
             f"( A =/= 0 /\\ {ex} ) )")
    e6 = P.s("3bitri", [e1, e4, e5], f"|- ( A e. {LSV} <-> "
             f"( A =/= 0 /\\ {ex} ) )")
    P.s("bitrdi", [a, e6], f"|- ( L e. NN0 -> {lsel('L')} )")
    return thm(
        "lsetnel",
        "Membership in a coded finite set:  the nonzero entries of the "
        "coded sequence.",
        f"|- ( L e. NN0 -> {lsel('L')} )", P.steps)


def lsetndm(c, x, L):
    """From ` x e. ( LSetn ` L ) ` in ` c ` , ` L e. NN0 ` ."""
    a = c.P.s("elfvdm", [], f"|- ( {x} e. ( LSetn ` {L} ) -> "
              f"{L} e. dom LSetn )")
    c.add("syl", [f"{x} e. ( LSetn ` {L} )", a], f"{L} e. dom LSetn")
    df = c.P.s("df-lsetn", [], DFL)
    d = c.P.s("dmmptss", [df], "|- dom LSetn C_ NN0")
    c.add("a1i", [d], "dom LSetn C_ NN0")
    c.add("sseldd", ["dom LSetn C_ NN0", f"{L} e. dom LSetn"],
          f"{L} e. NN0")


def lsetnmem(c, x, L, i="i"):
    """From ` x e. ( LSetn ` L ) ` and ` L e. NN0 ` , the two facts."""
    bi = lsel(L, x, i)
    s = c.P.s("lsetnel", [], f"|- ( {L} e. NN0 -> {bi} )")
    c.add("syl", [f"{L} e. NN0", s], bi)
    rhs = bi.split(" <-> ", 1)[1][:-2]
    c.add("mpbid", [f"{x} e. ( LSetn ` {L} )", bi], rhs)
    return c.split(rhs)


def lsetnmemi(c, x, L, i="i"):
    """From ` x =/= 0 ` and ` E. i ... ` and ` L e. NN0 ` ,
    ` x e. ( LSetn ` L ) ` ."""
    bi = lsel(L, x, i)
    s = c.P.s("lsetnel", [], f"|- ( {L} e. NN0 -> {bi} )")
    c.add("syl", [f"{L} e. NN0", s], bi)
    rhs = bi.split(" <-> ", 1)[1][:-2]
    c.conj(rhs)
    return c.add("mpbird", [rhs, bi], f"{x} e. ( LSetn ` {L} )")


def lsetnss():
    P = Pf()
    H = "x e. ( LSetn ` L )"
    c = Ctx(P, H, parts=[H])
    lsetndm(c, "x", "L")
    ne, ex = lsetnmem(c, "x", "L")

    def body(c2):
        c2.app("ncnthcl", ["L e. NN0", "i e. NN0"], "( L NCNth i ) e. NN0")
        c2.add("eqeltrd", ["x = ( L NCNth i )", "( L NCNth i ) e. NN0"],
               "x e. NN0")
        return "x e. NN0"
    c.rexe(ex, body)
    c.add("jca", ["x e. NN0", "x =/= 0"], "( x e. NN0 /\\ x =/= 0 )")
    e = P.s("elnnne0", [], "|- ( x e. NN <-> ( x e. NN0 /\\ x =/= 0 ) )")
    c.add("sylibr", ["( x e. NN0 /\\ x =/= 0 )", e], "x e. NN")
    P.s("ssriv", [c.get("x e. NN")], "|- ( LSetn ` L ) C_ NN")
    return thm(
        "lsetnss",
        "A coded finite set is a set of positive integers.",
        "|- ( LSetn ` L ) C_ NN", P.steps)


def lsetnfi():
    P = Pf()
    H = "L e. NN0"
    fz = "( 0 ..^ L )"
    mp = f"( k e. {fz} |-> ( L NCNth k ) )"
    c = Ctx(P, H, parts=[H])
    c2 = c.sub("x e. ( LSetn ` L )")
    ne, ex = lsetnmem(c2, "x", "L")

    def body(c3):
        c3.add("neneqd", ["x =/= 0"], "-. x = 0")
        c4 = c3.sub("L <_ i")
        c4.app("ncnthfs", ["L e. NN0", "i e. NN0", "L <_ i"],
               "( L NCNth i ) = 0")
        c4.add("eqtrd", ["x = ( L NCNth i )", "( L NCNth i ) = 0"], "x = 0")
        c3.add("ex", [c4.get("x = 0")], "( L <_ i -> x = 0 )")
        c3.add("mtod", ["-. x = 0", "( L <_ i -> x = 0 )"], "-. L <_ i")
        c3.app("nn0re", ["i e. NN0"], "i e. RR")
        c3.app("nn0re", ["L e. NN0"], "L e. RR")
        c3.add("ltnled", ["i e. RR", "L e. RR"], "( i < L <-> -. L <_ i )")
        c3.add("mpbird", ["-. L <_ i", "( i < L <-> -. L <_ i )"], "i < L")
        c3.app("nn0z", ["L e. NN0"], "L e. ZZ")
        c3.conj("( i e. NN0 /\\ L e. ZZ /\\ i < L )")
        e = P.s("elfzo0z", [], f"|- ( i e. {fz} <-> ( i e. NN0 /\\ "
                "L e. ZZ /\\ i < L ) )")
        c3.add("sylibr", ["( i e. NN0 /\\ L e. ZZ /\\ i < L )", e],
               f"i e. {fz}")
        c3.cl("ovex", "( L NCNth i ) e. _V")
        eq = P.s("eqid", [], f"|- {mp} = {mp}")
        _, e2 = ceqhyp(P, "( L NCNth k )", "k", "i")
        c3.app("elrnmpt1s", [f"i e. {fz}", "( L NCNth i ) e. _V"],
               f"( L NCNth i ) e. ran {mp}", hyps=[eq, e2])
        c3.add("eqeltrd", ["x = ( L NCNth i )",
                           f"( L NCNth i ) e. ran {mp}"], f"x e. ran {mp}")
        return f"x e. ran {mp}"
    c2.rexe(ex, body)
    a = c.add("ex", [c2.get(f"x e. ran {mp}")],
              f"( x e. ( LSetn ` L ) -> x e. ran {mp} )")
    c.add("ssrdv", [a], f"( LSetn ` L ) C_ ran {mp}")
    f1 = P.s("fzofi", [], f"|- {fz} e. Fin")
    f2 = P.s("mptfi", [], f"|- ( {fz} e. Fin -> {mp} e. Fin )")
    f3 = P.s("ax-mp", [f1, f2], f"|- {mp} e. Fin")
    f4 = P.s("rnfi", [], f"|- ( {mp} e. Fin -> ran {mp} e. Fin )")
    f5 = P.s("ax-mp", [f3, f4], f"|- ran {mp} e. Fin")
    c.add("a1i", [f5], f"ran {mp} e. Fin")
    c.app("ssfi", [f"ran {mp} e. Fin", f"( LSetn ` L ) C_ ran {mp}"],
          "( LSetn ` L ) e. Fin")
    yes = c.get("( LSetn ` L ) e. Fin")
    df = P.s("df-lsetn", [], DFL)
    d = P.s("dmmptss", [df], "|- dom LSetn C_ NN0")
    d1 = P.s("sseli", [d], "|- ( L e. dom LSetn -> L e. NN0 )")
    d2 = P.s("con3i", [d1], "|- ( -. L e. NN0 -> -. L e. dom LSetn )")
    d3 = P.s("ndmfv", [], "|- ( -. L e. dom LSetn -> "
             "( LSetn ` L ) = (/) )")
    d4 = P.s("syl", [d2, d3], "|- ( -. L e. NN0 -> ( LSetn ` L ) = (/) )")
    d5 = P.s("0fi", [], "|- (/) e. Fin")
    no = P.s("eqeltrdi", [d4, d5], "|- ( -. L e. NN0 -> "
             "( LSetn ` L ) e. Fin )")
    P.s("pm2.61i", [yes, no], "|- ( LSetn ` L ) e. Fin")
    return thm(
        "lsetnfi",
        "A coded finite set is finite:  the entries of the sequence coded "
        "by ` L ` at positions ` L ` and beyond are zero, by ~ ncnthfs .",
        "|- ( LSetn ` L ) e. Fin", P.steps)


def lsetn0():
    P = Pf()
    H = "x e. ( LSetn ` 0 )"
    c = Ctx(P, H, parts=[H])
    c.cl("0nn0", "0 e. NN0")
    ne, ex = lsetnmem(c, "x", "0")

    def body(c2):
        c2.app("ncnthz", ["i e. NN0"], "( 0 NCNth i ) = 0")
        c2.add("eqtrd", ["x = ( 0 NCNth i )", "( 0 NCNth i ) = 0"], "x = 0")
        return "x = 0"
    c.rexe(ex, body)
    c.add("neneqd", ["x =/= 0"], "-. x = 0")
    a = P.s("pm2.65i", [c.get("x = 0"), c.get("-. x = 0")],
            "|- -. x e. ( LSetn ` 0 )")
    b = P.s("a1i", [a], "|- ( T. -> -. x e. ( LSetn ` 0 ) )")
    d = P.s("eq0rdv", [b], "|- ( T. -> ( LSetn ` 0 ) = (/) )")
    P.s("mptru", [d], "|- ( LSetn ` 0 ) = (/)")
    return thm(
        "lsetn0",
        "Zero codes the empty set.",
        "|- ( LSetn ` 0 ) = (/)", P.steps)


def lsetncons_gen(zero):
    """Cons onto a coded set:  ` A ` positive, or ` A = 0 ` ."""
    P = Pf()
    A = "0" if zero else "A"
    PP = f"( {A} NCPair L )"
    LHS = f"( LSetn ` {PP} )"
    RHS = "( LSetn ` L )" if zero else "( { A } u. ( LSetn ` L ) )"
    if zero:
        c = Ctx(P, "L e. NN0", parts=["L e. NN0"])
        c.cl("0nn0", "0 e. NN0")
    else:
        c = Ctx(P, "( A e. NN /\\ L e. NN0 )", parts=["A e. NN", "L e. NN0"])
        c.app("nnnn0", ["A e. NN"], "A e. NN0")
    c.app("ncpaircl", [f"{A} e. NN0", "L e. NN0"], f"{PP} e. NN0")
    LL = "( LSetn ` L )"
    # Forward inclusion.
    cf = c.sub(f"x e. {LHS}")
    ne, ex = lsetnmem(cf, "x", PP)
    goal = f"x e. {RHS}"

    def body(c2):
        c3 = c2.sub("i = 0")
        c3.add("oveq2d", ["i = 0"], f"( {PP} NCNth i ) = ( {PP} NCNth 0 )")
        c3.app("ncnthcons0", [f"{A} e. NN0", "L e. NN0"],
               f"( {PP} NCNth 0 ) = {A}")
        c3.trans("x", f"( {PP} NCNth i )", f"( {PP} NCNth 0 )", A)
        if zero:
            c3.add("neneqd", ["x =/= 0"], "-. x = 0")
            c3.add("pm2.21dd", ["x = 0", "-. x = 0"], goal)
        else:
            e = P.s("velsn", [], "|- ( x e. { A } <-> x = A )")
            c3.add("sylibr", ["x = A", e], "x e. { A }")
            c3.app("elun1", ["x e. { A }"], goal)
        i0 = c2.ded(c3, goal)
        c4 = c2.sub("i e. NN")
        c4.app("nnm1nn0", ["i e. NN"], "( i - 1 ) e. NN0")
        c4.app("nncn", ["i e. NN"], "i e. CC")
        c4.app("npcan1", ["i e. CC"], "( ( i - 1 ) + 1 ) = i")
        c4.add("oveq2d", ["( ( i - 1 ) + 1 ) = i"],
               f"( {PP} NCNth ( ( i - 1 ) + 1 ) ) = ( {PP} NCNth i )")
        c4.app("ncnthconssuc", [f"{A} e. NN0", "L e. NN0",
                                "( i - 1 ) e. NN0"],
               f"( {PP} NCNth ( ( i - 1 ) + 1 ) ) = "
               "( L NCNth ( i - 1 ) )")
        c4.trans("x", f"( {PP} NCNth i )",
                 f"( {PP} NCNth ( ( i - 1 ) + 1 ) )", "( L NCNth ( i - 1 ) )")
        c4.rexi("E. j e. NN0 x = ( L NCNth j )", "( i - 1 )")
        lsetnmemi(c4, "x", "L", "j")
        if not zero:
            c4.app("elun2", [f"x e. {LL}"], goal)
        i1 = c2.ded(c4, goal)
        e = P.s("elnn0", [], "|- ( i e. NN0 <-> ( i e. NN \\/ i = 0 ) )")
        c2.add("sylib", ["i e. NN0", e], "( i e. NN \\/ i = 0 )")
        c2.add("mpjaod", [i1, i0, "( i e. NN \\/ i = 0 )"], goal)
        return goal
    cf.rexe(ex, body)
    fwd = c.ded(cf, goal)
    # Backward inclusion.
    back = f"x e. {LHS}"
    cb = c.sub(goal)

    def fromL(cc):
        ne2, ex2 = lsetnmem(cc, "x", "L", "j")
        exi = f"E. i e. NN0 x = ( {PP} NCNth i )"

        def body2(c7):
            c7.app("peano2nn0", ["j e. NN0"], "( j + 1 ) e. NN0")
            c7.app("ncnthconssuc", [f"{A} e. NN0", "L e. NN0", "j e. NN0"],
                   f"( {PP} NCNth ( j + 1 ) ) = ( L NCNth j )")
            c7.trans("x", "( L NCNth j )", f"( {PP} NCNth ( j + 1 ) )")
            c7.rexi(exi, "( j + 1 )")
            return exi
        cc.rexe(ex2, body2)
        lsetnmemi(cc, "x", PP)
        return back
    if zero:
        fromL(cb)
    else:
        e = P.s("elun", [], f"|- ( x e. {RHS} <-> ( x e. {{ A }} \\/ "
                f"x e. {LL} ) )")
        disj = f"( x e. {{ A }} \\/ x e. {LL} )"
        cb.add("sylib", [goal, e], disj)
        c5 = cb.sub("x e. { A }")
        e = P.s("velsn", [], "|- ( x e. { A } <-> x = A )")
        c5.add("sylib", ["x e. { A }", e], "x = A")
        c5.app("nnne0", ["A e. NN"], "A =/= 0")
        c5.add("eqnetrd", ["x = A", "A =/= 0"], "x =/= 0")
        c5.app("ncnthcons0", ["A e. NN0", "L e. NN0"],
               f"( {PP} NCNth 0 ) = A")
        c5.trans("x", "A", f"( {PP} NCNth 0 )")
        c5.cl("0nn0", "0 e. NN0")
        c5.rexi(f"E. i e. NN0 x = ( {PP} NCNth i )", "0")
        lsetnmemi(c5, "x", PP)
        j0 = cb.ded(c5, back)
        c6 = cb.sub(f"x e. {LL}")
        fromL(c6)
        j1 = cb.ded(c6, back)
        cb.add("mpjaod", [j0, j1, disj], back)
    bwd = c.ded(cb, back)
    c.add("impbid", [fwd, bwd], f"( x e. {LHS} <-> {goal} )")
    c.add("eqrdv", [f"( x e. {LHS} <-> {goal} )"], f"{LHS} = {RHS}")
    if zero:
        return thm(
            "lsetncons0",
            "Adding a zero entry in front of a coded set does not change "
            "it.", f"|- ( L e. NN0 -> {LHS} = {RHS} )", P.steps)
    return thm(
        "lsetncons",
        "Adding a positive entry ` A ` in front of the sequence coded by "
        "` L ` adds ` A ` to the coded set.",
        f"|- ( ( A e. NN /\\ L e. NN0 ) -> {LHS} = {RHS} )", P.steps)


def lsetnsurj():
    P = Pf()
    ph = "( X e. Fin /\\ X C_ NN )"
    ps = "E. l e. NN0 ( LSetn ` l ) = x"
    vals = ["(/)", "y", "( y u. { z } )", "X"]
    hs = []
    out = []
    for v in vals:
        new, e = eqhyp(P, ps, "x", v)
        hs.append(e)
        out.append(new)
    # Base case.
    c = Ctx(P, ph, parts=["X e. Fin", "X C_ NN"])
    c.cl("0nn0", "0 e. NN0")
    c.cl("lsetn0", "( LSetn ` 0 ) = (/)")
    z = c.rexi(out[0], "0")
    # Induction step.
    H = "( y C_ X /\\ z e. ( X \\ y ) )"
    c1 = c.sub(H, split=True)
    c1.app("eldifi", ["z e. ( X \\ y )"], "z e. X")
    c1.add("sseldd", ["X C_ NN", "z e. X"], "z e. NN")
    c1.app("nnnn0", ["z e. NN"], "z e. NN0")
    c2 = c1.sub(out[1])

    def body(c3):
        c3.app("ncpaircl", ["z e. NN0", "m e. NN0"], "( z NCPair m ) e. NN0")
        c3.app("lsetncons", ["z e. NN", "m e. NN0"],
               "( LSetn ` ( z NCPair m ) ) = ( { z } u. ( LSetn ` m ) )")
        c3.add("uneq2d", ["( LSetn ` m ) = y"],
               "( { z } u. ( LSetn ` m ) ) = ( { z } u. y )")
        c3.cl("uncom", "( { z } u. y ) = ( y u. { z } )")
        c3.trans("( LSetn ` ( z NCPair m ) )", "( { z } u. ( LSetn ` m ) )",
                 "( { z } u. y )", "( y u. { z } )")
        c3.rexi(out[2], "( z NCPair m )")
        return out[2]
    c2.rexe(out[1], body, w="m")
    step = P.s("ex", [c2.get(out[2])],
               f"|- ( {c1.s} -> ( {out[1]} -> {out[2]} ) )")
    fin = c.get("X e. Fin")
    P.s("findcard2d", hs + [c.get(out[0]), step, fin], f"|- ( {ph} -> {out[3]} )")
    return thm(
        "lsetnsurj",
        "Every finite set of positive integers is coded by a nonnegative "
        "integer.  The proof is by induction on finite sets, adding one "
        "element at a time with ~ lsetncons .",
        f"|- ( {ph} -> {out[3]} )", P.steps)


def nn0fact(c, t):
    """Proves ` t e. NN0 ` from a membership fact in the context."""
    goal = f"{t} e. NN0"
    if c.has(goal):
        return goal
    if t.isdigit():
        return c.cl(f"{t}nn0", goal) and goal
    n = pclass(t.split(), 0)[1]
    if n[0] == "ov" and txt(n[3]) == "NCPair":
        a, b = txt(n[2]), txt(n[4])
        nn0fact(c, a)
        nn0fact(c, b)
        c.app("ncpaircl", [f"{a} e. NN0", f"{b} e. NN0"], goal)
        return goal
    if c.has(f"{t} e. NN"):
        c.app("nnnn0", [f"{t} e. NN"], goal)
        return goal
    if c.has(f"{t} e. Drvn"):
        c.app("drvnnn", [f"{t} e. Drvn"], f"{t} e. NN")
        c.app("nnnn0", [f"{t} e. NN"], goal)
        return goal
    for lv in ("0", "1", "( 0 + 1 )"):
        sf = f"( SForm ` {lv} )"
        if c.has(f"{t} e. {sf}"):
            c.cl("sformss", f"{sf} C_ NN0")
            c.add("sseldd", [f"{sf} C_ NN0", f"{t} e. {sf}"], goal)
            return goal
    if c.has(f"{t} e. {ST0}"):
        c.app("stermelnn0", [f"{t} e. {ST0}"], goal)
        return goal
    raise KeyError(goal)


NNCON = {"=n": "fceqnn", "=/=n": "fcnenn", "<n": "fcltnn", "-.<n": "fcnltnn",
         "/\\n": "fcannn", "\\/n": "fcornn"}


def caseor(c, d, g, leaf):
    """Proves ` ( d -> g ) ` in ` c ` for a disjunction of restricted
    existentials and equations; ` leaf(c, eq) ` handles an equation."""
    n = parse(d)
    k = n[0]
    rhs = f"( {d} -> {g} )"
    if k == "\\/":
        a, b = txt(n[2]), txt(n[3])
        caseor(c, a, g, leaf)
        caseor(c, b, g, leaf)
        c.add("jaod", [f"( {a} -> {g} )", f"( {b} -> {g} )"], rhs)
        return rhs
    if k == "rex":
        v, dom, body = n[2], txt(n[3]), txt(n[4])
        c1 = c.sub(f"{v} e. {dom}")
        caseor(c1, body, g, leaf)
        n2 = c.P.s("rexlimdva", [c1.get(f"( {body} -> {g} )")],
                   f"|- ( {c.s} -> {rhs} )")
        c.facts[rhs] = n2
        return rhs
    leaf(c, d)
    return rhs


def sform0nn(P):
    """Adds the closed step ` ( SForm ` 0 ) C_ NN ` ."""
    H = f"x e. {S0}"
    c = Ctx(P, H, parts=[H])
    c.cl("0nn0", "0 e. NN0")
    inv = P.s("sforminv", [], "")
    P.steps.pop()
    P.n -= 1
    D = ("( ( E. a e. ( STerm ` 0 ) E. b e. ( STerm ` 0 ) ( ( x = ( a =n b ) "
         "\\/ x = ( a =/=n b ) ) \\/ ( x = ( a <n b ) \\/ x = ( a -.<n b ) ) ) "
         "\\/ ( x = T.n \\/ x = F.n ) ) \\/ ( E. a e. ( SForm ` 0 ) E. b e. "
         "( SForm ` 0 ) ( x = ( a /\\n b ) \\/ x = ( a \\/n b ) ) \\/ E. a e. "
         "( SForm ` ( 0 + 1 ) ) ( x = ( A.n ` a ) \\/ x = ( E.n ` a ) ) ) )")
    c.app("sforminv", ["0 e. NN0", H], D)

    def leaf(cc, eq):
        C = eq.split(" = ", 1)[1]
        t = C.split()
        if len(t) == 1:
            cc.cl("fctopnn" if C == "T.n" else "fcbotnn", f"{C} e. NN")
        elif t[1] in ("A.n", "E.n"):
            nn0fact(cc, t[3])
            cc.app("fcalnn" if t[1] == "A.n" else "fcexnn",
                   [f"{t[3]} e. NN0"], f"{C} e. NN")
        else:
            nn0fact(cc, t[1])
            nn0fact(cc, t[3])
            cc.app(NNCON[t[2]], [f"{t[1]} e. NN0", f"{t[3]} e. NN0"],
                   f"{C} e. NN")
        e = P.s("eleq1", [], f"|- ( {eq} -> ( x e. NN <-> {C} e. NN ) )")
        cc.add("syl5ibrcom", [f"{C} e. NN", e], f"( {eq} -> x e. NN )")
    caseor(c, D, "x e. NN", leaf)
    c.mp(f"( {D} -> x e. NN )")
    return P.s("ssriv", [c.get("x e. NN")], f"|- {S0} C_ NN")


def lsetnfpw():
    P = Pf()
    H = f"X e. {F}"
    nn = sform0nn(P)
    c = Ctx(P, H, parts=[H])
    e = P.s("elfpw", [], f"|- ( X e. {F} <-> ( X C_ {S0} /\\ X e. Fin ) )")
    c.add("sylib", [H, e], f"( X C_ {S0} /\\ X e. Fin )")
    c.splitall(f"( X C_ {S0} /\\ X e. Fin )")
    c.add("a1i", [nn], f"{S0} C_ NN")
    c.add("sstrd", [f"X C_ {S0}", f"{S0} C_ NN"], "X C_ NN")
    goal = "E. l e. NN0 ( LSetn ` l ) = X"
    c.app("lsetnsurj", ["X e. Fin", "X C_ NN"], goal)
    return thm(
        "lsetnfpw",
        "Every finite set of formulas is coded by a nonnegative integer:  "
        "codes of formulas are positive, as every constructor of formulas "
        "gives a positive code, by ~ sforminv .",
        f"|- ( {H} -> {goal} )", P.steps)


# Derivation steps.

DCV = "( ( S NCPair X ) + 1 )"


def dcnval():
    P = Pf()
    _, e1 = ceqhyp(P, "( ( s NCPair x ) + 1 )", "s", "S")
    _, e2 = ceqhyp(P, "( ( S NCPair x ) + 1 )", "x", "X")
    df = P.s("df-dcn", [], "|- Dcn = ( s e. NN0 , x e. NN0 |-> "
             "( ( s NCPair x ) + 1 ) )")
    o = P.s("ovex", [], f"|- {DCV} e. _V")
    stmt = f"|- ( ( S e. NN0 /\\ X e. NN0 ) -> ( S Dcn X ) = {DCV} )"
    P.s("ovmpo", [e1, e2, df, o], stmt)
    return thm("dcnval", "Value of the code of a derivation step.", stmt,
               P.steps)


def dcnctx(P):
    c = Ctx(P, "( S e. NN0 /\\ X e. NN0 )", parts=["S e. NN0", "X e. NN0"])
    c.app("dcnval", ["S e. NN0", "X e. NN0"], f"( S Dcn X ) = {DCV}")
    c.app("ncpaircl", ["S e. NN0", "X e. NN0"], "( S NCPair X ) e. NN0")
    return c


def dcnnn():
    P = Pf()
    c = dcnctx(P)
    c.app("nn0p1nn", ["( S NCPair X ) e. NN0"], f"{DCV} e. NN")
    c.add("eqeltrd", [f"( S Dcn X ) = {DCV}", f"{DCV} e. NN"],
          "( S Dcn X ) e. NN")
    return thm("dcnnn", "The code of a derivation step is a positive "
               "integer.", f"|- ( {c.s} -> ( S Dcn X ) e. NN )", P.steps)


def dcncon():
    P = Pf()
    c = dcnctx(P)
    C = "( S Dcn X )"
    c.app("dcnnn", ["S e. NN0", "X e. NN0"], f"{C} e. NN")
    _, e = ceqhyp(P, "( NC1st ` ( d - 1 ) )", "d", C)
    df = P.s("df-dconcn", [], "|- DConcn = ( d e. NN |-> "
             "( NC1st ` ( d - 1 ) ) )")
    f = P.s("fvex", [], f"|- ( NC1st ` ( {C} - 1 ) ) e. _V")
    c.app("fvmpt", [f"{C} e. NN"], f"( DConcn ` {C} ) = "
          f"( NC1st ` ( {C} - 1 ) )", hyps=[e, df, f])
    c.add("oveq1d", [f"{C} = {DCV}"], f"( {C} - 1 ) = ( {DCV} - 1 )")
    c.app("nn0cn", ["( S NCPair X ) e. NN0"], "( S NCPair X ) e. CC")
    c.cl("ax-1cn", "1 e. CC")
    c.app("pncan", ["( S NCPair X ) e. CC", "1 e. CC"],
          f"( {DCV} - 1 ) = ( S NCPair X )")
    c.trans(f"( {C} - 1 )", f"( {DCV} - 1 )", "( S NCPair X )")
    c.add("fveq2d", [f"( {C} - 1 ) = ( S NCPair X )"],
          f"( NC1st ` ( {C} - 1 ) ) = ( NC1st ` ( S NCPair X ) )")
    c.app("nc1stpair", ["S e. NN0", "X e. NN0"],
          "( NC1st ` ( S NCPair X ) ) = S")
    c.trans(f"( DConcn ` {C} )", f"( NC1st ` ( {C} - 1 ) )",
            "( NC1st ` ( S NCPair X ) )", "S")
    return thm("dcncon", "The conclusion of a derivation step is the code "
               "of the sequent it derives.",
               f"|- ( {c.s} -> ( DConcn ` {C} ) = S )", P.steps)


def dcnlt():
    P = Pf()
    c = dcnctx(P)
    Q = "( S NCPair X )"
    c.app("ncpairge2", ["S e. NN0", "X e. NN0"], f"X <_ {Q}")
    c.app("nn0re", [f"{Q} e. NN0"], f"{Q} e. RR")
    c.app("ltp1", [f"{Q} e. RR"], f"{Q} < {DCV}")
    c.app("nn0re", ["X e. NN0"], "X e. RR")
    c.app("peano2nn0", [f"{Q} e. NN0"], f"{DCV} e. NN0")
    c.app("nn0re", [f"{DCV} e. NN0"], f"{DCV} e. RR")
    c.add("lelttrd", ["X e. RR", f"{Q} e. RR", f"{DCV} e. RR", f"X <_ {Q}",
                      f"{Q} < {DCV}"], f"X < {DCV}")
    c.add("breqtrrd", [f"X < {DCV}", f"( S Dcn X ) = {DCV}"],
          "X < ( S Dcn X )")
    return thm("dcnlt", "A derivation step is larger than its data, in "
               "particular larger than the derivations of its premises.",
               f"|- ( {c.s} -> X < ( S Dcn X ) )", P.steps)


def dcn11():
    P = Pf()
    H = "( ( S e. NN0 /\\ X e. NN0 ) /\\ ( R e. NN0 /\\ Y e. NN0 ) )"
    c = Ctx(P, H, parts=[H])
    c.splitall(H)
    DCW = "( ( R NCPair Y ) + 1 )"
    c.app("dcnval", ["S e. NN0", "X e. NN0"], f"( S Dcn X ) = {DCV}")
    c.app("dcnval", ["R e. NN0", "Y e. NN0"], f"( R Dcn Y ) = {DCW}")
    a = c.add("eqeq12d", [f"( S Dcn X ) = {DCV}", f"( R Dcn Y ) = {DCW}"],
              f"( ( S Dcn X ) = ( R Dcn Y ) <-> {DCV} = {DCW} )")
    for A, B in (("S", "X"), ("R", "Y")):
        c.app("ncpaircl", [f"{A} e. NN0", f"{B} e. NN0"],
              f"( {A} NCPair {B} ) e. NN0")
        c.app("nn0cn", [f"( {A} NCPair {B} ) e. NN0"],
              f"( {A} NCPair {B} ) e. CC")
    c.cl("ax-1cn", "1 e. CC")
    eqp = "( S NCPair X ) = ( R NCPair Y )"
    b = c.add("addcan2d", ["( S NCPair X ) e. CC", "( R NCPair Y ) e. CC",
                           "1 e. CC"], f"( {DCV} = {DCW} <-> {eqp} )")
    d = P.s("ncpair11", [], f"|- ( {H} -> ( {eqp} <-> "
            "( S = R /\\ X = Y ) ) )")
    rhs = "( ( S Dcn X ) = ( R Dcn Y ) <-> ( S = R /\\ X = Y ) )"
    P.s("3bitrd", [a, b, d], f"|- ( {H} -> {rhs} )")
    return thm("dcn11", "Two derivation steps are equal exactly when "
               "their conclusions and their data are equal.",
               f"|- ( {H} -> {rhs} )", P.steps)


# Codes of derivations.

PHI = (
    '( ( A. s e. NN0 A. p e. ( SForm ` 0 ) ( ( LSetn ` s ) = { p , ( '
    'FNeg ` p ) } -> ( s Dcn ( 0 NCPair p ) ) e. v ) /\\ A. s e. NN0 ( '
    '( LSetn ` s ) = { T.n } -> ( s Dcn ( 1 NCPair 0 ) ) e. v ) /\\ A. '
    's e. NN0 A. d e. v ( ( ( LSetn ` ( DConcn ` d ) ) C_ ( LSetn ` s '
    ') /\\ ( LSetn ` s ) C_ ( SForm ` 0 ) ) -> ( s Dcn ( 2 NCPair d ) '
    ') e. v ) ) /\\ A. s e. NN0 A. g e. NN0 ( ( LSetn ` g ) C_ ( SForm '
    '` 0 ) -> ( A. p e. ( SForm ` 0 ) A. q e. ( SForm ` 0 ) ( A. d e. '
    'v ( ( ( LSetn ` ( DConcn ` d ) ) = ( ( LSetn ` g ) u. { p , q } '
    ') /\\ ( LSetn ` s ) = ( ( LSetn ` g ) u. { ( p \\/n q ) } ) ) -> ( '
    's Dcn ( 3 NCPair ( d NCPair ( g NCPair ( p NCPair q ) ) ) ) ) e. '
    'v ) /\\ A. d e. v A. e e. v ( ( ( LSetn ` ( DConcn ` d ) ) = ( ( '
    'LSetn ` g ) u. { p } ) /\\ ( LSetn ` ( DConcn ` e ) ) = ( ( LSetn '
    '` g ) u. { q } ) /\\ ( LSetn ` s ) = ( ( LSetn ` g ) u. { ( p /\\n '
    'q ) } ) ) -> ( s Dcn ( 4 NCPair ( d NCPair ( e NCPair ( g NCPair '
    '( p NCPair q ) ) ) ) ) ) e. v ) ) /\\ A. p e. ( SForm ` 1 ) ( A. '
    'd e. v ( ( ( LSetn ` ( DConcn ` d ) ) = ( ( FSh " ( LSetn ` g ) '
    ') u. { ( 0 ( FSubst ` ( FSh ` p ) ) ( FVar ` 0 ) ) } ) /\\ ( '
    'LSetn ` s ) = ( ( LSetn ` g ) u. { ( A.n ` p ) } ) ) -> ( s Dcn '
    '( 5 NCPair ( d NCPair ( g NCPair p ) ) ) ) e. v ) /\\ A. u e. ( '
    'STerm ` 0 ) A. d e. v ( ( ( LSetn ` ( DConcn ` d ) ) = ( ( LSetn '
    '` g ) u. { ( 0 ( FSubst ` p ) u ) } ) /\\ ( LSetn ` s ) = ( ( '
    'LSetn ` g ) u. { ( E.n ` p ) } ) ) -> ( s Dcn ( 6 NCPair ( d '
    'NCPair ( g NCPair ( p NCPair u ) ) ) ) ) e. v ) ) /\\ A. h e. NN0 '
    'A. p e. ( SForm ` 0 ) A. d e. v A. e e. v ( ( ( ( LSetn ` h ) C_ '
    '( SForm ` 0 ) /\\ ( LSetn ` ( DConcn ` d ) ) = ( ( LSetn ` g ) u. '
    '{ p } ) /\\ ( LSetn ` ( DConcn ` e ) ) = ( ( LSetn ` h ) u. { ( '
    'FNeg ` p ) } ) ) /\\ ( LSetn ` s ) = ( ( LSetn ` g ) u. ( LSetn ` '
    'h ) ) ) -> ( s Dcn ( 7 NCPair ( d NCPair ( e NCPair ( g NCPair ( '
    'h NCPair p ) ) ) ) ) ) e. v ) ) ) ) '
).strip()
K = "{ v | " + PHI + " }"
DFD = f"|- Drvn = |^| {K}"


def phi(x):
    """The closure condition of ~ df-drvn for the class ` x ` ."""
    return sub(PHI, "v", x)


def drvnind():
    P = Pf()
    H = f"( D e. V /\\ {phi('D')} )"
    _, e = eqhyp(P, PHI, "v", "D")
    a = P.s("elabg", [e], f"|- ( D e. V -> ( D e. {K} <-> {phi('D')} ) )")
    b = P.s("biimpar", [a], f"|- ( {H} -> D e. {K} )")
    c = P.s("intss1", [], f"|- ( D e. {K} -> |^| {K} C_ D )")
    d = P.s("syl", [b, c], f"|- ( {H} -> |^| {K} C_ D )")
    e = P.s("df-drvn", [], DFD)
    P.s("eqsstrid", [e, d], f"|- ( {H} -> Drvn C_ D )")
    return thm(
        "drvnind",
        "Rule induction for coded derivations:  every set that is closed "
        "under the eight clauses of ~ df-drvn contains every code of a "
        "derivation.  See ~ drvnind2 for the form used in practice.",
        f"|- ( {H} -> Drvn C_ D )", P.steps)


def drvnelg():
    P = Pf()
    e = P.s("df-drvn", [], DFD)
    a = P.s("eleq2i", [e], f"|- ( A e. Drvn <-> A e. |^| {K} )")
    rhs = f"A. v ( {PHI} -> A e. v )"
    b = P.s("elintabg", [], f"|- ( A e. V -> ( A e. |^| {K} <-> {rhs} ) )")
    P.s("bitrid", [a, b], f"|- ( A e. V -> ( A e. Drvn <-> {rhs} ) )")
    return thm(
        "drvnelg",
        "A set is a code of a derivation exactly when it is in every class "
        "closed under the clauses of ~ df-drvn .",
        f"|- ( A e. V -> ( A e. Drvn <-> {rhs} ) )", P.steps)


def drvnclnn():
    P = Pf()
    c = Ctx(P, "T.", parts=["T."])

    def leaf(cc, text):
        n = parse(text)
        assert n[0] == "rel" and n[2] == "e." and txt(n[4]) == "NN", text
        cd = n[3]
        S, X = txt(cd[2]), txt(cd[4])
        nn0fact(cc, S)
        nn0fact(cc, X)
        cc.app("dcnnn", [f"{S} e. NN0", f"{X} e. NN0"], text)
    intro(c, phi("NN"), leaf)
    P.s("mptru", [c.get(phi("NN"))], f"|- {phi('NN')}")
    return thm(
        "drvnclnn",
        "The positive integers satisfy the closure condition of ~ df-drvn :  "
        "every derivation step has a positive code, by ~ dcnnn .",
        f"|- {phi('NN')}", P.steps)


def drvnss():
    P = Pf()
    a = P.s("nnex", [], "|- NN e. _V")
    b = P.s("drvnclnn", [], f"|- {phi('NN')}")
    c = P.s("drvnind", [], f"|- ( ( NN e. _V /\\ {phi('NN')} ) -> "
            "Drvn C_ NN )")
    P.s("mp2an", [a, b, c], "|- Drvn C_ NN")
    return thm("drvnss", "Codes of derivations are positive integers.",
               "|- Drvn C_ NN", P.steps)


def drvnnn():
    P = Pf()
    a = P.s("drvnss", [], "|- Drvn C_ NN")
    P.s("sseli", [a], "|- ( D e. Drvn -> D e. NN )")
    return thm("drvnnn", "A code of a derivation is a positive integer.",
               "|- ( D e. Drvn -> D e. NN )", P.steps)


def drvnex():
    P = Pf()
    a = P.s("nnex", [], "|- NN e. _V")
    b = P.s("drvnss", [], "|- Drvn C_ NN")
    P.s("ssexi", [a, b], "|- Drvn e. _V")
    return thm("drvnex", "The class of codes of derivations is a set.",
               "|- Drvn e. _V", P.steps)


def drvnind2():
    P = Pf()
    RD = "( R i^i Drvn )"
    a = P.s("drvnex", [], "|- Drvn e. _V")
    b = P.s("inex2", [a], f"|- {RD} e. _V")
    c = P.s("drvnind", [], f"|- ( ( {RD} e. _V /\\ {phi(RD)} ) -> "
            f"Drvn C_ {RD} )")
    d = P.s("mpan", [b, c], f"|- ( {phi(RD)} -> Drvn C_ {RD} )")
    e = P.s("inss1", [], f"|- {RD} C_ R")
    P.s("sstrdi", [d, e], f"|- ( {phi(RD)} -> Drvn C_ R )")
    return thm(
        "drvnind2",
        "Rule induction for coded derivations, in the form used in "
        "practice:  if the codes of derivations with property ` R ` are "
        "closed under the clauses of ~ df-drvn , then every code of a "
        "derivation has property ` R ` .",
        f"|- ( {phi(RD)} -> Drvn C_ R )", P.steps)


# The clauses.  Each path step is ("part", i), ("inst", vals) or "mp".
GUARD = f"( LSetn ` G ) C_ {S0}"
RULES = {
    "id": ([("part", 0), ("part", 0), ("inst", ["S", "A"])],
           [["S e. NN0", f"A e. {S0}"]]),
    "top": ([("part", 0), ("part", 1), ("inst", ["S"])], [["S e. NN0"]]),
    "wk": ([("part", 0), ("part", 2), ("inst", ["S", "D"])],
           [["S e. NN0", "D e. Drvn"]]),
    "or": ([("part", 1), ("inst", ["S", "G"]), "mp", ("part", 0),
            ("inst", ["A", "B"]), ("part", 0), ("inst", ["D"])],
           [["S e. NN0", "G e. NN0", GUARD], [f"A e. {S0}", f"B e. {S0}"],
            ["D e. Drvn"]]),
    "an": ([("part", 1), ("inst", ["S", "G"]), "mp", ("part", 0),
            ("inst", ["A", "B"]), ("part", 1), ("inst", ["D", "E"])],
           [["S e. NN0", "G e. NN0", GUARD], [f"A e. {S0}", f"B e. {S0}"],
            ["D e. Drvn", "E e. Drvn"]]),
    "al": ([("part", 1), ("inst", ["S", "G"]), "mp", ("part", 1),
            ("inst", ["A"]), ("part", 0), ("inst", ["D"])],
           [["S e. NN0", "G e. NN0", GUARD], [f"A e. {S1}"], ["D e. Drvn"]]),
    "exn": ([("part", 1), ("inst", ["S", "G"]), "mp", ("part", 1),
             ("inst", ["A"]), ("part", 1), ("inst", ["U", "D"])],
            [["S e. NN0", "G e. NN0", GUARD], [f"A e. {S1}",
                                               f"U e. {ST0}"],
             ["D e. Drvn"]]),
    "cut": ([("part", 1), ("inst", ["S", "G"]), "mp", ("part", 2),
             ("inst", ["H", "A", "D", "E"])],
            [["S e. NN0", "G e. NN0", GUARD], ["H e. NN0", f"A e. {S0}"],
             ["D e. Drvn", "E e. Drvn"]]),
}


def ruletext(rule, x="v"):
    """The instantiated clause ` ( HYP -> code e. x ) ` as text."""
    path = RULES[rule][0]
    t = phi(x)
    for op in path:
        if op == "mp":
            t = cons(t)
        elif op[0] == "part":
            t = part(t, op[1])
        else:
            t = instt(t, op[1])
    return t


def rulestmt(rule):
    """The hypothesis, members, code and statement of the clause theorem."""
    imp = ruletext(rule)
    hyp, concl = ant(imp), cons(imp)
    code = concl[:-len(" e. v")]
    groups = RULES[rule][1]
    mem = conjt([conjt(g) for g in groups])
    H = f"( {mem} /\\ {hyp} )"
    return H, hyp, code, f"|- ( {H} -> {code} e. Drvn )"


RTEXT = {
    "id": ("A formula together with its negation", "identity"),
    "top": ("The true formula", "verum"),
    "wk": ("Weakening", "weakening"),
    "or": ("Disjunction", "or"),
    "an": ("Conjunction", "and"),
    "al": ("The universal quantifier", "all"),
    "exn": ("The existential quantifier", "exs"),
    "cut": ("Cut", "cut"),
}


def drvnrule(rule):
    P = Pf()
    H, hyp, code, stmt = rulestmt(rule)
    c = Ctx(P, H, parts=[H])
    c.splitall(H)
    c.cl("ovex", f"{code} e. _V")
    rhs = f"A. v ( {PHI} -> {code} e. v )"
    bi = f"( {code} e. Drvn <-> {rhs} )"
    e = P.s("drvnelg", [], f"|- ( {code} e. _V -> {bi} )")
    c.add("syl", [f"{code} e. _V", e], bi)
    c2 = c.sub(PHI)
    ab = P.s("abid", [], f"|- ( v e. {K} <-> {PHI} )")
    c2.add("sylibr", [PHI, ab], f"v e. {K}")
    c2.app("intss1", [f"v e. {K}"], f"|^| {K} C_ v")
    dl = P.s("df-drvn", [], DFD)
    c2.add("eqsstrid", [dl, f"|^| {K} C_ v"], "Drvn C_ v")
    for D in ("D", "E"):
        if c.has(f"{D} e. Drvn"):
            c2.add("sseldd", ["Drvn C_ v", f"{D} e. Drvn"], f"{D} e. v")
    t = PHI
    for op in RULES[rule][0]:
        if op == "mp":
            t = c2.mp(t)
        elif op[0] == "part":
            t = c2.part(t, op[1])
        else:
            t = c2.inst(t, op[1])
    c2.mp(t)
    x = P.s("ex", [c2.get(f"{code} e. v")],
            f"|- ( {H} -> ( {PHI} -> {code} e. v ) )")
    y = P.s("alrimiv", [x], f"|- ( {H} -> {rhs} )")
    c.add("mpbird", [y, bi], f"{code} e. Drvn")
    what, lean = RTEXT[rule]
    return thm(
        "drvn" + rule,
        f"{what}:  the clause of ~ df-drvn with tag "
        f"{list(RULES).index(rule)} holds for the class of codes of "
        f"derivations.  It codes the rule {lean} of LK.Derivation in the "
        "Foundation library for Lean.",
        stmt, P.steps)


# Soundness and completeness of coded derivations.

from agent_glk import PHI as LKPHI


def exd(Y, d="d"):
    """The statement that some coded derivation concludes ` Y ` ."""
    return f"E. {d} e. Drvn ( LSetn ` ( DConcn ` {d} ) ) = {Y}"


# The rules of ~ df-lkn :  side conditions, premises, conclusion, form.
LKR = {
    "id": ([f"A e. {S0}"], [], "{ A , ( FNeg ` A ) }", "closed"),
    "top": ([], [], "{ T.n }", "closed"),
    "wk": ([f"U e. {F}", "S C_ U"], ["S"], "U", "flat"),
    "or": ([f"S e. {F}", f"A e. {S0}", f"B e. {S0}"], ["( S u. { A , B } )"],
           "( S u. { ( A \\/n B ) } )", "imp"),
    "an": ([f"S e. {F}", f"A e. {S0}", f"B e. {S0}"],
           ["( S u. { A } )", "( S u. { B } )"],
           "( S u. { ( A /\\n B ) } )", "imp"),
    "al": ([f"S e. {F}", f"A e. {S1}"],
           ['( ( FSh " S ) u. { ( 0 ( FSubst ` ( FSh ` A ) ) '
            '( FVar ` 0 ) ) } )'], "( S u. { ( A.n ` A ) } )", "imp"),
    "exn": ([f"S e. {F}", f"A e. {S1}", f"U e. {ST0}"],
            ["( S u. { ( 0 ( FSubst ` A ) U ) } )"],
            "( S u. { ( E.n ` A ) } )", "imp"),
    "cut": ([f"S e. {F}", f"T e. {F}", f"A e. {S0}"],
            ["( S u. { A } )", "( T u. { ( FNeg ` A ) } )"], "( S u. T )",
            "imp"),
}


def lkstmt(rule, mem):
    """The statement of the rule, with ` mem(Y) ` for derivability."""
    parts, prems, concl, form = LKR[rule]
    goal = mem(concl)
    pr = conjt([mem(x) for x in prems]) if prems else None
    if form == "closed":
        return (f"|- ( {conjt(parts)} -> {goal} )" if parts
                else f"|- {goal}")
    if form == "flat":
        return f"|- ( {conjt(pr and [pr] + parts)} -> {goal} )"
    return f"|- ( {conjt(parts)} -> ( {pr} -> {goal} ) )"


def lknlab(rule):
    return {"exn": "lknexn"}.get(rule, "lkn" + rule)


def unfpw(c, a):
    """From ` a e. F ` , ` a C_ S0 ` and ` a e. Fin ` ."""
    conj = f"( {a} C_ {S0} /\\ {a} e. Fin )"
    if c.has(f"{a} C_ {S0}"):
        return
    e = c.P.s("elfpw", [], f"|- ( {a} e. {F} <-> {conj} )")
    c.add("sylib", [f"{a} e. {F}", e], conj)
    c.split(conj)


def fpw(c, a, b=S0):
    """From ` a C_ b ` and ` a e. Fin ` , ` a e. ( ~P b i^i Fin ) ` ."""
    conj = f"( {a} C_ {b} /\\ {a} e. Fin )"
    c.add("jca", [f"{a} C_ {b}", f"{a} e. Fin"], conj)
    e = c.P.s("elfpw", [], f"|- ( {a} e. ( ~P {b} i^i Fin ) <-> {conj} )")
    return c.add("sylibr", [conj, e], f"{a} e. ( ~P {b} i^i Fin )")


def s1fact(c, a):
    """From ` a e. S1 ` , ` a e. ( SForm ` ( 0 + 1 ) ) ` ."""
    s01 = "( SForm ` ( 0 + 1 ) )"
    if c.has(f"{a} e. {s01}"):
        return
    e1 = c.P.s("0p1e1", [], "|- ( 0 + 1 ) = 1")
    e2 = c.P.s("fveq2i", [e1], f"|- {s01} = {S1}")
    c.add("a1i", [e2], f"{s01} = {S1}")
    c.add("eleqtrrd", [f"{a} e. {S1}", f"{s01} = {S1}"], f"{a} e. {s01}")


def formfact(c, x):
    """Proves ` x e. S0 ` for a formula built from known formulas."""
    goal = f"{x} e. {S0}"
    if c.has(goal):
        return goal
    t = x.split()
    c.cl("0nn0", "0 e. NN0")
    if x == "T.n":
        c.app("sformtop", ["0 e. NN0"], goal)
    elif t[1] == "FNeg":
        c.app("sfnegcl", [f"{t[3]} e. {S0}"], goal)
    elif t[1] in ("A.n", "E.n"):
        a = t[3]
        nn0fact(c, a)
        s1fact(c, a)
        bi = f"( {goal} <-> {a} e. ( SForm ` ( 0 + 1 ) ) )"
        c.app("sformaln" if t[1] == "A.n" else "sformexn",
              ["0 e. NN0", f"{a} e. NN0"], bi)
        c.add("mpbird", [f"{a} e. ( SForm ` ( 0 + 1 ) )", bi], goal)
    else:
        a, op, b = t[1], t[2], t[3]
        nn0fact(c, a)
        nn0fact(c, b)
        both = f"( {a} e. {S0} /\\ {b} e. {S0} )"
        bi = f"( {goal} <-> {both} )"
        c.app("sformor" if op == "\\/n" else "sforman",
              ["0 e. NN0", f"{a} e. NN0", f"{b} e. NN0"], bi)
        c.conj(both)
        c.add("mpbird", [both, bi], goal)
    return goal


def finset(c, C):
    """Proves ` C e. F ` for the conclusion of a rule."""
    goal = f"{C} e. {F}"
    if c.has(goal):
        return goal
    t = C.split()
    if t[0] == "{":
        n = pclass(t, 0)[1]
        xs = [txt(k) for k in n[2:]]
        for x in xs:
            formfact(c, x)
        if len(xs) == 2:
            c.add("prssd", [f"{x} e. {S0}" for x in xs], f"{C} C_ {S0}")
            c.cl("prfi", f"{C} e. Fin")
        else:
            c.add("snssd", [f"{xs[0]} e. {S0}"], f"{C} C_ {S0}")
            c.cl("snfi", f"{C} e. Fin")
        return fpw(c, C)
    n = pclass(t, 0)[1]
    a, b = txt(n[3]), txt(n[4])
    unfpw(c, a)
    if b.startswith("{"):
        x = txt(n[4][2])
        formfact(c, x)
        c.add("snssd", [f"{x} e. {S0}"], f"{b} C_ {S0}")
        c.cl("snfi", f"{b} e. Fin")
    else:
        unfpw(c, b)
    c.add("unssd", [f"{a} C_ {S0}", f"{b} C_ {S0}"], f"{C} C_ {S0}")
    c.app("unfi", [f"{a} e. Fin", f"{b} e. Fin"], f"{C} e. Fin")
    return fpw(c, C)


DEQ = {"u.": "uneq12d", '"': "imaeq12d", "`": "fveq12d", "i^i": "ineq12d"}


def ceqc(c, n, repl):
    """Proves ` X = X' ` in ` c ` , replacing the subclasses given in
    ` repl ` by known equal classes."""
    old = txt(n)
    if old in repl:
        c.eq(old, repl[old])
        return repl[old]
    if not any(k in old for k in repl):
        c.add("eqidd", [], f"{old} = {old}")
        return old
    k = n[0]
    if k == "sn":
        new = "{ " + ceqc(c, n[2], repl) + " }"
        c.add("sneqd", [f"{txt(n[2])} = {new[2:-2]}"], f"{old} = {new}")
        return new
    if k == "pr":
        a = ceqc(c, n[2], repl)
        b = ceqc(c, n[3], repl)
        new = f"{{ {a} , {b} }}"
        c.add("preq12d", [f"{txt(n[2])} = {a}", f"{txt(n[3])} = {b}"],
              f"{old} = {new}")
        return new
    if k == "bin":
        a = ceqc(c, n[3], repl)
        b = ceqc(c, n[4], repl)
        new = f"( {a} {n[2]} {b} )"
        c.add(DEQ[n[2]], [f"{txt(n[3])} = {a}", f"{txt(n[4])} = {b}"],
              f"{old} = {new}")
        return new
    assert k == "ov", old
    a = ceqc(c, n[2], repl)
    o = ceqc(c, n[3], repl)
    b = ceqc(c, n[4], repl)
    new = f"( {a} {o} {b} )"
    c.add("oveq123d", [f"{txt(n[3])} = {o}", f"{txt(n[2])} = {a}",
                       f"{txt(n[4])} = {b}"], f"{old} = {new}")
    return new


def rw(c, X, repl):
    """Proves ` X = X' ` ; returns ` X' ` ."""
    return ceqc(c, pclass(X.split(), 0)[1], repl)


def drvnlk(rule):
    """Codes of derivations are closed under the rule:  if the premises
    have coded derivations, so does the conclusion."""
    P = Pf()
    parts, prems, concl, form = LKR[rule]
    stmt = lkstmt(rule, exd)
    if form == "flat":
        hs = [exd(prems[0])] + parts
    else:
        hs = parts
    if hs:
        root = Ctx(P, conjt(hs), parts=hs)
    else:
        root = Ctx(P, "T.", parts=["T."])
    c = root
    if form == "imp":
        c = root.sub(conjt([exd(x) for x in prems]), split=True)
    goal = exd(concl)
    finset(c, concl)
    dnames = ["x", "y"]
    H, hyp, code, _ = rulestmt(rule)
    sigma = {"S": "w", "G": "g", "H": "h", "D": "x", "E": "y"}
    hi = subs(H, sigma.items())
    codei = subs(code, sigma.items())
    repl = {}

    def inner(cc):
        for atom in flat(hi):
            prove_atom(cc, atom, repl)
        cc.appc("drvn" + rule, hi, f"{codei} e. Drvn")
        data = txt(pclass(codei.split(), 0)[1][4])
        nn0fact(cc, "w")
        nn0fact(cc, data)
        cc.app("dcncon", ["w e. NN0", f"{data} e. NN0"],
               f"( DConcn ` {codei} ) = w")
        cc.add("fveq2d", [f"( DConcn ` {codei} ) = w"],
               f"( LSetn ` ( DConcn ` {codei} ) ) = ( LSetn ` w )")
        cc.trans(f"( LSetn ` ( DConcn ` {codei} ) )", "( LSetn ` w )", concl)
        cc.rexi(goal, codei)
        return goal
    # Open the premises, the side sets and the conclusion.
    steps = []
    for i, x in enumerate(prems):
        steps.append((exd(x), dnames[i]))
    if "S" in " ".join(parts).split() and rule != "wk":
        steps.append((f"E. l e. NN0 ( LSetn ` l ) = S", "g"))
        repl["( LSetn ` g )"] = "S"
    if rule == "cut":
        steps.append((f"E. l e. NN0 ( LSetn ` l ) = T", "h"))
        repl["( LSetn ` h )"] = "T"
    steps.append((f"E. l e. NN0 ( LSetn ` l ) = {concl}", "w"))

    def opener(k):
        def fn(cc):
            if k == len(steps):
                return inner(cc)
            ex, w = steps[k]
            if ex.startswith("E. l"):
                Y = ex.split(" = ", 1)[1]
                finset(cc, Y)
                cc.app("lsetnfpw", [f"{Y} e. {F}"], ex)
            return cc.rexe(ex, opener(k + 1), w=w)
        return fn
    opener(0)(c)
    if form == "imp":
        root.ded(c, goal)
        last = root.get(f"( {c.s[len(root.s) + 6:-2]} -> {goal} )")
    else:
        last = root.get(goal)
    if not hs:
        P.s("mptru", [last], f"|- {goal}")
    what, lean = RTEXT[rule]
    if prems:
        text = (f"{what}:  if the premises of the rule ~ {lknlab(rule)} "
                "are conclusions of coded derivations, then so is its "
                f"conclusion, using the clause ~ drvn{rule} .")
    else:
        text = (f"{what}:  the conclusion of the rule ~ {lknlab(rule)} is "
                "the conclusion of a coded derivation, using the clause "
                f"~ drvn{rule} .")
    return thm("drvnlk" + rule, text, stmt, P.steps)


def flat(text):
    """The atomic conjuncts of a nested conjunction."""
    n = parse(text)
    if n[0] in ("/\\", "an3"):
        out = []
        for k in n[2:]:
            out += flat(txt(k))
        return out
    return [text]


def prove_atom(c, atom, repl):
    """Proves a member or equation of a clause hypothesis in ` drvnlk ` ."""
    if c.has(atom):
        return
    n = parse(atom)
    rel, L, R = n[2], txt(n[3]), txt(n[4])
    if rel == "=":
        # ` L = R ` from a known ` L = Y ` and ` R = Y ` by rewriting.
        y = c_lookup_eq(c, L)
        r2 = rw(c, R, repl)
        assert r2 == y, (r2, y)
        c.trans(L, y, R)
        return
    if rel == "C_" and R == S0:
        y = c_lookup_eq(c, L)
        unfpw(c, y)
        c.add("eqsstrd", [f"{L} = {y}", f"{y} C_ {S0}"], atom)
        return
    if rel == "C_":
        # Weakening:  ` ( LSetn ` ( DConcn ` x ) ) C_ ( LSetn ` w ) ` .
        y1 = c_lookup_eq(c, L)
        y2 = c_lookup_eq(c, R)
        c.add("eqsstrd", [f"{L} = {y1}", f"{y1} C_ {y2}"], f"{L} C_ {y2}")
        c.add("sseqtrrd", [f"{L} C_ {y2}", f"{R} = {y2}"], atom)
        return
    raise KeyError(atom)


def c_lookup_eq(c, L):
    """The ` Y ` of a known fact ` L = Y ` ."""
    cc = c
    while cc is not None:
        for f in cc.facts:
            if f.startswith(L + " = "):
                return f[len(L) + 3:]
        cc = cc.parent
    raise KeyError(L)




RS = "{ a | ( LSetn ` ( DConcn ` a ) ) e. LKn }"
XS = f"( {RS} i^i Drvn )"


def elabstep(P, R, var, body, val, sethyp):
    """The closed step ` ( val e. R <-> body(val) ) ` for ` R = { var | body } ` ."""
    new, e = eqhyp(P, body, var, val)
    return new, P.s("elab", [sethyp, e], f"|- ( {val} e. {R} <-> {new} )")


def sndleaf(cc, text):
    """A clause of ~ df-drvn for the codes of derivations whose conclusion
    is a derivable sequent."""
    P = cc.P
    code = text[:-len(f" e. {XS}")]
    data = pclass(code.split(), 0)[1][4]
    rule = list(RULES)[int(txt(data).split()[1])]
    lk = "( LSetn ` ( DConcn ` a ) ) e. LKn"
    for z in ("d", "e"):
        if cc.has(f"{z} e. {XS}"):
            cc.app("elinel1", [f"{z} e. {XS}"], f"{z} e. {RS}")
            cc.app("elinel2", [f"{z} e. {XS}"], f"{z} e. Drvn")
            vx = P.s("vex", [], f"|- {z} e. _V")
            new, e = elabstep(P, RS, "a", lk, z, vx)
            cc.add("sylib", [f"{z} e. {RS}", e], new)
    sig = {"S": "s", "G": "g", "H": "h", "A": "p", "B": "q", "U": "u",
           "D": "d", "E": "e"}
    H = rulestmt(rule)[0]
    cc.appc("drvn" + rule, subs(H, sig.items()), f"{code} e. Drvn")
    # The conclusion is derivable.
    if rule == "wk":
        sig2 = {"S": "( LSetn ` ( DConcn ` d ) )", "U": "( LSetn ` s )"}
    else:
        sig2 = {"S": "( LSetn ` g )", "T": "( LSetn ` h )", "A": "p",
                "B": "q", "U": "u"}
    parts, prems, concl, form = LKR[rule]
    for k in ("g", "h", "s"):
        y = f"( LSetn ` {k} )"
        if cc.has(f"{y} C_ {S0}") and not cc.has(f"{y} e. {F}"):
            cc.cl("lsetnfi", f"{y} e. Fin")
            fpw(cc, y)
    for i, x in enumerate(prems):
        y = subs(x, sig2.items())
        z = "de"[i]
        L = f"( LSetn ` ( DConcn ` {z} ) )"
        if y != L:
            cc.add("eqeltrrd", [f"{L} = {y}", f"{L} e. LKn"], f"{y} e. LKn")
    stmt = subs(lkstmt(rule, lambda Y: f"{Y} e. LKn"), sig2.items())
    ci = subs(concl, sig2.items())
    if form == "closed" and not parts:
        cc.cl(lknlab(rule), f"{ci} e. LKn")
    else:
        n = parse(stmt[3:])
        h, g = txt(n[2]), txt(n[3])
        cc.appc(lknlab(rule), h, g)
        if form == "imp":
            cc.mp(g)
    ls = "( LSetn ` s )"
    if ci != ls:
        cc.add("eqeltrd", [f"{ls} = {ci}", f"{ci} e. LKn"], f"{ls} e. LKn")
    d = txt(data)
    nn0fact(cc, d)
    cc.app("dcncon", ["s e. NN0", f"{d} e. NN0"], f"( DConcn ` {code} ) = s")
    cc.add("fveq2d", [f"( DConcn ` {code} ) = s"],
           f"( LSetn ` ( DConcn ` {code} ) ) = {ls}")
    cc.add("eqeltrd", [f"( LSetn ` ( DConcn ` {code} ) ) = {ls}",
                       f"{ls} e. LKn"],
           f"( LSetn ` ( DConcn ` {code} ) ) e. LKn")
    ov = P.s("ovex", [], f"|- {code} e. _V")
    new, e = elabstep(P, RS, "a", lk, code, ov)
    cc.add("sylibr", [new, e], f"{code} e. {RS}")
    cc.add("elind", [f"{code} e. {RS}", f"{code} e. Drvn"], text)


def drvnlkn():
    P = Pf()
    c0 = Ctx(P, "T.", parts=["T."])
    intro(c0, phi(XS), sndleaf)
    a = P.s("mptru", [c0.get(phi(XS))], f"|- {phi(XS)}")
    b = P.s("drvnind2", [], f"|- ( {phi(XS)} -> Drvn C_ {RS} )")
    d = P.s("ax-mp", [a, b], f"|- Drvn C_ {RS}")
    H = "D e. Drvn"
    c = Ctx(P, H, parts=[H])
    c.add("a1i", [d], f"Drvn C_ {RS}")
    c.add("sseldd", [f"Drvn C_ {RS}", H], f"D e. {RS}")
    lk = "( LSetn ` ( DConcn ` a ) ) e. LKn"
    new, e = eqhyp(P, lk, "a", "D")
    f = P.s("elabg", [e], f"|- ( D e. Drvn -> ( D e. {RS} <-> {new} ) )")
    c.add("syl", [H, f], f"( D e. {RS} <-> {new} )")
    c.add("mpbid", [f"D e. {RS}", f"( D e. {RS} <-> {new} )"], new)
    return thm(
        "drvnlkn",
        "Soundness of coded derivations:  the conclusion of a coded "
        "derivation is a derivable sequent.  The proof is by rule induction "
        "with ~ drvnind2 ; each clause of ~ df-drvn is the corresponding "
        "rule of ~ df-lkn .",
        f"|- ( {H} -> {new} )", P.steps)


DP = "{ a | E. b e. Drvn ( LSetn ` ( DConcn ` b ) ) = a }"
CELS = f"|- ( A e. {DP} <-> {exd('A')} )"


def drvncel():
    P = Pf()
    ps = exd("A", "b")
    c = Ctx(P, ps, parts=[ps])

    def body(c2):
        c2.cl("fvex", "( LSetn ` ( DConcn ` c ) ) e. _V")
        c2.add("eqeltrrd", ["( LSetn ` ( DConcn ` c ) ) = A",
                            "( LSetn ` ( DConcn ` c ) ) e. _V"], "A e. _V")
        return "A e. _V"
    c.rexe(ps, body, w="c")
    _, e = eqhyp(P, exd("a", "b"), "a", "A")
    a = P.s("elab3", [c.get("A e. _V"), e], f"|- ( A e. {DP} <-> {ps} )")
    _, e2 = eqhyp(P, "( LSetn ` ( DConcn ` b ) ) = A", "b", "d")
    b = P.s("cbvrexvw", [e2], f"|- ( {ps} <-> {exd('A')} )")
    P.s("bitri", [a, b], CELS)
    return thm(
        "drvncel",
        "Membership in the class of sequents that are conclusions of coded "
        "derivations.  Lemma for ~ drvncomp .",
        CELS, P.steps)


def toexd(c, Y):
    """From ` Y e. DP ` , the fact ` exd(Y) ` ."""
    if c.has(exd(Y)):
        return
    e = c.P.s("drvncel", [], sub(CELS, "A", Y))
    c.add("sylib", [f"{Y} e. {DP}", e], exd(Y))


def compleaf(cc, text):
    """A rule of ~ df-lkn for the sequents with coded derivations."""
    Y = text[:-len(f" e. {DP}")]
    for rule in LKR:
        if rule == "wk":
            sig = {"S": "s", "U": "t"}
        else:
            sig = {"S": "s", "T": "t", "A": "p", "B": "q", "U": "u"}
        if subs(LKR[rule][2], sig.items()) == Y:
            break
    else:
        raise KeyError(Y)
    parts, prems, concl, form = LKR[rule]
    for x in prems:
        toexd(cc, subs(x, sig.items()))
    stmt = subs(lkstmt(rule, exd), sig.items())
    if form == "closed" and not parts:
        cc.cl("drvnlk" + rule, exd(Y))
    else:
        n = parse(stmt[3:])
        h, g = txt(n[2]), txt(n[3])
        cc.appc("drvnlk" + rule, h, g)
        if form == "imp":
            cc.mp(g)
    e = cc.P.s("drvncel", [], sub(CELS, "A", Y))
    cc.add("sylibr", [exd(Y), e], text)


def drvncomp():
    P = Pf()
    # The sequents with coded derivations form a set.
    c1 = Ctx(P, f"x e. {DP}", parts=[f"x e. {DP}"])
    toexd(c1, "x")

    def body(c2):
        c2.app("drvnlkn", ["d e. Drvn"],
               "( LSetn ` ( DConcn ` d ) ) e. LKn")
        c2.add("eqeltrrd", ["( LSetn ` ( DConcn ` d ) ) = x",
                            "( LSetn ` ( DConcn ` d ) ) e. LKn"], "x e. LKn")
        return "x e. LKn"
    c1.rexe(exd("x"), body)
    a = P.s("ssriv", [c1.get("x e. LKn")], f"|- {DP} C_ LKn")
    b = P.s("lknex", [], "|- LKn e. _V")
    st = P.s("ssexi", [b, a], f"|- {DP} e. _V")
    # The closure condition.
    ph = sub(LKPHI, "d", DP)
    c0 = Ctx(P, "T.", parts=["T."])
    intro(c0, ph, compleaf)
    cl = P.s("mptru", [c0.get(ph)], f"|- {ph}")
    ind = P.s("lknind", [], f"|- ( ( {DP} e. _V /\\ {ph} ) -> LKn C_ {DP} )")
    inc = P.s("mp2an", [st, cl, ind], f"|- LKn C_ {DP}")
    H = "S e. LKn"
    c = Ctx(P, H, parts=[H])
    c.add("a1i", [inc], f"LKn C_ {DP}")
    c.add("sseldd", [f"LKn C_ {DP}", H], f"S e. {DP}")
    toexd(c, "S")
    return thm(
        "drvncomp",
        "Completeness of coded derivations:  every derivable sequent is "
        "the conclusion of a coded derivation.  The proof is by rule "
        "induction with ~ lknind ; the rules are ~ drvnlkid to "
        "~ drvnlkcut .",
        f"|- ( {H} -> {exd('S')} )", P.steps)


def drvnlknb():
    P = Pf()
    a = P.s("drvncomp", [], f"|- ( S e. LKn -> {exd('S')} )")
    c = Ctx(P, "d e. Drvn", parts=["d e. Drvn"])
    c.app("drvnlkn", ["d e. Drvn"], "( LSetn ` ( DConcn ` d ) ) e. LKn")
    eq = "( LSetn ` ( DConcn ` d ) ) = S"
    c2 = c.sub(eq)
    c2.add("eqeltrrd", [eq, "( LSetn ` ( DConcn ` d ) ) e. LKn"], "S e. LKn")
    c.ded(c2, "S e. LKn")
    b = P.s("rexlimiv", [c.get(f"( {eq} -> S e. LKn )")],
            f"|- ( {exd('S')} -> S e. LKn )")
    P.s("impbii", [a, b], f"|- ( S e. LKn <-> {exd('S')} )")
    return thm(
        "drvnlknb",
        "A sequent is derivable exactly when it is the conclusion of a "
        "coded derivation:  ~ drvnlkn and ~ drvncomp .  The coded "
        "derivations follow those of the Foundation library for Lean.",
        f"|- ( S e. LKn <-> {exd('S')} )", P.steps)


def drvnprvn():
    P = Pf()
    parts = [f"T C_ {S0}", "T e. V", "A e. W"]
    H = conjt(parts)
    c = Ctx(P, H, parts=parts)
    G = "( ~P T i^i Fin )"
    Ys = '( ( FNeg " s ) u. { A } )'
    Q = f"{Ys} e. LKn"
    prv = f"E. s e. {G} {Q}"
    Yl = '( ( FNeg " ( LSetn ` l ) ) u. { A } )'
    body = (f"( ( LSetn ` l ) C_ T /\\ ( LSetn ` ( DConcn ` d ) ) = "
            f"{Yl} )")
    rhs = f"E. l e. NN0 E. d e. Drvn {body}"
    bi = f"( T |-n A <-> {prv} )"
    c.app("prvnbr", ["T e. V", "A e. W"], bi)
    # From a finite subset to a code.
    cf = c.sub(prv)
    Yx = '( ( FNeg " x ) u. { A } )'
    Qx = f"{Yx} e. LKn"

    def fs(c2):
        e = P.s("elfpw", [], f"|- ( x e. {G} <-> ( x C_ T /\\ x e. Fin ) )")
        c2.add("sylib", [f"x e. {G}", e], "( x C_ T /\\ x e. Fin )")
        c2.split("( x C_ T /\\ x e. Fin )")
        c2.add("sstrd", ["x C_ T", f"T C_ {S0}"], f"x C_ {S0}")
        fpw(c2, "x")
        c2.app("lsetnfpw", [f"x e. {F}"], "E. l e. NN0 ( LSetn ` l ) = x")
        c2.app("drvncomp", [Qx], exd(Yx))

        def fk(c3):
            c3.add("eqsstrd", ["( LSetn ` k ) = x", "x C_ T"],
                   "( LSetn ` k ) C_ T")
            Yk = '( ( FNeg " ( LSetn ` k ) ) u. { A } )'
            inner = sub(sub(body, "l", "k"), "d", "c")

            def fc(c4):
                rw(c4, Yk, {"( LSetn ` k )": "x"})
                c4.trans("( LSetn ` ( DConcn ` c ) )", Yx, Yk)
                c4.conj(inner)
                ex = f"E. d e. Drvn {sub(body, 'l', 'k')}"
                c4.rexi(ex, "c")
                return ex
            c3.rexe(exd(Yx), fc, w="c")
            c3.rexi(rhs, "k")
            return rhs
        return c2.rexe("E. l e. NN0 ( LSetn ` l ) = x", fk, w="k")
    cf.rexe(prv, fs, w="x")
    fwd = c.ded(cf, rhs)
    # From a code to a finite subset.
    cb = c.sub(rhs)

    def fk2(c2):
        def fc2(c3):
            inner = sub(sub(body, "l", "k"), "d", "c")
            c3.splitall(inner)
            lk = "( LSetn ` k )"
            c3.cl("lsetnfi", f"{lk} e. Fin")
            fpw(c3, lk, "T")
            Yk = '( ( FNeg " ( LSetn ` k ) ) u. { A } )'
            c3.rexi(exd(Yk), "c")
            e = P.s("drvnlknb", [], f"|- ( {Yk} e. LKn <-> {exd(Yk)} )")
            c3.add("sylibr", [exd(Yk), e], f"{Yk} e. LKn")
            c3.rexi(prv, lk)
            return prv
        ex = f"E. d e. Drvn {sub(body, 'l', 'k')}"
        return c2.rexe(ex, fc2, w="c")
    cb.rexe(rhs, fk2, w="k")
    bwd = c.ded(cb, prv)
    c.add("impbid", [fwd, bwd], f"( {prv} <-> {rhs} )")
    c.add("bitrd", [bi, f"( {prv} <-> {rhs} )"], f"( T |-n A <-> {rhs} )")
    return thm(
        "drvnprvn",
        "Provability by coded derivations:  ` A ` is provable from the "
        "set of formulas ` T ` exactly when, for some code ` l ` of a "
        "finite subset of ` T ` , a coded derivation concludes the "
        "negations of its members together with ` A ` .  The hypothesis "
        "` A e. W ` is needed:  for a proper class ` A ` the left side is "
        "false while the right side holds for an inconsistent ` T ` .",
        f"|- ( {H} -> ( T |-n A <-> {rhs} ) )", P.steps)


ALL = [lsetnval(), lsetnel(), lsetnss(), lsetnfi(), lsetn0(),
       lsetncons_gen(False), lsetncons_gen(True), lsetnsurj(), lsetnfpw(),
       dcnval(), dcnnn(), dcncon(), dcnlt(), dcn11(),
       drvnind(), drvnelg(), drvnclnn(), drvnss(), drvnnn(), drvnex(),
       drvnind2()] + [drvnrule(r) for r in RULES] + [
    drvnlk(r) for r in RULES] + [
    drvnlkn(), drvncel(), drvncomp(), drvnlknb(), drvnprvn()]
