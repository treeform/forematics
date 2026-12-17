"""Derivable sequents ` LKn ` of the one-sided sequent calculus and
provability ` |-n ` :  the closure of finite sets of formulas under the
rules, the rules themselves, rule induction, and the basic properties of
provability."""
AUTHOR = "opus"
LIBRARY = "the Foundation library for Lean"
MOD = "Foundation.FirstOrder.LK.Basic"

S0 = "( SForm ` 0 )"
S1 = "( SForm ` 1 )"
F = f"( ~P {S0} i^i Fin )"
BOUND = ["d", "p", "q", "s", "t", "u", "x"]
CLASSES = ["A", "B", "D", "S", "T", "U", "V", "W", "X"]
PHI = (
    "( ( A. p e. ( SForm ` 0 ) { p , ( FNeg ` p ) } e. d /\\ { T.n } e. d "
    "/\\ A. s e. d A. t e. ( ~P ( SForm ` 0 ) i^i Fin ) ( s C_ t -> t e. d "
    ") ) /\\ A. s e. ( ~P ( SForm ` 0 ) i^i Fin ) ( A. p e. ( SForm ` 0 ) "
    "A. q e. ( SForm ` 0 ) ( ( ( s u. { p , q } ) e. d -> ( s u. { ( p \\/n "
    "q ) } ) e. d ) /\\ ( ( ( s u. { p } ) e. d /\\ ( s u. { q } ) e. d ) "
    "-> ( s u. { ( p /\\n q ) } ) e. d ) ) /\\ A. p e. ( SForm ` 1 ) ( ( ( "
    "( FSh \" s ) u. { ( 0 ( FSubst ` ( FSh ` p ) ) ( FVar ` 0 ) ) } ) e. "
    "d -> ( s u. { ( A.n ` p ) } ) e. d ) /\\ A. u e. ( STerm ` 0 ) ( ( s "
    "u. { ( 0 ( FSubst ` p ) u ) } ) e. d -> ( s u. { ( E.n ` p ) } ) e. d "
    ") ) /\\ A. t e. ( ~P ( SForm ` 0 ) i^i Fin ) A. p e. ( SForm ` 0 ) ( ( "
    "( s u. { p } ) e. d /\\ ( t u. { ( FNeg ` p ) } ) e. d ) -> ( s u. t "
    ") e. d ) ) )"
)
K = "{ d | " + PHI + " }"
Q = "( ( FNeg \" s ) u. { p } ) e. LKn"
PRV = f"E. s e. ( ~P t i^i Fin ) {Q}"


def sub(text, var, val):
    """Replaces the token ` var ` by ` val ` ."""
    return " ".join(val if w == var else w for w in text.split())


def phi(dd):
    """The closure condition of ~ df-lkn for the class ` dd ` ."""
    return sub(PHI, "d", dd)


def m(expr):
    """Returns a math string for a comment, with backquotes doubled."""
    return "` " + expr.replace("`", "``") + " `"


# Parsing of the small fragment of set.mm syntax used here.
INFIX = {"u.", '"', "`", "i^i"}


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
    if x == "~P":
        j, a = pclass(t, i + 1)
        return j, ("pw", t[i:j], a)
    if x == "{":
        j, a = pclass(t, i + 1)
        if t[j] == "}":
            return j + 1, ("sn", t[i:j + 1], a)
        assert t[j] == ","
        k, b = pclass(t, j + 1)
        assert t[k] == "}"
        return k + 1, ("pr", t[i:k + 1], a, b)
    if x == "(":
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
        assert t[i + 2] == "e."
        j, dom = pclass(t, i + 3)
        k, body = pwff(t, j)
        return k, ("ral" if x == "A." else "rex", t[i:k], v, dom, body)
    if x == "(":
        e = close(t, i, "(", ")")
        if e + 1 >= len(t) or t[e + 1] not in ("e.", "C_", "="):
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
    k, b = pclass(t, j + 1)
    return k, ("rel", t[i:k], rel, a, b)


def parse(text):
    t = text.split()
    j, n = pwff(t, 0)
    assert j == len(t), text
    return n


def txt(n):
    return " ".join(n[1])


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


CEQ = {"u.": "uneq12d", '"': "imaeq12d", "`": "fveq12d", "i^i": "ineq12d"}
WEQ = {"/\\": "anbi12d", "->": "imbi12d", "an3": "3anbi123d"}
REQ = {"e.": "eleq12d", "C_": "sseq12d", "=": "eqeq12d"}


def ceq(P, ph, n, var, val):
    """Proves ` ( ph -> X = X' ) ` for the class node ` n ` ."""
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
    else:
        a, o, b = n[2:5]
        h = [ceq(P, ph, c, var, val)[1] for c in (o, a, b)]
        ref = "oveq123d"
    return new, P.s(ref, h, f"|- ( {ph} -> {old} = {new} )")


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
    if k == "rel":
        h = [ceq(P, ph, c, var, val)[1] for c in n[3:5]]
        return new, P.s(REQ[n[2]], h, stmt)
    h = [weq(P, ph, c, var, val)[1] for c in n[2:]]
    return new, P.s(WEQ[k], h, stmt)


def eqhyp(P, text, var, val):
    """Proves ` ( var = val -> ( text <-> text' ) ) ` ."""
    return weq(P, f"{var} = {val}", parse(text), var, val)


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

    def split(self, rhs):
        """Adds the conjuncts of a known conjunction as facts."""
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

    def part(self, rhs, i):
        """The ` i ` -th conjunct of a known conjunction."""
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

    def fpw(self, a, b):
        """From ` a C_ b ` and ` a e. Fin ` , ` a e. ( ~P b i^i Fin ) ` ."""
        conj = f"( {a} C_ {b} /\\ {a} e. Fin )"
        self.add("jca", [f"{a} C_ {b}", f"{a} e. Fin"], conj)
        e = self.P.s("elfpw", [],
                     f"|- ( {a} e. ( ~P {b} i^i Fin ) <-> {conj} )")
        return self.add("sylibr", [conj, e], f"{a} e. ( ~P {b} i^i Fin )")

    def unfpw(self, a, b):
        """From ` a e. ( ~P b i^i Fin ) ` , ` a C_ b ` and ` a e. Fin ` ."""
        conj = f"( {a} C_ {b} /\\ {a} e. Fin )"
        e = self.P.s("elfpw", [],
                     f"|- ( {a} e. ( ~P {b} i^i Fin ) <-> {conj} )")
        self.add("sylib", [f"{a} e. ( ~P {b} i^i Fin )", e], conj)
        self.split(conj)


def rr(c, body, v, dom, ref="ralrimiva"):
    """From ` ( ( ph /\\ v e. dom ) -> body ) ` in ` c ` , the parent fact."""
    rhs = f"A. {v} e. {dom} {body}"
    p = c.parent
    n = c.P.s(ref, [c.get(body)], f"|- ( {p.s} -> {rhs} )")
    p.facts[rhs] = n
    return rhs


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


# Theorems.


def lknab():
    P = Pf()
    _, e = eqhyp(P, PHI, "d", "D")
    P.s("elabg", [e], f"|- ( D e. V -> ( D e. {K} <-> {phi('D')} ) )")
    return thm(
        "lknab",
        "A class is in the class of classes closed under the rules of "
        "~ df-lkn exactly when it satisfies the closure condition.",
        f"|- ( D e. V -> ( D e. {K} <-> {phi('D')} ) )", P.steps)


def lknind():
    P = Pf()
    H = f"( D e. V /\\ {phi('D')} )"
    a = P.s("lknab", [], f"|- ( D e. V -> ( D e. {K} <-> {phi('D')} ) )")
    b = P.s("biimpar", [a], f"|- ( {H} -> D e. {K} )")
    c = P.s("intss1", [], f"|- ( D e. {K} -> |^| {K} C_ D )")
    d = P.s("syl", [b, c], f"|- ( {H} -> |^| {K} C_ D )")
    e = P.s("df-lkn", [], f"|- LKn = |^| {K}")
    P.s("eqsstrid", [e, d], f"|- ( {H} -> LKn C_ D )")
    return thm(
        "lknind",
        "Rule induction for the sequent calculus:  every set that is "
        "closed under the rules of ~ df-lkn contains all derivable "
        "sequents.  See ~ lknind2 for the form that may assume the "
        "premises derivable and needs no set hypothesis.",
        f"|- ( {H} -> LKn C_ D )", P.steps)


def lknelg():
    P = Pf()
    e = P.s("df-lkn", [], f"|- LKn = |^| {K}")
    a = P.s("eleq2i", [e], f"|- ( A e. LKn <-> A e. |^| {K} )")
    rhs = f"A. d ( {PHI} -> A e. d )"
    b = P.s("elintabg", [], f"|- ( A e. V -> ( A e. |^| {K} <-> {rhs} ) )")
    P.s("bitrid", [a, b], f"|- ( A e. V -> ( A e. LKn <-> {rhs} ) )")
    return thm(
        "lknelg",
        "A set is a derivable sequent exactly when it is in every class "
        "closed under the rules of ~ df-lkn .",
        f"|- ( A e. V -> ( A e. LKn <-> {rhs} ) )", P.steps)


def lknclpw():
    P = Pf()
    G = "( ~P X i^i Fin )"
    ss = f"{S0} C_ X"
    hx = f"A. x e. {S0} ( FNeg ` x ) e. X"
    H = f"( {ss} /\\ {hx} )"
    c0 = Ctx(P, H, parts=[ss, hx])
    tree = parse(phi(G))
    left, right = tree[2], tree[3]
    I, T, W = (txt(n) for n in left[2:])
    R1, R2, R3 = right[4][2:]
    # A formula with its negation.
    c1 = c0.sub(f"p e. {S0}")
    c1.add("sseldd", [ss, f"p e. {S0}"], "p e. X")
    c1.inst(hx, ["p"])
    pr = "{ p , ( FNeg ` p ) }"
    c1.app("prssi", ["p e. X", "( FNeg ` p ) e. X"], f"{pr} C_ X")
    c1.cl("prfi", f"{pr} e. Fin")
    c1.fpw(pr, "X")
    rr(c1, f"{pr} e. {G}", "p", S0)
    # The true formula.
    t1 = P.s("sformtop", [], f"|- ( 0 e. NN0 -> T.n e. {S0} )")
    t2 = P.s("0nn0", [], "|- 0 e. NN0")
    t3 = P.s("ax-mp", [t2, t1], f"|- T.n e. {S0}")
    c0.add("a1i", [t3], f"T.n e. {S0}")
    c0.add("sseldd", [ss, f"T.n e. {S0}"], "T.n e. X")
    c0.add("snssd", ["T.n e. X"], "{ T.n } C_ X")
    c0.cl("snfi", "{ T.n } e. Fin")
    c0.fpw("{ T.n }", "X")
    # Weakening.
    cs = c0.sub(f"s e. {G}")
    cw = cs.sub(f"t e. {F}")
    cw.unfpw("t", S0)
    cw.add("sstrd", [f"t C_ {S0}", ss], "t C_ X")
    cw.fpw("t", "X")
    cw.add("a1d", [f"t e. {G}"], f"( s C_ t -> t e. {G} )")
    b = rr(cw, f"( s C_ t -> t e. {G} )", "t", F)
    rr(cs, b, "s", G)
    c0.add("3jca", [I, T, W], txt(left))
    # The other rules: the conclusion is a finite set of formulas.
    c3 = c0.sub(f"s e. {F}")
    c3.unfpw("s", S0)
    c3.add("sstrd", [f"s C_ {S0}", ss], "s C_ X")

    def addsn(c, x):
        c.add("sseldd", [ss, f"{x} e. {S0}"], f"{x} e. X")
        c.add("snssd", [f"{x} e. X"], f"{{ {x} }} C_ X")
        su = f"( s u. {{ {x} }} )"
        c.add("unssd", ["s C_ X", f"{{ {x} }} C_ X"], f"{su} C_ X")
        c.cl("snfi", f"{{ {x} }} e. Fin")
        c.app("unfi", ["s e. Fin", f"{{ {x} }} e. Fin"], f"{su} e. Fin")
        return c.fpw(su, "X")

    def nn0(c, x, lvl):
        sl = f"( SForm ` {lvl} )"
        c.cl("sformss", f"{sl} C_ NN0")
        c.add("sseldd", [f"{sl} C_ NN0", f"{x} e. {sl}"], f"{x} e. NN0")
        c.cl("0nn0", "0 e. NN0")

    # Disjunction and conjunction.
    cp = c3.sub(f"p e. {S0}")
    c4 = cp.sub(f"q e. {S0}")
    nn0(c4, "p", 0)
    nn0(c4, "q", 0)
    both = f"( p e. {S0} /\\ q e. {S0} )"
    c4.add("jca", [f"p e. {S0}", f"q e. {S0}"], both)
    imps = []
    for op, lab, n in (("\\/n", "sformor", R1[4][4][2]),
                       ("/\\n", "sforman", R1[4][4][3])):
        f = f"( p {op} q )"
        c4.app(lab, ["0 e. NN0", "p e. NN0", "q e. NN0"],
               f"( {f} e. {S0} <-> {both} )")
        c4.add("mpbird", [both, f"( {f} e. {S0} <-> {both} )"],
               f"{f} e. {S0}")
        addsn(c4, f)
        imp = txt(n)
        c4.add("a1d", [f"( s u. {{ {f} }} ) e. {G}"], imp)
        imps.append(imp)
    body = f"( {imps[0]} /\\ {imps[1]} )"
    c4.add("jca", imps, body)
    b = rr(c4, body, "q", S0)
    rr(cp, b, "p", S0)
    # The quantifiers.
    c5 = c3.sub(f"p e. {S1}")
    nn0(c5, "p", 1)
    s01 = "( SForm ` ( 0 + 1 ) )"
    e1 = P.s("0p1e1", [], "|- ( 0 + 1 ) = 1")
    e2 = P.s("fveq2i", [e1], f"|- {s01} = {S1}")
    c5.add("a1i", [e2], f"{s01} = {S1}")
    c5.add("eleqtrrd", [f"p e. {S1}", f"{s01} = {S1}"], f"p e. {s01}")
    qb = R2[4]
    imps = []
    for op, lab in (("A.n", "sformaln"), ("E.n", "sformexn")):
        f = f"( {op} ` p )"
        bi = f"( {f} e. {S0} <-> p e. {s01} )"
        c5.app(lab, ["0 e. NN0", "p e. NN0"], bi)
        c5.add("mpbird", [f"p e. {s01}", bi], f"{f} e. {S0}")
        addsn(c5, f)
        if op == "A.n":
            imp = txt(qb[2])
            c5.add("a1d", [f"( s u. {{ {f} }} ) e. {G}"], imp)
        else:
            inner = qb[3]
            imp = txt(inner[4])
            c5.add("a1d", [f"( s u. {{ {f} }} ) e. {G}"], imp)
            n = P.s("ralrimivw", [c5.get(imp)],
                    f"|- ( {c5.s} -> {txt(inner)} )")
            imp = txt(inner)
            c5.facts[imp] = n
        imps.append(imp)
    c5.add("jca", imps, txt(qb))
    rr(c5, txt(qb), "p", S1)
    # Cut.
    ct = c3.sub(f"t e. {F}")
    ct.unfpw("t", S0)
    ct.add("sstrd", [f"t C_ {S0}", ss], "t C_ X")
    c6 = ct.sub(f"p e. {S0}")
    c6.add("unssd", ["s C_ X", "t C_ X"], "( s u. t ) C_ X")
    c6.app("unfi", ["s e. Fin", "t e. Fin"], "( s u. t ) e. Fin")
    c6.fpw("( s u. t )", "X")
    imp = txt(R3[4][4])
    c6.add("a1d", [f"( s u. t ) e. {G}"], imp)
    b = rr(c6, imp, "p", S0)
    rr(ct, b, "t", F)
    c3.add("3jca", [txt(R1), txt(R2), txt(R3)], txt(right[4]))
    rr(c3, txt(right[4]), "s", F)
    c0.add("jca", [txt(left), txt(right)], phi(G))
    return thm(
        "lknclpw",
        "The finite subsets of any class ` X ` that contains all formulas "
        "and their negations satisfy the closure condition of ~ df-lkn :  "
        "the conclusion of every rule is a finite set of members of ` X ` .",
        f"|- ( {H} -> {phi(G)} )", P.steps)


def lknex():
    P = Pf()
    X0 = '( NN0 u. ( FNeg " NN0 ) )'
    G0 = f"( ~P {X0} i^i Fin )"
    a = P.s("sformss", [], f"|- {S0} C_ NN0")
    b = P.s("ssun1", [], f"|- NN0 C_ {X0}")
    ab = P.s("sstri", [a, b], f"|- {S0} C_ {X0}")
    x1 = P.s("sseli", [a], f"|- ( x e. {S0} -> x e. NN0 )")
    fn = P.s("fnegfn", [], "|- FNeg Fn NN0")
    si = P.s("ssid", [], "|- NN0 C_ NN0")
    im = '( FNeg " NN0 )'
    f1 = P.s("fnfvima", [], "|- ( ( FNeg Fn NN0 /\\ NN0 C_ NN0 /\\ "
             f"x e. NN0 ) -> ( FNeg ` x ) e. {im} )")
    x2 = P.s("mp3an12", [fn, si, f1],
             f"|- ( x e. NN0 -> ( FNeg ` x ) e. {im} )")
    x3 = P.s("elun2", [],
             f"|- ( ( FNeg ` x ) e. {im} -> ( FNeg ` x ) e. {X0} )")
    x4 = P.s("syl", [x1, x2], f"|- ( x e. {S0} -> ( FNeg ` x ) e. {im} )")
    x5 = P.s("syl", [x4, x3], f"|- ( x e. {S0} -> ( FNeg ` x ) e. {X0} )")
    hx = f"A. x e. {S0} ( FNeg ` x ) e. {X0}"
    x6 = P.s("rgen", [x5], f"|- {hx}")
    cl = P.s("lknclpw", [], f"|- ( ( {S0} C_ {X0} /\\ {hx} ) -> "
             f"{phi(G0)} )")
    ph = P.s("mp2an", [ab, x6, cl], f"|- {phi(G0)}")
    n1 = P.s("nn0ex", [], "|- NN0 e. _V")
    f2 = P.s("fnex", [], "|- ( ( FNeg Fn NN0 /\\ NN0 e. _V ) -> "
             "FNeg e. _V )")
    f3 = P.s("mp2an", [fn, n1, f2], "|- FNeg e. _V")
    f4 = P.s("imaexg", [], f"|- ( FNeg e. _V -> {im} e. _V )")
    f5 = P.s("ax-mp", [f3, f4], f"|- {im} e. _V")
    f6 = P.s("unex", [n1, f5], f"|- {X0} e. _V")
    f7 = P.s("pwex", [f6], f"|- ~P {X0} e. _V")
    f8 = P.s("inex1", [f7], f"|- {G0} e. _V")
    i1 = P.s("lknind", [], f"|- ( ( {G0} e. _V /\\ {phi(G0)} ) -> "
             f"LKn C_ {G0} )")
    i2 = P.s("mp2an", [f8, ph, i1], f"|- LKn C_ {G0}")
    P.s("ssexi", [f8, i2], "|- LKn e. _V")
    return thm(
        "lknex",
        "The class of derivable sequents is a set:  it is included in the "
        "set of finite sets of codes of formulas and their negations.",
        "|- LKn e. _V", P.steps)


def lknss():
    P = Pf()
    hx = f"A. x e. {S0} ( FNeg ` x ) e. {S0}"
    a = P.s("sfnegcl", [], f"|- ( x e. {S0} -> ( FNeg ` x ) e. {S0} )")
    b = P.s("rgen", [a], f"|- {hx}")
    c = P.s("ssid", [], f"|- {S0} C_ {S0}")
    d = P.s("lknclpw", [],
            f"|- ( ( {S0} C_ {S0} /\\ {hx} ) -> {phi(F)} )")
    f = P.s("mp2an", [c, b, d], f"|- {phi(F)}")
    g1 = P.s("fvex", [], f"|- {S0} e. _V")
    g2 = P.s("pwex", [g1], f"|- ~P {S0} e. _V")
    g3 = P.s("inex1", [g2], f"|- {F} e. _V")
    i = P.s("lknind", [], f"|- ( ( {F} e. _V /\\ {phi(F)} ) -> LKn C_ {F} )")
    P.s("mp2an", [g3, f, i], f"|- LKn C_ {F}")
    return thm(
        "lknss",
        "Every derivable sequent is a finite set of formulas.",
        f"|- LKn C_ {F}", P.steps)


def lknsf(label, i):
    P = Pf()
    a = P.s("lknss", [], f"|- LKn C_ {F}")
    b = P.s("sseli", [a], f"|- ( S e. LKn -> S e. {F} )")
    conj = f"( S C_ {S0} /\\ S e. Fin )"
    e = P.s("elfpw", [], f"|- ( S e. {F} <-> {conj} )")
    c = P.s("sylib", [b, e], f"|- ( S e. LKn -> {conj} )")
    rhs = [f"S C_ {S0}", "S e. Fin"][i]
    P.s(["simpld", "simprd"][i], [c], f"|- ( S e. LKn -> {rhs} )")
    what = ["a set of formulas", "finite"][i]
    return thm(
        label,
        f"A derivable sequent is {what}.",
        f"|- ( S e. LKn -> {rhs} )", P.steps)


def rule(label, text, parts, prems, concl, setfn, getfn, form="imp"):
    """A rule of ~ df-lkn holds for ` LKn ` .

    ` parts ` are the side conditions, ` prems ` the premises in ` LKn ` ,
    ` concl ` the conclusion sequent.  ` setfn(c) ` proves that the
    conclusion is a set, ` getfn(c2, ph) ` returns the fact
    ` ( premises in d -> concl e. d ) ` or ` concl e. d ` .
    """
    P = Pf()
    goal = f"{concl} e. LKn"
    if form == "imp":
        H = parts[0] if len(parts) == 1 else "( " + " /\\ ".join(parts) + " )"
        PR = prems[0] if len(prems) == 1 else \
            "( " + " /\\ ".join(prems) + " )"
        root = f"( {H} /\\ {PR} )"
        c = Ctx(P, root, parts=[H, PR])
        if len(parts) > 1:
            c.split(H)
        if len(prems) > 1:
            c.split(PR)
        stmt = f"|- ( {H} -> ( {PR} -> {goal} ) )"
    elif form == "flat":
        H = "( " + " /\\ ".join(prems + parts) + " )"
        c = Ctx(P, H, parts=prems + parts)
        stmt = f"|- ( {H} -> {goal} )"
    else:
        H = parts[0]
        c = Ctx(P, H, parts=parts)
        stmt = f"|- ( {H} -> {goal} )"
    setfn(c)
    rhs = f"A. d ( {PHI} -> {concl} e. d )"
    bi = f"( {goal} <-> {rhs} )"
    e = P.s("lknelg", [], f"|- ( {concl} e. _V -> {bi} )")
    c.add("syl", [f"{concl} e. _V", e], bi)
    c2 = c.sub(PHI)
    ab = P.s("abid", [], f"|- ( d e. {K} <-> {PHI} )")
    c2.add("sylibr", [PHI, ab], f"d e. {K}")
    c2.app("intss1", [f"d e. {K}"], f"|^| {K} C_ d")
    dl = P.s("df-lkn", [], f"|- LKn = |^| {K}")
    c2.add("eqsstrid", [dl, f"|^| {K} C_ d"], "LKn C_ d")
    for pm in prems:
        x = pm[:-len(" e. LKn")]
        c2.add("sseldd", ["LKn C_ d", pm], f"{x} e. d")
    fact = getfn(c2)
    if fact != f"{concl} e. d":
        n = parse(fact)
        assert n[0] == "->"
        c2.add("mpd", [txt(n[2]), fact], f"{concl} e. d")
    x = P.s("ex", [c2.get(f"{concl} e. d")],
            f"|- ( {c.s} -> ( {PHI} -> {concl} e. d ) )")
    y = P.s("alrimiv", [x], f"|- ( {c.s} -> {rhs} )")
    z = c.add("mpbird", [y, bi], goal)
    if form == "imp":
        P.s("ex", [z], stmt)
    return thm(label, text, stmt, P.steps)


def premsd(c, prems):
    """Conjunction of the premises in ` d ` ."""
    ds = [p.replace(" e. LKn", " e. d") for p in prems]
    if len(ds) == 2:
        c.add("jca", ds, f"( {ds[0]} /\\ {ds[1]} )")


def lknid():
    def setfn(c):
        c.cl("prex", "{ A , ( FNeg ` A ) } e. _V")

    def getfn(c):
        left = c.part(PHI, 0)
        idc = c.part(left, 0)
        return c.inst(idc, ["A"])
    return rule(
        "lknid",
        "A formula together with its negation is a derivable sequent.  "
        "This is the rule identity of LK.Derivation in the Foundation "
        "library for Lean, which there is stated for atomic formulas only.",
        [f"A e. {S0}"], [], "{ A , ( FNeg ` A ) }", setfn, getfn,
        form="closed")


def lkntop():
    P = Pf()
    sn = "{ T.n }"
    rhs = f"A. d ( {PHI} -> {sn} e. d )"
    c = Ctx(P, PHI, parts=[PHI])
    left = c.part(PHI, 0)
    c.part(left, 1)
    a = c.get(f"{sn} e. d")
    b = P.s("ax-gen", [a], f"|- {rhs}")
    e = P.s("snex", [], f"|- {sn} e. _V")
    f = P.s("lknelg", [], f"|- ( {sn} e. _V -> ( {sn} e. LKn <-> {rhs} ) )")
    g = P.s("ax-mp", [e, f], f"|- ( {sn} e. LKn <-> {rhs} )")
    P.s("mpbir", [b, g], f"|- {sn} e. LKn")
    return thm(
        "lkntop",
        "The sequent made of the true formula alone is derivable.  This "
        "is the rule verum of LK.Derivation in the Foundation library "
        "for Lean.", f"|- {sn} e. LKn", P.steps)


def lknwk():
    def setfn(c):
        c.add("elexd", [f"U e. {F}"], "U e. _V")

    def getfn(c):
        left = c.part(PHI, 0)
        w = c.part(left, 2)
        f = c.inst(w, ["S", "U"])
        c.add("mpd", ["S C_ U", f], "U e. d")
        return "U e. d"
    return rule(
        "lknwk",
        "Weakening:  a finite set of formulas that includes a derivable "
        "sequent is derivable.  This is the rule weakening of "
        "LK.Derivation in the Foundation library for Lean, there adding "
        "one formula at a time.",
        [f"U e. {F}", "S C_ U"], ["S e. LKn"], "U", setfn, getfn,
        form="flat")


def unset(c, a, b, bset):
    """Proves ` ( a u. b ) e. _V ` from ` a e. F ` and a fact on ` b ` ."""
    if bset:
        c.app("unexg", [f"{a} e. {F}", f"{b} e. {F}"],
              f"( {a} u. {b} ) e. _V")
    else:
        c.cl("snex", f"{b} e. _V")
        c.app("unexg", [f"{a} e. {F}", f"{b} e. _V"],
              f"( {a} u. {b} ) e. _V")


def rulesR(c, k, vals, j=None, more=None):
    """Instantiates the rules clause ` k ` at ` S ` and ` vals ` ."""
    r = c.part(PHI, 1)
    body = c.inst(r, ["S"])
    cl = c.part(body, k)
    f = c.inst(cl, vals)
    if j is not None:
        f = c.part(f, j)
    if more:
        f = c.inst(f, more)
    return f


def lknbin(label, op, j, word, lean):
    sn = f"{{ ( A {op} B ) }}"
    if j == 0:
        prems = ["( S u. { A , B } ) e. LKn"]
    else:
        prems = ["( S u. { A } ) e. LKn", "( S u. { B } ) e. LKn"]

    def setfn(c):
        unset(c, "S", sn, False)

    def getfn(c):
        premsd(c, prems)
        return rulesR(c, 0, ["A", "B"], j)
    return rule(
        label,
        f"The {word} rule of the sequent calculus.  This is the rule "
        f"{lean} of LK.Derivation in the Foundation library for Lean.",
        [f"S e. {F}", f"A e. {S0}", f"B e. {S0}"], prems,
        f"( S u. {sn} )", setfn, getfn)


def lknal():
    sn = "{ ( A.n ` A ) }"
    prems = ['( ( FSh " S ) u. { ( 0 ( FSubst ` ( FSh ` A ) ) '
             "( FVar ` 0 ) ) } ) e. LKn"]

    def setfn(c):
        unset(c, "S", sn, False)

    def getfn(c):
        return rulesR(c, 1, ["A"], 0)
    return rule(
        "lknal",
        "The rule for the universal quantifier:  the free variable zero "
        "is the fresh variable, after shifting the free variables of the "
        "rest of the sequent.  This is the rule all of LK.Derivation in "
        "the Foundation library for Lean.",
        [f"S e. {F}", f"A e. {S1}"], prems, f"( S u. {sn} )", setfn, getfn)


def lknexn():
    sn = "{ ( E.n ` A ) }"
    prems = ["( S u. { ( 0 ( FSubst ` A ) U ) } ) e. LKn"]

    def setfn(c):
        unset(c, "S", sn, False)

    def getfn(c):
        return rulesR(c, 1, ["A"], 1, ["U"])
    return rule(
        "lknexn",
        "The rule for the existential quantifier, with any closed term as "
        "witness.  This is the rule exs of LK.Derivation in the "
        "Foundation library for Lean.",
        [f"S e. {F}", f"A e. {S1}", "U e. ( STerm ` 0 )"], prems,
        f"( S u. {sn} )", setfn, getfn)


def lkncut():
    prems = ["( S u. { A } ) e. LKn", "( T u. { ( FNeg ` A ) } ) e. LKn"]

    def setfn(c):
        unset(c, "S", "T", True)

    def getfn(c):
        premsd(c, prems)
        return rulesR(c, 2, ["T", "A"])
    return rule(
        "lkncut",
        "The cut rule of the sequent calculus.  This is the rule cut of "
        "LK.Derivation in the Foundation library for Lean.",
        [f"S e. {F}", f"T e. {F}", f"A e. {S0}"], prems, "( S u. T )",
        setfn, getfn)


def lknind2():
    P = Pf()
    DL = "( D i^i LKn )"
    a = P.s("lknex", [], "|- LKn e. _V")
    b = P.s("inex2", [a], f"|- {DL} e. _V")
    c = P.s("lknind", [], f"|- ( ( {DL} e. _V /\\ {phi(DL)} ) -> "
            f"LKn C_ {DL} )")
    d = P.s("mpan", [b, c], f"|- ( {phi(DL)} -> LKn C_ {DL} )")
    e = P.s("inss1", [], f"|- {DL} C_ D")
    P.s("sstrdi", [d, e], f"|- ( {phi(DL)} -> LKn C_ D )")
    return thm(
        "lknind2",
        "Rule induction for the sequent calculus, in the form used in "
        "practice:  if the derivable sequents with property ` D ` are "
        "closed under the rules, then every derivable sequent has property "
        "` D ` .  The premises of each rule may be assumed derivable.",
        f"|- ( {phi(DL)} -> LKn C_ D )", P.steps)


def prvnbr():
    P = Pf()
    b1, e1 = eqhyp(P, PRV, "t", "T")
    b2, e2 = eqhyp(P, b1, "p", "A")
    df = P.s("df-prvn", [], f"|- |-n = {{ <. t , p >. | {PRV} }}")
    stmt = f"|- ( ( T e. V /\\ A e. W ) -> ( T |-n A <-> {b2} ) )"
    P.s("brabg", [e1, e2, df], stmt)
    return thm(
        "prvnbr",
        "Provability:  a formula ` A ` is provable from ` T ` when, for a "
        "finite subset of ` T ` , the sequent made of the negations of its "
        "members and of ` A ` is derivable.", stmt, P.steps)


def prvnrel():
    P = Pf()
    df = P.s("df-prvn", [], f"|- |-n = {{ <. t , p >. | {PRV} }}")
    P.s("relopabi", [df], "|- Rel |-n")
    return thm("prvnrel", "Provability is a relation.", "|- Rel |-n",
               P.steps)


def prvbi(P, c, T, A, V, W):
    """The fact ` ( T |-n A <-> ... ) ` from ` T e. V ` and ` A e. W ` ."""
    body = sub(sub(PRV, "t", T), "p", A)
    bi = f"( {T} |-n {A} <-> {body} )"
    c.app("prvnbr", [f"{T} e. {V}", f"{A} e. {W}"], bi)
    return bi, body


def relex(P, c, T, A):
    rel = P.s("prvnrel", [], "|- Rel |-n")
    conj = f"( {T} e. _V /\\ {A} e. _V )"
    c.app("brrelex12i", [f"{T} |-n {A}"], conj, hyps=[rel])
    c.split(conj)


def prvnsf():
    P = Pf()
    H = "T |-n A"
    c = Ctx(P, H, parts=[H])
    relex(P, c, "T", "A")
    bi, body = prvbi(P, c, "T", "A", "_V", "_V")
    c.add("mpbid", [H, bi], body)
    seq = '( ( FNeg " s ) u. { A } )'
    c3 = c.sub("s e. ( ~P T i^i Fin )").sub(f"{seq} e. LKn")
    c3.app("lknsf", [f"{seq} e. LKn"], f"{seq} C_ {S0}")
    c3.app("snidg", ["A e. _V"], "A e. { A }")
    c3.app("elun2", ["A e. { A }"], f"A e. {seq}")
    c3.add("sseldd", [f"{seq} C_ {S0}", f"A e. {seq}"], f"A e. {S0}")
    P.s("r19.29a", [c3.get(f"A e. {S0}"), c.get(body)],
        f"|- ( {H} -> A e. {S0} )")
    return thm(
        "prvnsf",
        "A provable formula is a formula.",
        f"|- ( {H} -> A e. {S0} )", P.steps)


def prvnss():
    P = Pf()
    parts = ["T C_ U", "U e. V", "T |-n A"]
    H = "( " + " /\\ ".join(parts) + " )"
    c = Ctx(P, H, parts=parts)
    relex(P, c, "T", "A")
    bi, body = prvbi(P, c, "T", "A", "_V", "_V")
    c.add("mpbid", ["T |-n A", bi], body)
    c.add("sspwd", ["T C_ U"], "~P T C_ ~P U")
    inc = "( ~P T i^i Fin ) C_ ( ~P U i^i Fin )"
    c.add("ssrind", ["~P T C_ ~P U"], inc)
    bi2, body2 = prvbi(P, c, "U", "A", "V", "_V")
    s = P.s("ssrexv", [], f"|- ( {inc} -> ( {body} -> {body2} ) )")
    c.add("sylc", [inc, body, s], body2)
    c.add("mpbird", [body2, bi2], "U |-n A")
    return thm(
        "prvnss",
        "Provability is monotone in the theory:  a formula provable from "
        "` T ` is provable from any larger set ` U ` .",
        f"|- ( {H} -> U |-n A )", P.steps)


def rexat(P, c, T, val, seqeq=None):
    """From ` val e. ( ~P T i^i Fin ) ` and ` Q(val) ` , the existential."""
    body = sub(PRV, "t", T)
    body = sub(body, "p", "A")
    n = parse(body)
    inner = txt(n[4])
    new, e = weq(P, f"s = {val}", n[4], "s", val)
    dom = f"( ~P {T} i^i Fin )"
    r = P.s("rspcev", [e],
            f"|- ( ( {val} e. {dom} /\\ {new} ) -> {body} )")
    c.use(r, [f"{val} e. {dom}", new], body)
    return body


def prvnsn():
    P = Pf()
    parts = ["T e. V", "A e. W", "{ A } e. LKn"]
    H = "( " + " /\\ ".join(parts) + " )"
    c = Ctx(P, H, parts=parts)
    e1 = P.s("ima0", [], '|- ( FNeg " (/) ) = (/)')
    e2 = P.s("uneq1i", [e1],
             '|- ( ( FNeg " (/) ) u. { A } ) = ( (/) u. { A } )')
    e3 = P.s("0un", [], "|- ( (/) u. { A } ) = { A }")
    e4 = P.s("eqtri", [e2, e3], '|- ( ( FNeg " (/) ) u. { A } ) = { A }')
    q0 = '( ( FNeg " (/) ) u. { A } ) e. LKn'
    c.add("eqeltrid", [e4, "{ A } e. LKn"], q0)
    a = P.s("0elpw", [], "|- (/) e. ~P T")
    b = P.s("0fi", [], "|- (/) e. Fin")
    ab = P.s("pm3.2i", [a, b], "|- ( (/) e. ~P T /\\ (/) e. Fin )")
    el = P.s("elin", [], "|- ( (/) e. ( ~P T i^i Fin ) <-> "
             "( (/) e. ~P T /\\ (/) e. Fin ) )")
    m0 = P.s("mpbir", [ab, el], "|- (/) e. ( ~P T i^i Fin )")
    c.add("a1i", [m0], "(/) e. ( ~P T i^i Fin )")
    body = rexat(P, c, "T", "(/)")
    bi, _ = prvbi(P, c, "T", "A", "V", "W")
    c.add("mpbird", [body, bi], "T |-n A")
    return thm(
        "prvnsn",
        "A formula that is derivable as a sequent on its own is provable "
        "from any set, using no member of it.",
        f"|- ( {H} -> T |-n A )", P.steps)


def prvntop():
    P = Pf()
    a = P.s("sformtop", [], f"|- ( 0 e. NN0 -> T.n e. {S0} )")
    b = P.s("0nn0", [], "|- 0 e. NN0")
    c = P.s("ax-mp", [b, a], f"|- T.n e. {S0}")
    d = P.s("lkntop", [], "|- { T.n } e. LKn")
    e = P.s("prvnsn", [], f"|- ( ( T e. V /\\ T.n e. {S0} /\\ "
            "{ T.n } e. LKn ) -> T |-n T.n )")
    P.s("mp3an23", [c, d, e], "|- ( T e. V -> T |-n T.n )")
    return thm("prvntop", "The true formula is provable from any set.",
               "|- ( T e. V -> T |-n T.n )", P.steps)


def prvnax():
    P = Pf()
    parts = [f"T C_ {S0}", "T e. V", "A e. T"]
    H = "( " + " /\\ ".join(parts) + " )"
    c = Ctx(P, H, parts=parts)
    c.add("sseldd", [f"T C_ {S0}", "A e. T"], f"A e. {S0}")
    c.cl("sformss", f"{S0} C_ NN0")
    c.add("sseldd", [f"{S0} C_ NN0", f"A e. {S0}"], "A e. NN0")
    na = "( FNeg ` A )"
    nna = f"( FNeg ` {na} )"
    c.app("sfnegcl", [f"A e. {S0}"], f"{na} e. {S0}")
    c.app("sfnegneg", [f"A e. {S0}"], f"{nna} = A")
    pr1 = f"{{ {na} , {nna} }}"
    pr2 = f"{{ {na} , A }}"
    c.app("lknid", [f"{na} e. {S0}"], f"{pr1} e. LKn")
    c.add("preq2d", [f"{nna} = A"], f"{pr1} = {pr2}")
    c.add("eqeltrrd", [f"{pr1} = {pr2}", f"{pr1} e. LKn"], f"{pr2} e. LKn")
    c.cl("fnegfn", "FNeg Fn NN0")
    c.app("fnsnfv", ["FNeg Fn NN0", "A e. NN0"],
          f'{{ {na} }} = ( FNeg " {{ A }} )')
    c.add("eqcomd", [f'{{ {na} }} = ( FNeg " {{ A }} )'],
          f'( FNeg " {{ A }} ) = {{ {na} }}')
    seq = '( ( FNeg " { A } ) u. { A } )'
    c.add("uneq1d", [f'( FNeg " {{ A }} ) = {{ {na} }}'],
          f"{seq} = ( {{ {na} }} u. {{ A }} )")
    dp = P.s("df-pr", [], f"|- {pr2} = ( {{ {na} }} u. {{ A }} )")
    c.add("eqtr4di", [f"{seq} = ( {{ {na} }} u. {{ A }} )", dp],
          f"{seq} = {pr2}")
    c.add("eqeltrd", [f"{seq} = {pr2}", f"{pr2} e. LKn"], f"{seq} e. LKn")
    c.add("snssd", ["A e. T"], "{ A } C_ T")
    c.cl("snfi", "{ A } e. Fin")
    c.fpw("{ A }", "T")
    body = rexat(P, c, "T", "{ A }")
    c.add("elexd", ["A e. T"], "A e. _V")
    bi, _ = prvbi(P, c, "T", "A", "V", "_V")
    c.add("mpbird", [body, bi], "T |-n A")
    return thm(
        "prvnax",
        "Every member of a set of formulas is provable from it:  the "
        "sequent of its negation and itself is the identity sequent of "
        "its negation, by ~ sfnegcl and ~ sfnegneg .",
        f"|- ( {H} -> T |-n A )", P.steps)


ALL = [
    lknab(), lknind(), lknelg(), lknclpw(), lknex(), lknss(),
    lknsf("lknsf", 0), lknsf("lknfi", 1),
    lknid(), lkntop(), lknwk(),
    lknbin("lknor", "\\/n", 0, "disjunction", "or"),
    lknbin("lknan", "/\\n", 1, "conjunction", "and"),
    lknal(), lknexn(), lkncut(), lknind2(),
    prvnrel(), prvnbr(), prvnsf(), prvnss(), prvnsn(), prvntop(), prvnax(),
]
