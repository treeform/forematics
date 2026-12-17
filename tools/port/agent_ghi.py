"""Bounded formulas ` Delta0n ` and Sigma-1 formulas ` Sigma1n ` :  both
relations are sets of pairs of a level and a semiformula of that level,
the rules of their definitions as theorems, rule induction, and the
closure of the bounded formulas under negation."""
AUTHOR = "opus"
MOD = None

PHID = (
    "A. n e. NN0 ( ( A. x e. ( STerm ` n ) A. y e. ( STerm ` n ) ( ( <. n "
    ", ( x =n y ) >. e. r /\\ <. n , ( x =/=n y ) >. e. r ) /\\ ( <. n , ( "
    "x <n y ) >. e. r /\\ <. n , ( x -.<n y ) >. e. r ) ) /\\ ( <. n , T.n "
    ">. e. r /\\ <. n , F.n >. e. r ) ) /\\ A. p A. q ( ( <. n , p >. e. r "
    "/\\ <. n , q >. e. r ) -> ( <. n , ( p /\\n q ) >. e. r /\\ <. n , ( "
    "p \\/n q ) >. e. r ) ) /\\ A. t e. ( STerm ` n ) A. p ( <. ( n + 1 ) "
    ", p >. e. r -> ( <. n , ( A.n ` ( ( ( BVar ` 0 ) -.<n ( TBSh ` t ) ) "
    "\\/n p ) ) >. e. r /\\ <. n , ( E.n ` ( ( ( BVar ` 0 ) <n ( TBSh ` t "
    ") ) /\\n p ) ) >. e. r ) ) )"
)
PHIS = (
    "A. n e. NN0 ( ( A. p ( n Delta0n p -> <. n , p >. e. r ) /\\ A. p ( "
    "<. ( n + 1 ) , p >. e. r -> <. n , ( E.n ` p ) >. e. r ) ) /\\ A. p "
    "A. q ( ( <. n , p >. e. r /\\ <. n , q >. e. r ) -> ( <. n , ( p /\\n "
    "q ) >. e. r /\\ <. n , ( p \\/n q ) >. e. r ) ) /\\ A. t e. ( STerm ` "
    "n ) A. p ( <. ( n + 1 ) , p >. e. r -> ( <. n , ( A.n ` ( ( ( BVar ` "
    "0 ) -.<n ( TBSh ` t ) ) \\/n p ) ) >. e. r /\\ <. n , ( E.n ` ( ( ( "
    "BVar ` 0 ) <n ( TBSh ` t ) ) /\\n p ) ) >. e. r ) ) )"
)
PHI = {"d": " ".join(PHID.split()), "s": " ".join(PHIS.split())}
REL = {"d": "Delta0n", "s": "Sigma1n"}
PRE = {"d": "delta0n", "s": "sigma1n"}
DF = {"d": "df-delta0n", "s": "df-sigma1n"}
K = {k: "{ r | " + v + " }" for k, v in PHI.items()}
X = "{ <. m , f >. | ( m e. NN0 /\\ f e. ( SForm ` m ) ) }"
NG = "{ <. m , f >. | ( m Delta0n f /\\ m Delta0n ( FNeg ` f ) ) }"
BOUND = ["f", "m", "n", "p", "q", "r", "t", "x", "y"]
CLASSES = ["A", "B", "N", "R", "U", "V"]
BV = "( BVar ` 0 )"


def sub(text, var, val):
    """Replaces the token ` var ` by ` val ` ."""
    return " ".join(val if w == var else w for w in text.split())


def phi(k, rr_):
    """The closure condition of the definition for the class ` rr_ ` ."""
    return sub(PHI[k], "r", rr_)


def sf(n):
    return f"( SForm ` {n} )"


def st(n):
    return f"( STerm ` {n} )"


# Parsing of the fragment of set.mm syntax used here.
RELS = {"e.", "=", "C_", "Delta0n", "Sigma1n", "<"}
CONN = {"/\\", "->", "<->", "\\/"}
NOATOM = {")", "(", ",", ">.", "}", "|", "`", "A.", "E.", "/\\", "->",
          "<->", "\\/", "e.", "="}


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


class PErr(Exception):
    pass


def need(c):
    if not c:
        raise PErr()


def pclass(t, i):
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
    if x == "(":
        j, a = pclass(t, i + 1)
        if t[j] == "`":
            k, b = pclass(t, j + 1)
            need(t[k] == ")")
            return k + 1, ("fv", t[i:k + 1], a, b)
        op = t[j]
        need(op not in NOATOM)
        k, b = pclass(t, j + 1)
        need(t[k] == ")")
        return k + 1, ("ov", t[i:k + 1], a, op, b)
    need(x not in NOATOM)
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
    rel = t[j]
    need(rel in RELS)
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


OVEQ = {"i^i": "ineq12d", "u.": "uneq12d"}
WEQ = {"/\\": "anbi12d", "->": "imbi12d", "<->": "bibi12d",
       "\\/": "orbi12d", "an3": "3anbi123d"}
REQ = {"e.": "eleq12d", "C_": "sseq12d", "=": "eqeq12d"}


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
    if k == "fv":
        assert var not in n[2][1]
        return new, P.s("fveq2d", [ceq(P, ph, n[3], var, val)[1]], stmt)
    if k == "ov":
        h = [ceq(P, ph, c, var, val)[1] for c in (n[2], n[4])]
        return new, P.s(OVEQ.get(n[3], "oveq12d"), h, stmt)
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
    if k == "rel":
        h = [ceq(P, ph, c, var, val)[1] for c in n[3:5]]
        return new, P.s(REQ.get(n[2], "breq12d"), h, stmt)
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
        c.extra = extra
        c.facts[extra] = self.P.s("simpr", [], f"|- ( {c.s} -> {extra} )")
        return c

    def has(self, rhs):
        return rhs in self.facts or (self.parent is not None
                                     and self.parent.has(rhs))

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
        n = parse(rhs)
        if n[0] == "/\\":
            refs = ["simpld", "simprd"]
        else:
            assert n[0] == "an3"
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
            assert n[0] == "ral"
            v, dom, body = n[2], txt(n[3]), n[4]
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
            c = self.P.s("spcgv", [e],
                         f"|- ( {val} e. _V -> ( {cur} -> {new} ) )")
            self.add("sylc", [f"{val} e. _V", cur, c], new)
            cur = new
        return cur

    def mem(self, k, N, A):
        """From ` N rel A ` the fact ` <. N , A >. e. rel ` ."""
        R = REL[k]
        b = self.P.s("df-br", [], f"|- ( {N} {R} {A} <-> <. {N} , {A} >. "
                     f"e. {R} )")
        return self.add("sylib", [f"{N} {R} {A}", b],
                        f"<. {N} , {A} >. e. {R}")

    def ex(self, extra_ctx, goal):
        """From the sub context ` extra_ctx ` , the implication here."""
        extra = extra_ctx.extra
        rhs = f"( {extra} -> {goal} )"
        n = self.P.s("ex", [extra_ctx.get(goal)], f"|- ( {self.s} -> {rhs} )")
        self.facts[rhs] = n
        return rhs

    def gen(self, rhs, vs):
        """Generalizes ` rhs ` over the set variables ` vs ` ."""
        q = " ".join(f"A. {v}" for v in vs)
        new = f"{q} {rhs}"
        ref = "alrimiv" if len(vs) == 1 else "alrimivv"
        n = self.P.s(ref, [self.get(rhs)], f"|- ( {self.s} -> {new} )")
        self.facts[new] = n
        return new


def rr(c, body, v, dom):
    """From ` ( ( ph /\\ v e. dom ) -> body ) ` in ` c ` , the parent fact."""
    rhs = f"A. {v} e. {dom} {body}"
    p = c.parent
    n = c.P.s("ralrimiva", [c.get(body)], f"|- ( {p.s} -> {rhs} )")
    p.facts[rhs] = n
    return rhs


def dvs(theorem):
    words = set(theorem["concl"].split())
    for _, h in theorem["hyps"]:
        words.update(h.split())
    used = set()
    for s_ in theorem["steps"]:
        used.update(s_[3].split())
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


def m(expr):
    return "` " + expr.replace("`", "``") + " `"


def thm(label, text, concl, steps, hyps=()):
    t = dict(label=label, lean=None, module=MOD, text=text,
             hyps=list(hyps), concl=concl, steps=steps)
    t["dvlines"] = dvs(t)
    return t


WHAT = {
    "d": "bounded formulas, the level zero of the arithmetical hierarchy "
         "of the Foundation library for Lean",
    "s": "Sigma-1 formulas, the level one of the arithmetical hierarchy "
         "of the Foundation library for Lean",
}


# Rule induction and the unfolding of the relations.


def ind(k):
    P = Pf()
    R = REL[k]
    H = f"( R e. V /\\ {phi(k, 'R')} )"
    _, e = eqhyp(P, PHI[k], "r", "R")
    a = P.s("elabg", [e], f"|- ( R e. V -> ( R e. {K[k]} <-> "
            f"{phi(k, 'R')} ) )")
    b = P.s("biimpar", [a], f"|- ( {H} -> R e. {K[k]} )")
    c = P.s("intss1", [], f"|- ( R e. {K[k]} -> |^| {K[k]} C_ R )")
    d = P.s("syl", [b, c], f"|- ( {H} -> |^| {K[k]} C_ R )")
    e = P.s(DF[k], [], f"|- {R} = |^| {K[k]}")
    P.s("eqsstrid", [e, d], f"|- ( {H} -> {R} C_ R )")
    return thm(
        PRE[k] + "ind",
        f"Rule induction for the {WHAT[k]}:  every set that satisfies the "
        f"closure condition of ~ {DF[k]} includes the relation.  See "
        f"~ {PRE[k]}ind2 for the form that may assume the premises in the "
        "relation and needs no set hypothesis.",
        f"|- ( {H} -> {R} C_ R )", P.steps)


def br(k):
    P = Pf()
    R = REL[k]
    pr = "<. N , A >."
    rhs = f"A. r ( {PHI[k]} -> {pr} e. r )"
    a = P.s("df-br", [], f"|- ( N {R} A <-> {pr} e. {R} )")
    e = P.s(DF[k], [], f"|- {R} = |^| {K[k]}")
    b = P.s("eleq2i", [e], f"|- ( {pr} e. {R} <-> {pr} e. |^| {K[k]} )")
    o = P.s("opex", [], f"|- {pr} e. _V")
    c = P.s("elintab", [o], f"|- ( {pr} e. |^| {K[k]} <-> {rhs} )")
    P.s("3bitri", [a, b, c], f"|- ( N {R} A <-> {rhs} )")
    return thm(
        PRE[k] + "br",
        f"Unfolding of ~ {DF[k]} :  ` N ` and ` A ` are related exactly "
        "when their pair is in every class closed under the rules.",
        f"|- ( N {R} A <-> {rhs} )", P.steps)


def ind2(k):
    P = Pf()
    R = REL[k]
    DL = f"( R i^i {R} )"
    a = P.s(PRE[k] + "ex", [], f"|- {R} e. _V")
    b = P.s("inex2", [a], f"|- {DL} e. _V")
    c = P.s(PRE[k] + "ind", [], f"|- ( ( {DL} e. _V /\\ {phi(k, DL)} ) -> "
            f"{R} C_ {DL} )")
    d = P.s("mpan", [b, c], f"|- ( {phi(k, DL)} -> {R} C_ {DL} )")
    e = P.s("inss1", [], f"|- {DL} C_ R")
    P.s("sstrdi", [d, e], f"|- ( {phi(k, DL)} -> {R} C_ R )")
    return thm(
        PRE[k] + "ind2",
        f"Rule induction for the {WHAT[k]}, in the form used in practice:  "
        "if the pairs of the relation that are in ` R ` are closed under "
        "the rules, then the relation is included in ` R ` .  The premises "
        "of each rule may be assumed in the relation.",
        f"|- ( {phi(k, DL)} -> {R} C_ R )", P.steps)


# The class of pairs of a level and a semiformula of that level.


def xss():
    P = Pf()
    L = "( T. /\\ ( m e. NN0 /\\ f e. ( SForm ` m ) ) )"
    a = P.s("simprl", [], f"|- ( {L} -> m e. NN0 )")
    b = P.s("simprr", [], f"|- ( {L} -> f e. ( SForm ` m ) )")
    s = P.s("sformss", [], "|- ( SForm ` m ) C_ NN0")
    c = P.s("sseli", [s], "|- ( f e. ( SForm ` m ) -> f e. NN0 )")
    d = P.s("syl", [b, c], f"|- ( {L} -> f e. NN0 )")
    e = P.s("opabssxpd", [a, d], f"|- ( T. -> {X} C_ ( NN0 X. NN0 ) )")
    P.s("mptru", [e], f"|- {X} C_ ( NN0 X. NN0 )")
    return thm(
        "delta0nxss",
        "The class of pairs of a level and a semiformula of that level is "
        "a class of pairs of nonnegative integers.  Used to show that "
        "~ df-delta0n and ~ df-sigma1n are sets.",
        f"|- {X} C_ ( NN0 X. NN0 )", P.steps)


def xel():
    P = Pf()
    L = f"<. N , A >. e. {X}"
    RH = "( N e. NN0 /\\ A e. ( SForm ` N ) )"
    s1 = P.s("delta0nxss", [], f"|- {X} C_ ( NN0 X. NN0 )")
    s2 = P.s("sseli", [s1], f"|- ( {L} -> <. N , A >. e. ( NN0 X. NN0 ) )")
    s3 = P.s("opelxp", [], "|- ( <. N , A >. e. ( NN0 X. NN0 ) <-> "
             "( N e. NN0 /\\ A e. NN0 ) )")
    s4 = P.s("sylib", [s2, s3], f"|- ( {L} -> ( N e. NN0 /\\ A e. NN0 ) )")
    body = "( m e. NN0 /\\ f e. ( SForm ` m ) )"
    b1, e1 = eqhyp(P, body, "m", "N")
    b2, e2 = eqhyp(P, b1, "f", "A")
    s5 = P.s("opelopabg", [e1, e2], "|- ( ( N e. NN0 /\\ A e. NN0 ) -> "
             f"( {L} <-> {RH} ) )")
    s6 = P.s("syl", [s4, s5], f"|- ( {L} -> ( {L} <-> {RH} ) )")
    s7 = P.s("ibi", [s6], f"|- ( {L} -> {RH} )")
    sf_ = P.s("sformss", [], "|- ( SForm ` N ) C_ NN0")
    s8 = P.s("sseli", [sf_], "|- ( A e. ( SForm ` N ) -> A e. NN0 )")
    s9 = P.s("anim2i", [s8], f"|- ( {RH} -> ( N e. NN0 /\\ A e. NN0 ) )")
    s10 = P.s("syl", [s9, s5], f"|- ( {RH} -> ( {L} <-> {RH} ) )")
    s11 = P.s("ibir", [s10], f"|- ( {RH} -> {L} )")
    P.s("impbii", [s7, s11], f"|- ( {L} <-> {RH} )")
    return thm(
        "delta0nxel",
        "Membership in the class of pairs of a level and a semiformula of "
        "that level.",
        f"|- ( {L} <-> {RH} )", P.steps)


def xin(c, N, A):
    """From ` N e. NN0 ` and ` A e. ( SForm ` N ) ` , the pair is in X."""
    conj = f"( {N} e. NN0 /\\ {A} e. {sf(N)} )"
    c.add("jca", [f"{N} e. NN0", f"{A} e. {sf(N)}"], conj)
    e = c.P.s("delta0nxel", [], f"|- ( <. {N} , {A} >. e. {X} <-> {conj} )")
    return c.add("sylibr", [conj, e], f"<. {N} , {A} >. e. {X}")


def nn0(c, A, N):
    """From ` A e. ( SForm ` N ) ` , ` A e. NN0 ` ."""
    if not c.has(f"{A} e. NN0"):
        c.cl("sformss", f"{sf(N)} C_ NN0")
        c.add("sseldd", [f"{sf(N)} C_ NN0", f"{A} e. {sf(N)}"],
              f"{A} e. NN0")


def xout(c, N, A):
    conj = f"( {N} e. NN0 /\\ {A} e. {sf(N)} )"
    e = c.P.s("delta0nxel", [], f"|- ( <. {N} , {A} >. e. {X} <-> {conj} )")
    c.add("sylib", [f"<. {N} , {A} >. e. {X}", e], conj)
    c.split(conj)
    nn0(c, A, N)


def form(c, lab, parts, x, lvl, facts):
    """Proves ` x e. ( SForm ` lvl ) ` by the characterization ` lab ` ."""
    if len(facts) == 1:
        rhs = facts[0]
    else:
        rhs = f"( {facts[0]} /\\ {facts[1]} )"
        c.add("jca", facts, rhs)
    bi = f"( {x} e. {sf(lvl)} <-> {rhs} )"
    c.app(lab, parts, bi)
    c.add("mpbird", [rhs, bi], f"{x} e. {sf(lvl)}")
    nn0(c, x, lvl)
    return f"{x} e. {sf(lvl)}"


def guard(c, t):
    """Facts on ` ( BVar ` 0 ) ` and ` ( TBSh ` t ) ` at level n + 1."""
    n1 = "( n + 1 )"
    u = f"( TBSh ` {t} )"
    if not c.has(f"{n1} e. NN0"):
        c.app("peano2nn0", ["n e. NN0"], f"{n1} e. NN0")
    c.cl("0nn0", "0 e. NN0")
    c.app("nn0p1gt0", ["n e. NN0"], f"0 < {n1}")
    bi = f"( {BV} e. {st(n1)} <-> 0 < {n1} )"
    c.app("stermbvar", [f"{n1} e. NN0", "0 e. NN0"], bi)
    c.add("mpbird", [f"0 < {n1}", bi], f"{BV} e. {st(n1)}")
    c.app("stermoptbshcl", [f"{t} e. {st('n')}"], f"{u} e. {st(n1)}")
    c.app("stermelnn0", [f"{BV} e. {st(n1)}"], f"{BV} e. NN0")
    c.app("stermelnn0", [f"{u} e. {st(n1)}"], f"{u} e. NN0")
    return u


def closure(P, k, G, cb):
    """Proves the closure condition of ` k ` for ` G ` with callbacks."""
    ph = phi(k, G)
    tree = parse(ph)
    body = tree[4]
    C1, C2, C3 = body[2:]
    c0 = Ctx(P, "n e. NN0", parts=["n e. NN0"])
    if k == "d":
        atoms, consts = C1[2], C1[3]
        cx = c0.sub(f"x e. {st('n')}")
        cy = cx.sub(f"y e. {st('n')}")
        inner = atoms[4][4]
        for half in inner[2:]:
            for leaf in half[2:]:
                cb["atom"](cy, txt(leaf))
            cy.add("jca", [txt(x) for x in half[2:]], txt(half))
        cy.add("jca", [txt(x) for x in inner[2:]], txt(inner))
        b = rr(cy, txt(inner), "y", st("n"))
        rr(cx, b, "x", st("n"))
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
    # Conjunction and disjunction.
    imp = C2[3][3]
    cb2 = c0.sub(txt(imp[2]))
    cb2.split(txt(imp[2]))
    cb["bin"](cb2, [txt(x) for x in imp[3][2:]])
    cb2.add("jca", [txt(x) for x in imp[3][2:]], txt(imp[3]))
    c0.ex(cb2, txt(imp[3]))
    c0.gen(txt(imp), ["p", "q"])
    # The bounded quantifiers.
    ct = c0.sub(f"t e. {st('n')}")
    imp = C3[4][3]
    cq = ct.sub(txt(imp[2]))
    cb["bq"](cq, [txt(x) for x in imp[3][2:]])
    cq.add("jca", [txt(x) for x in imp[3][2:]], txt(imp[3]))
    ct.ex(cq, txt(imp[3]))
    a = ct.gen(txt(imp), ["p"])
    rr(ct, a, "t", st("n"))
    c0.add("3jca", [txt(x) for x in (C1, C2, C3)], txt(body))
    P.s("rgen", [c0.get(txt(body))], f"|- {ph}")
    return ph


ATOMS = [("=n", "sformeq", "fnegeq", "=/=n", "delta0neq"),
         ("=/=n", "sformne", "fnegne", "=n", "delta0nne"),
         ("<n", "sformlt", "fneglt", "-.<n", "delta0nlt"),
         ("-.<n", "sformnlt", "fnegnlt", "<n", "delta0nnlt")]


def opof(leaf):
    """The operation of a leaf ` <. n , ( x op y ) >. e. G ` ."""
    return leaf.split()[5]


def xcbs():
    """Callbacks proving the closure condition for X."""
    def atom(c, leaf):
        op = opof(leaf)
        lab = [a[1] for a in ATOMS if a[0] == op][0]
        for v in "xy":
            if not c.has(f"{v} e. NN0"):
                c.app("stermelnn0", [f"{v} e. {st('n')}"], f"{v} e. NN0")
        form(c, lab, ["n e. NN0", "x e. NN0", "y e. NN0"], f"( x {op} y )",
             "n", [f"x e. {st('n')}", f"y e. {st('n')}"])
        xin(c, "n", f"( x {op} y )")

    def const(c, leaf):
        f = leaf.split()[3]
        lab = "sformtop" if f == "T.n" else "sformbot"
        c.app(lab, ["n e. NN0"], f"{f} e. {sf('n')}")
        xin(c, "n", f)

    def bin_(c, leaves):
        xout(c, "n", "p")
        xout(c, "n", "q")
        for op, lab in (("/\\n", "sforman"), ("\\/n", "sformor")):
            f = f"( p {op} q )"
            form(c, lab, ["n e. NN0", "p e. NN0", "q e. NN0"], f, "n",
                 [f"p e. {sf('n')}", f"q e. {sf('n')}"])
            xin(c, "n", f)

    def bq(c, leaves):
        n1 = "( n + 1 )"
        xout(c, n1, "p")
        u = guard(c, "t")
        for op, op2, l1, l2, l3 in (
                ("-.<n", "\\/n", "sformnlt", "sformor", "sformaln"),
                ("<n", "/\\n", "sformlt", "sforman", "sformexn")):
            g = f"( {BV} {op} {u} )"
            form(c, l1, [f"{n1} e. NN0", f"{BV} e. NN0", f"{u} e. NN0"], g,
                 n1, [f"{BV} e. {st(n1)}", f"{u} e. {st(n1)}"])
            f = f"( {g} {op2} p )"
            form(c, l2, [f"{n1} e. NN0", f"{g} e. NN0", "p e. NN0"], f, n1,
                 [f"{g} e. {sf(n1)}", f"p e. {sf(n1)}"])
            q = "A.n" if l3 == "sformaln" else "E.n"
            h = f"( {q} ` {f} )"
            form(c, l3, ["n e. NN0", f"{f} e. NN0"], h, "n",
                 [f"{f} e. {sf(n1)}"])
            xin(c, "n", h)

    def s1(c, goal):
        conj = f"( n e. NN0 /\\ p e. {sf('n')} )"
        c.app("delta0nsf", ["n Delta0n p"], conj)
        e = c.P.s("delta0nxel", [], f"|- ( <. n , p >. e. {X} <-> {conj} )")
        c.add("sylibr", [conj, e], goal)

    def s2(c, goal):
        xout(c, "( n + 1 )", "p")
        form(c, "sformexn", ["n e. NN0", "p e. NN0"], "( E.n ` p )", "n",
             [f"p e. {sf('( n + 1 )')}"])
        xin(c, "n", "( E.n ` p )")

    return dict(atom=atom, const=const, bin=bin_, bq=bq, s1=s1, s2=s2)


def xcl(k):
    P = Pf()
    ph = closure(P, k, X, xcbs())
    return thm(
        PRE[k] + "xcl",
        "The class of pairs of a level and a semiformula of that level "
        f"satisfies the closure condition of ~ {DF[k]} .",
        f"|- {ph}", P.steps)


def ss(k):
    P = Pf()
    R = REL[k]
    a = P.s("delta0nxss", [], f"|- {X} C_ ( NN0 X. NN0 )")
    n = P.s("nn0ex", [], "|- NN0 e. _V")
    b = P.s("xpex", [n, n], "|- ( NN0 X. NN0 ) e. _V")
    c = P.s("ssexi", [b, a], f"|- {X} e. _V")
    d = P.s(PRE[k] + "xcl", [], f"|- {phi(k, X)}")
    e = P.s(PRE[k] + "ind", [], f"|- ( ( {X} e. _V /\\ {phi(k, X)} ) -> "
            f"{R} C_ {X} )")
    P.s("mp2an", [c, d, e], f"|- {R} C_ {X}")
    return thm(
        PRE[k] + "ss",
        f"Every pair in the relation of {WHAT[k]} is a level with a "
        "semiformula of that level.",
        f"|- {R} C_ {X}", P.steps)


def ex_(k):
    P = Pf()
    R = REL[k]
    a = P.s("delta0nxss", [], f"|- {X} C_ ( NN0 X. NN0 )")
    n = P.s("nn0ex", [], "|- NN0 e. _V")
    b = P.s("xpex", [n, n], "|- ( NN0 X. NN0 ) e. _V")
    c = P.s("ssexi", [b, a], f"|- {X} e. _V")
    d = P.s(PRE[k] + "ss", [], f"|- {R} C_ {X}")
    P.s("ssexi", [c, d], f"|- {R} e. _V")
    return thm(PRE[k] + "ex", f"The relation of {WHAT[k]} is a set.",
               f"|- {R} e. _V", P.steps)


def rel(k):
    P = Pf()
    R = REL[k]
    d = P.s(PRE[k] + "ss", [], f"|- {R} C_ {X}")
    q = P.s("eqid", [], f"|- {X} = {X}")
    a = P.s("relopabiv", [q], f"|- Rel {X}")
    b = P.s("relss", [], f"|- ( {R} C_ {X} -> ( Rel {X} -> Rel {R} ) )")
    P.s("mp2", [d, a, b], f"|- Rel {R}")
    return thm(PRE[k] + "rel", f"The class of {WHAT[k]} is a relation.",
               f"|- Rel {R}", P.steps)


def sfth(k):
    P = Pf()
    R = REL[k]
    RH = "( N e. NN0 /\\ A e. ( SForm ` N ) )"
    a = P.s("df-br", [], f"|- ( N {R} A <-> <. N , A >. e. {R} )")
    d = P.s(PRE[k] + "ss", [], f"|- {R} C_ {X}")
    b = P.s("sseli", [d], f"|- ( <. N , A >. e. {R} -> <. N , A >. e. {X} )")
    c = P.s("sylbi", [a, b], f"|- ( N {R} A -> <. N , A >. e. {X} )")
    e = P.s("delta0nxel", [], f"|- ( <. N , A >. e. {X} <-> {RH} )")
    P.s("sylib", [c, e], f"|- ( N {R} A -> {RH} )")
    return thm(
        PRE[k] + "sf",
        f"The relation of {WHAT[k]} relates a nonnegative integer ` N ` "
        "only to semiformulas of level ` N ` .",
        f"|- ( N {R} A -> {RH} )", P.steps)


# The rules.


def rule(label, text, k, parts, N, C, pre, get):
    """A rule of the definition ` k ` , as a closed theorem."""
    P = Pf()
    R = REL[k]
    H = parts[0] if len(parts) == 1 else "( " + " /\\ ".join(parts) + " )"
    c = Ctx(P, H, parts=parts)
    mems = pre(c) or []
    goal = f"{N} {R} {C}"
    rhs = f"A. r ( {PHI[k]} -> <. {N} , {C} >. e. r )"
    bi = f"( {goal} <-> {rhs} )"
    c.cl(PRE[k] + "br", bi)
    c2 = c.sub(PHI[k])
    ab = P.s("abid", [], f"|- ( r e. {K[k]} <-> {PHI[k]} )")
    c2.add("sylibr", [PHI[k], ab], f"r e. {K[k]}")
    c2.app("intss1", [f"r e. {K[k]}"], f"|^| {K[k]} C_ r")
    dl = P.s(DF[k], [], f"|- {R} = |^| {K[k]}")
    c2.add("eqsstrid", [dl, f"|^| {K[k]} C_ r"], f"{R} C_ r")
    for mm in mems:
        c2.add("sseldd", [f"{R} C_ r", mm], mm[:-len(R)] + "r")
    body = c2.inst(PHI[k], [N])
    get(c2, body)
    goal2 = f"<. {N} , {C} >. e. r"
    x = P.s("ex", [c2.get(goal2)], f"|- ( {H} -> ( {PHI[k]} -> {goal2} ) )")
    y = P.s("alrimiv", [x], f"|- ( {H} -> {rhs} )")
    c.facts[rhs] = y
    c.add("mpbird", [rhs, bi], goal)
    return thm(label, text, f"|- ( {H} -> {goal} )", P.steps)


def setof(c, k, N, A):
    """` A e. _V ` from ` N rel A ` ."""
    R = REL[k]
    r = c.P.s(PRE[k] + "rel", [], f"|- Rel {R}")
    c.app("brrelex2i", [f"{N} {R} {A}"], f"{A} e. _V", hyps=[r])


def lvl(c, k, N, A):
    """` N e. NN0 ` from ` N rel A ` ."""
    conj = f"( {N} e. NN0 /\\ {A} e. {sf(N)} )"
    c.app(PRE[k] + "sf", [f"{N} {REL[k]} {A}"], conj)
    c.split(conj)


def atomrule(i):
    op, _, _, _, label = ATOMS[i]
    C = f"( A {op} B )"

    def pre(c):
        c.app("stermdm", [f"A e. {st('N')}"], "N e. NN0")

    def get(c, body):
        C1 = c.part(body, 0)
        f = c.inst(c.part(C1, 0), ["A", "B"])
        c.part(c.part(f, i // 2), i % 2)
    words = ["equality", "inequality", "less than", "not less than"][i]
    return rule(label, f"An atomic formula ( {words} ) of two semiterms of "
                "level ` N ` is a bounded formula of level ` N ` .", "d",
                [f"A e. {st('N')}", f"B e. {st('N')}"], "N", C, pre, get)


def construle(j):
    f = ["T.n", "F.n"][j]

    def get(c, body):
        C1 = c.part(body, 0)
        c.part(c.part(C1, 1), j)
    word = ["true", "false"][j]
    return rule(["delta0ntop", "delta0nbot"][j],
                f"The {word} formula is a bounded formula of every level.",
                "d", ["N e. NN0"], "N", f, lambda c: None, get)


def binrule(k, j):
    op = ["/\\n", "\\/n"][j]
    R = REL[k]

    def pre(c):
        lvl(c, k, "N", "A")
        setof(c, k, "N", "A")
        setof(c, k, "N", "B")
        c.mem(k, "N", "A")
        c.mem(k, "N", "B")
        return ["<. N , A >. e. " + R, "<. N , B >. e. " + R]

    def get(c, body):
        f = c.instal(c.part(body, 1), ["A", "B"])
        n = parse(f)
        c.add("jca", [txt(x) for x in n[2][2:]], txt(n[2]))
        c.add("mpd", [txt(n[2]), f], txt(n[3]))
        c.part(txt(n[3]), j)
    word = ["conjunction", "disjunction"][j]
    return rule(PRE[k] + ["an", "or"][j],
                f"The {word} of two {WHAT[k].split(',')[0]} of level ` N ` "
                "is one.", k, [f"N {R} A", f"N {R} B"], "N",
                f"( A {op} B )", pre, get)


def bqrule(k, j):
    R = REL[k]
    u = "( TBSh ` U )"
    C = [f"( A.n ` ( ( {BV} -.<n {u} ) \\/n A ) )",
         f"( E.n ` ( ( {BV} <n {u} ) /\\n A ) )"][j]

    def pre(c):
        c.app("stermdm", [f"U e. {st('N')}"], "N e. NN0")
        setof(c, k, "( N + 1 )", "A")
        c.mem(k, "( N + 1 )", "A")
        return [f"<. ( N + 1 ) , A >. e. {R}"]

    def get(c, body):
        f = c.inst(c.part(body, 2), ["U"])
        f = c.instal(f, ["A"])
        n = parse(f)
        c.add("mpd", [txt(n[2]), f], txt(n[3]))
        c.part(txt(n[3]), j)
    word = [
        "for all ` x ` less than ` U ` ,", "there is ` x ` less than ` U ` "
        "such that"][j]
    return rule(PRE[k] + ["bal", "bex"][j],
                f"The bounded quantifier rule:  if ` A ` is one of the "
                f"{WHAT[k].split(',')[0]} of level ` N + 1 ` , then \"{word} "
                f"` A ` \" is one of level ` N ` , where the semiterm ` U ` "
                "of level ` N ` is moved under the quantifier by ~ df-tbsh .",
                k, [f"U e. {st('N')}", f"( N + 1 ) {R} A"], "N", C, pre, get)


def s1d0():
    def pre(c):
        lvl(c, "d", "N", "A")
        setof(c, "d", "N", "A")

    def get(c, body):
        C1 = c.part(body, 0)
        f = c.instal(c.part(C1, 0), ["A"])
        n = parse(f)
        c.add("mpd", [txt(n[2]), f], txt(n[3]))
    return rule("sigma1nd0", "Every bounded formula is a Sigma-1 formula.",
                "s", ["N Delta0n A"], "N", "A", pre, get)


def s1exn():
    def pre(c):
        setof(c, "s", "( N + 1 )", "A")
        c.mem("s", "( N + 1 )", "A")
        return ["<. ( N + 1 ) , A >. e. Sigma1n"]

    def get(c, body):
        C1 = c.part(body, 0)
        f = c.instal(c.part(C1, 1), ["A"])
        n = parse(f)
        c.add("mpd", [txt(n[2]), f], txt(n[3]))
    return rule("sigma1nexn",
                "The Sigma-1 formulas are closed under the unbounded "
                "existential quantifier.  The hypothesis ` N e. NN0 ` is "
                "needed because ` N + 1 ` may be a nonnegative integer "
                "when ` N ` is not.", "s",
                ["N e. NN0", "( N + 1 ) Sigma1n A"], "N", "( E.n ` A )",
                pre, get)


# Bounded formulas are closed under negation.


def neglem1():
    P = Pf()
    B = "( m Delta0n f /\\ m Delta0n ( FNeg ` f ) )"
    a = P.s("simpl", [], f"|- ( {B} -> m Delta0n f )")
    o = "{ <. m , f >. | m Delta0n f }"
    b = P.s("ssopab2i", [a], f"|- {NG} C_ {o}")
    c = P.s("opabss", [], f"|- {o} C_ Delta0n")
    P.s("sstri", [b, c], f"|- {NG} C_ Delta0n")
    return thm(
        "delta0nneglem1",
        "Lemma for ~ delta0nneg :  the bounded formulas whose negation is "
        "bounded form a subclass of ~ df-delta0n .",
        f"|- {NG} C_ Delta0n", P.steps)


def neglem2():
    P = Pf()
    L = f"<. N , A >. e. {NG}"
    RH = "( N Delta0n A /\\ N Delta0n ( FNeg ` A ) )"
    body = "( m Delta0n f /\\ m Delta0n ( FNeg ` f ) )"
    b1, e1 = eqhyp(P, body, "m", "N")
    b2, e2 = eqhyp(P, b1, "f", "A")
    VV = "( N e. _V /\\ A e. _V )"
    s5 = P.s("opelopabg", [e1, e2], f"|- ( {VV} -> ( {L} <-> {RH} ) )")
    r = P.s("delta0nrel", [], "|- Rel Delta0n")
    x = P.s("brrelex12i", [r], f"|- ( N Delta0n A -> {VV} )")
    s1 = P.s("delta0nneglem1", [], f"|- {NG} C_ Delta0n")
    s2 = P.s("sseli", [s1], f"|- ( {L} -> <. N , A >. e. Delta0n )")
    s3 = P.s("df-br", [], "|- ( N Delta0n A <-> <. N , A >. e. Delta0n )")
    s4 = P.s("sylibr", [s2, s3], f"|- ( {L} -> N Delta0n A )")
    s6 = P.s("syl", [s4, x], f"|- ( {L} -> {VV} )")
    s7 = P.s("syl", [s6, s5], f"|- ( {L} -> ( {L} <-> {RH} ) )")
    s8 = P.s("ibi", [s7], f"|- ( {L} -> {RH} )")
    s9 = P.s("simpl", [], f"|- ( {RH} -> N Delta0n A )")
    s10 = P.s("syl", [s9, x], f"|- ( {RH} -> {VV} )")
    s11 = P.s("syl", [s10, s5], f"|- ( {RH} -> ( {L} <-> {RH} ) )")
    s12 = P.s("ibir", [s11], f"|- ( {RH} -> {L} )")
    P.s("impbii", [s8, s12], f"|- ( {L} <-> {RH} )")
    return thm(
        "delta0nneglem2",
        "Lemma for ~ delta0nneg :  membership in the class of bounded "
        "formulas whose negation is bounded.",
        f"|- ( {L} <-> {RH} )", P.steps)


def nin(c, N, C):
    conj = f"( {N} Delta0n {C} /\\ {N} Delta0n ( FNeg ` {C} ) )"
    c.add("jca", [f"{N} Delta0n {C}", f"{N} Delta0n ( FNeg ` {C} )"], conj)
    e = c.P.s("delta0nneglem2", [],
              f"|- ( <. {N} , {C} >. e. {NG} <-> {conj} )")
    return c.add("sylibr", [conj, e], f"<. {N} , {C} >. e. {NG}")


def nout(c, N, A):
    conj = f"( {N} Delta0n {A} /\\ {N} Delta0n ( FNeg ` {A} ) )"
    e = c.P.s("delta0nneglem2", [],
              f"|- ( <. {N} , {A} >. e. {NG} <-> {conj} )")
    c.add("sylib", [f"<. {N} , {A} >. e. {NG}", e], conj)
    c.split(conj)
    lvl(c, "d", N, A)
    nn0(c, A, N)


def negby(c, N, C, C2, eq):
    """From ` N Delta0n C2 ` and ` eq ` : ` ( FNeg ` C ) = C2 ` ."""
    bi = f"( {N} Delta0n ( FNeg ` {C} ) <-> {N} Delta0n {C2} )"
    c.add("breq2d", [eq], bi)
    c.add("mpbird", [f"{N} Delta0n {C2}", bi], f"{N} Delta0n ( FNeg ` {C} )")


def ncbs():
    def atom(c, leaf):
        op = opof(leaf)
        _, _, fl, op2, lab = [a for a in ATOMS if a[0] == op][0]
        lab2 = [a[4] for a in ATOMS if a[0] == op2][0]
        terms = [f"x e. {st('n')}", f"y e. {st('n')}"]
        for v in "xy":
            if not c.has(f"{v} e. NN0"):
                c.app("stermelnn0", [f"{v} e. {st('n')}"], f"{v} e. NN0")
        C, C2 = f"( x {op} y )", f"( x {op2} y )"
        c.app(lab, terms, f"n Delta0n {C}")
        c.app(lab2, terms, f"n Delta0n {C2}")
        eq = f"( FNeg ` {C} ) = {C2}"
        c.app(fl, ["x e. NN0", "y e. NN0"], eq)
        negby(c, "n", C, C2, eq)
        nin(c, "n", C)

    def const(c, leaf):
        f = leaf.split()[3]
        g = "F.n" if f == "T.n" else "T.n"
        for h in (f, g):
            lab = "delta0nbot" if h == "F.n" else "delta0ntop"
            if not c.has(f"n Delta0n {h}"):
                c.app(lab, ["n e. NN0"], f"n Delta0n {h}")
        eq = f"( FNeg ` {f} ) = {g}"
        c.cl("fnegtop" if f == "T.n" else "fnegbot", eq)
        negby(c, "n", f, g, eq)
        nin(c, "n", f)

    def bin_(c, leaves):
        nout(c, "n", "p")
        nout(c, "n", "q")
        np_, nq = "( FNeg ` p )", "( FNeg ` q )"
        for op, op2, lab, lab2, fl in (
                ("/\\n", "\\/n", "delta0nan", "delta0nor", "fnegan"),
                ("\\/n", "/\\n", "delta0nor", "delta0nan", "fnegor")):
            C, C2 = f"( p {op} q )", f"( {np_} {op2} {nq} )"
            c.app(lab, ["n Delta0n p", "n Delta0n q"], f"n Delta0n {C}")
            c.app(lab2, [f"n Delta0n {np_}", f"n Delta0n {nq}"],
                  f"n Delta0n {C2}")
            eq = f"( FNeg ` {C} ) = {C2}"
            c.app(fl, ["p e. NN0", "q e. NN0"], eq)
            negby(c, "n", C, C2, eq)
            nin(c, "n", C)

    def bq(c, leaves):
        n1 = "( n + 1 )"
        nout(c, n1, "p")
        u = guard(c, "t")
        np_ = "( FNeg ` p )"
        tt = f"t e. {st('n')}"
        for op, nop, op2, nop2, q, nq, l1, l2, fq, fb, fa in (
                ("-.<n", "<n", "\\/n", "/\\n", "A.n", "E.n", "sformnlt",
                 "sformor", "fnegal", "fnegor", "fnegnlt"),
                ("<n", "-.<n", "/\\n", "\\/n", "E.n", "A.n", "sformlt",
                 "sforman", "fnegex", "fnegan", "fneglt")):
            g = f"( {BV} {op} {u} )"
            form(c, l1, [f"{n1} e. NN0", f"{BV} e. NN0", f"{u} e. NN0"], g,
                 n1, [f"{BV} e. {st(n1)}", f"{u} e. {st(n1)}"])
            f = f"( {g} {op2} p )"
            form(c, l2, [f"{n1} e. NN0", f"{g} e. NN0", "p e. NN0"], f, n1,
                 [f"{g} e. {sf(n1)}", f"p e. {sf(n1)}"])
            C = f"( {q} ` {f} )"
            lab = "delta0nbal" if q == "A.n" else "delta0nbex"
            nlab = "delta0nbex" if q == "A.n" else "delta0nbal"
            c.app(lab, [tt, f"{n1} Delta0n p"], f"n Delta0n {C}")
            g2 = f"( {BV} {nop} {u} )"
            f2 = f"( {g2} {nop2} {np_} )"
            C2 = f"( {nq} ` {f2} )"
            c.app(nlab, [tt, f"{n1} Delta0n {np_}"], f"n Delta0n {C2}")
            e1 = f"( FNeg ` {C} ) = ( {nq} ` ( FNeg ` {f} ) )"
            c.app(fq, [f"{f} e. NN0"], e1)
            e2 = f"( FNeg ` {f} ) = ( ( FNeg ` {g} ) {nop2} {np_} )"
            c.app(fb, [f"{g} e. NN0", "p e. NN0"], e2)
            e3 = f"( FNeg ` {g} ) = {g2}"
            c.app(fa, [f"{BV} e. NN0", f"{u} e. NN0"], e3)
            e4 = f"( ( FNeg ` {g} ) {nop2} {np_} ) = {f2}"
            c.add("oveq1d", [e3], e4)
            e5 = f"( FNeg ` {f} ) = {f2}"
            c.add("eqtrd", [e2, e4], e5)
            e6 = f"( {nq} ` ( FNeg ` {f} ) ) = {C2}"
            c.add("fveq2d", [e5], e6)
            eq = f"( FNeg ` {C} ) = {C2}"
            c.add("eqtrd", [e1, e6], eq)
            negby(c, "n", C, C2, eq)
            nin(c, "n", C)

    return dict(atom=atom, const=const, bin=bin_, bq=bq)


def neglem3():
    P = Pf()
    ph = closure(P, "d", NG, ncbs())
    return thm(
        "delta0nneglem3",
        "Lemma for ~ delta0nneg :  the bounded formulas whose negation is "
        "bounded satisfy the closure condition of ~ df-delta0n , because "
        "negation exchanges the atoms, the constants, conjunction and "
        "disjunction, and the two bounded quantifiers.",
        f"|- {ph}", P.steps)


def neg():
    P = Pf()
    a = P.s("delta0nex", [], "|- Delta0n e. _V")
    b = P.s("delta0nneglem1", [], f"|- {NG} C_ Delta0n")
    c = P.s("ssexi", [a, b], f"|- {NG} e. _V")
    d = P.s("delta0nneglem3", [], f"|- {phi('d', NG)}")
    e = P.s("delta0nind", [], f"|- ( ( {NG} e. _V /\\ {phi('d', NG)} ) -> "
            f"Delta0n C_ {NG} )")
    f = P.s("mp2an", [c, d, e], f"|- Delta0n C_ {NG}")
    g = P.s("df-br", [], "|- ( N Delta0n A <-> <. N , A >. e. Delta0n )")
    h = P.s("sseli", [f], f"|- ( <. N , A >. e. Delta0n -> <. N , A >. e. "
            f"{NG} )")
    i = P.s("sylbi", [g, h], f"|- ( N Delta0n A -> <. N , A >. e. {NG} )")
    RH = "( N Delta0n A /\\ N Delta0n ( FNeg ` A ) )"
    j = P.s("delta0nneglem2", [], f"|- ( <. N , A >. e. {NG} <-> {RH} )")
    k = P.s("sylib", [i, j], f"|- ( N Delta0n A -> {RH} )")
    P.s("simprd", [k], "|- ( N Delta0n A -> N Delta0n ( FNeg ` A ) )")
    return thm(
        "delta0nneg",
        "The bounded formulas are closed under negation ~ df-fneg :  the "
        "negation of \"for all ` x ` less than ` t ` , ` P ` \" is \"there "
        "is ` x ` less than ` t ` with the negation of ` P ` \".",
        "|- ( N Delta0n A -> N Delta0n ( FNeg ` A ) )", P.steps)


ALL = [
    ind("d"), br("d"), xss(), xel(), xcl("d"), ss("d"), ex_("d"), rel("d"),
    sfth("d"),
    atomrule(0), atomrule(1), atomrule(2), atomrule(3),
    construle(0), construle(1),
    binrule("d", 0), binrule("d", 1), bqrule("d", 0), bqrule("d", 1),
    ind2("d"),
    ind("s"), br("s"), xcl("s"), ss("s"), ex_("s"), rel("s"), sfth("s"),
    s1d0(), s1exn(),
    binrule("s", 0), binrule("s", 1), bqrule("s", 0), bqrule("s", 1),
    ind2("s"),
    neglem1(), neglem2(), neglem3(), neg(),
]
