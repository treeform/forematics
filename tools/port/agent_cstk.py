"""Stack programs ~ df-stkrec : loop rules, a library of stack programs and
the simulation of partial recursive functions on the top of the stack."""
AUTHOR = "opus"


def norm(s):
    """Normalizes spacing and writes conjunctions."""
    return " ".join(s.replace("&", "/\\").split())


WFFV = {"ph", "ps", "ch", "th", "ta", "et", "ze", "si", "rh", "mu", "la",
        "ka"}


def fvars(text):
    """Variable tokens of a formula string."""
    out = set()
    for t in text.split():
        if (len(t) == 1 and t.isalpha()) or t in WFFV:
            out.add(t)
    return out


def T(label, text, concl, steps, dv=(), hyps=(), free=(), cdv=False):
    """Packs one theorem, adding ` |- ` to formulas.  Dummy set variables
    (in steps but not in the statement) get distinct variable conditions
    with every other variable."""
    out = []
    for st in steps:
        if len(st) > 3 and st[3] is not None:
            out.append((st[0], st[1], st[2], "|- " + norm(st[3])))
        else:
            out.append(tuple(st[:3]))
    sv = fvars(norm(concl))
    for _, h in hyps:
        sv |= fvars(norm(h))
    stv = set()
    for st in out:
        if len(st) > 3:
            stv |= fvars(st[3])
    dummies = sorted(set(v for v in stv - sv if v.islower() and len(v) == 1)
                     | set(free))
    dv = list(dv)
    if "{ <. x , y >. | ( x e. NN0 /\\ ( NC1st ` x ) e. dom" in norm(concl) + \
            " ".join(h for _, h in hyps):
        dv.append("$d x y $.")
        for v in sorted(sv - {"x", "y"}):
            dv.append(f"$d x y {v} $.")
    if "( e e. dom G |->" in norm(concl) + " ".join(h for _, h in hyps):
        for v in sorted(sv - {"e"}):
            dv.append(f"$d e {v} $.")
    if cdv:
        for v in sorted(sv):
            if v.isupper():
                dv.append(f"$d c {v} $.")
    if dummies:
        others = sorted((stv | sv) - set(dummies))
        if len(dummies) > 1:
            dv.append("$d " + " ".join(dummies) + " $.")
        for o in others:
            dv.append("$d " + " ".join(dummies) + f" {o} $.")
    return dict(
        label=label, lean=None, text=text,
        hyps=[(n, "|- " + norm(h)) for n, h in hyps],
        concl="|- " + norm(concl), steps=out, dvlines=dv,
    )


# ---------------------------------------------------------------------------
# Terms and formulas as trees.  A node is a token, a list (a parenthesized
# group) or a pair ( "if" , group ).

CONN = ("/\\", "\\/", "->", "<->")
CLSOP = {"|`": "reseq", "o.": "coeq", "X.": "xpeq", "i^i": "ineq",
         "u.": "uneq", "\\": "difeq", "\"": "imaeq"}


PREFIX = ("if", "dom", "ran", "~P", "U.", "|^|", "`'")


def parse(s):
    t = norm(s).split()
    pos = 0

    def item():
        nonlocal pos
        if t[pos] == "(":
            pos += 1
            out = []
            while t[pos] != ")":
                out.append(item())
            pos += 1
            return out
        if t[pos] == "{":
            pos += 1
            out = []
            while t[pos] != "}":
                out.append(item())
            pos += 1
            return ("brace", out)
        if t[pos] == "seq":
            pos += 1
            m = item()
            return ("seq", m, item())
        if t[pos] in PREFIX and pos + 1 < len(t):
            pos += 1
            return ("pre", t[pos - 1], item())
        pos += 1
        return t[pos - 1]

    out = []
    while pos < len(t):
        out.append(item())
    return out[0] if len(out) == 1 else ("seq", out)


def rend(n):
    if isinstance(n, str):
        return n
    if isinstance(n, tuple):
        if n[0] == "pre":
            return n[1] + " " + rend(n[2])
        if n[0] == "brace":
            return "{ " + " ".join(rend(i) for i in n[1]) + " }"
        if n[0] == "seq":
            return "seq " + rend(n[1]) + " " + rend(n[2])
        return " ".join(rend(i) for i in n[1])
    return "( " + " ".join(rend(i) for i in n) + " )"


def rends(items):
    return " ".join(rend(i) for i in items)


def has(n, var):
    if n == var:
        return True
    if isinstance(n, str):
        return False
    if isinstance(n, tuple):
        return has(n[-1], var)
    return any(has(i, var) for i in n)


def splitc(items):
    """Splits a list of items at its top level connective."""
    for c in CONN:
        if c in [i for i in items if isinstance(i, str)]:
            parts, cur = [], []
            for i in items:
                if i == c:
                    parts.append(cur)
                    cur = []
                else:
                    cur.append(i)
            parts.append(cur)
            return c, parts
    return None, None


class Pf:
    """Collects proof steps with fresh names."""

    def __init__(self, prefix="s"):
        self.steps = []
        self.n = 0
        self.prefix = prefix

    def s(self, ref, hyps="", f=None, name=None):
        if name is None:
            name = f"{self.prefix}{self.n}"
            self.n += 1
        if isinstance(hyps, (list, tuple)):
            hyps = " ".join(hyps)
        self.steps.append((name, ref, hyps, f))
        return name

    def last(self, name="qed"):
        """Renames the last step."""
        st = list(self.steps[-1])
        old = st[0]
        st[0] = name
        self.steps[-1] = tuple(st)
        # Rename references (none can refer to the last step).
        return old


def wb(ctx, a, b):
    return f"( {ctx} -> ( {a} <-> {b} ) )"


def we(ctx, a, b):
    return f"( {ctx} -> {a} = {b} )"


def esub(pf, ctx, hyp, n, var, val):
    """Returns ( step , new ) with step proving ( ctx -> n = new ), or
    ( None , n ) when ` var ` does not occur."""
    if not has(n, var):
        return None, n
    if n == var:
        return hyp, val
    if isinstance(n, tuple) and n[0] == "brace" and n[1][0] == "<." and \
            n[1][5] == "|":
        body = n[1][6:]
        sw, b2 = wsub(pf, ctx, hyp, body, var, val)
        new = ("brace", n[1][:6] + b2)
        return pf.s("opabbidv", [sw], we(ctx, rend(n), rend(new))), new
    if isinstance(n, tuple) and n[0] == "brace" and len(n[1]) == 1:
        sa, a2 = esub(pf, ctx, hyp, n[1][0], var, val)
        new = ("brace", [a2])
        return pf.s("sneqd", [sa], we(ctx, rend(n), rend(new))), new
    if isinstance(n, tuple) and n[0] == "seq":
        g = n[2]
        k = g.index(",")
        F, G = g[:k], g[k + 1:]
        F1 = F[0] if len(F) == 1 else F
        G1 = G[0] if len(G) == 1 else G
        sf, f2 = esub(pf, ctx, hyp, F1, var, val)
        sg, g2 = esub(pf, ctx, hyp, G1, var, val)
        new = ("seq", n[1], [f2, ",", g2])
        f = we(ctx, rend(n), rend(new))
        if sf and sg:
            raise ValueError("esub: seq with both parts")
        if sf:
            return pf.s("seqeq2d", [sf], f), new
        return pf.s("seqeq3d", [sg], f), new
    if isinstance(n, tuple) and n[0] == "pre" and n[1] != "if":
        sa, a2 = esub(pf, ctx, hyp, n[2], var, val)
        new = ("pre", n[1], a2)
        ref = {"dom": "dmeqd", "ran": "rneqd", "U.": "unieqd",
               "|^|": "inteqd", "`'": "cnveqd", "~P": "pweqd"}[n[1]]
        return pf.s(ref, [sa], we(ctx, rend(n), rend(new))), new
    if isinstance(n, tuple) and n[0] == "pre":
        parts = []
        cur = []
        for i in n[2]:
            if i == ",":
                parts.append(cur)
                cur = []
            else:
                cur.append(i)
        parts.append(cur)
        w, a, b = parts
        sw, w2 = wsub(pf, ctx, hyp, w, var, val)
        a1 = a[0] if len(a) == 1 else a
        b1 = b[0] if len(b) == 1 else b
        sa, a2 = esub(pf, ctx, hyp, a1, var, val)
        sb, b2 = esub(pf, ctx, hyp, b1, var, val)
        new = ("pre", "if", w2 + [","] + [a2] + [","] + [b2])
        if sw is None:
            sw = pf.s("biidd", "", wb(ctx, rends(w), rends(w)))
        if sa is None:
            sa = pf.s("eqidd", "", we(ctx, rend(a1), rend(a1)))
        if sb is None:
            sb = pf.s("eqidd", "", we(ctx, rend(b1), rend(b1)))
        st = pf.s("ifbieq12d", [sw, sa, sb], we(ctx, rend(n), rend(new)))
        return st, new
    if isinstance(n, list) and len(n) == 3 and n[1] in CLSOP:
        A, op, B = n
        sa, a2 = esub(pf, ctx, hyp, A, var, val)
        sb, b2 = esub(pf, ctx, hyp, B, var, val)
        new = [a2, op, b2]
        f = we(ctx, rend(n), rend(new))
        base = CLSOP[op]
        if sa and sb:
            return pf.s(base + "12d", [sa, sb], f), new
        if sa:
            return pf.s(base + "1d", [sa], f), new
        return pf.s(base + "2d", [sb], f), new
    if len(n) == 3 and isinstance(n[1], str) and n[1] not in CONN:
        A, op, B = n
        sa, a2 = esub(pf, ctx, hyp, A, var, val)
        sb, b2 = esub(pf, ctx, hyp, B, var, val)
        new = [a2, op, b2]
        f = we(ctx, rend(n), rend(new))
        if op == "`":
            if sa and sb:
                return pf.s("fveq12d", [sa, sb], f), new
            if sa:
                return pf.s("fveq1d", [sa], f), new
            return pf.s("fveq2d", [sb], f), new
        if sa and sb:
            return pf.s("oveq12d", [sa, sb], f), new
        if sa:
            return pf.s("oveq1d", [sa], f), new
        return pf.s("oveq2d", [sb], f), new
    if len(n) == 3 and not isinstance(n[1], str):
        # ( A F B ) with a compound operation F.
        A, op, B = n
        sa, a2 = esub(pf, ctx, hyp, A, var, val)
        so, o2 = esub(pf, ctx, hyp, op, var, val)
        sb, b2 = esub(pf, ctx, hyp, B, var, val)
        new = [a2, o2, b2]
        f = we(ctx, rend(n), rend(new))
        if so:
            if sa is None:
                sa = pf.s("eqidd", "", we(ctx, rend(A), rend(A)))
            if sb is None:
                sb = pf.s("eqidd", "", we(ctx, rend(B), rend(B)))
            return pf.s("oveq123d", [so, sa, sb], f), new
        if sa and sb:
            return pf.s("oveq12d", [sa, sb], f), new
        if sa:
            return pf.s("oveq1d", [sa], f), new
        return pf.s("oveq2d", [sb], f), new
    raise ValueError("esub: cannot handle " + rend(n))


def wsub(pf, ctx, hyp, items, var, val):
    """Returns ( step , new items ) with step proving
    ( ctx -> ( W <-> W' ) ) for the formula given by ` items ` ."""
    if not has(items, var):
        return None, items
    if len(items) == 1 and isinstance(items[0], list):
        s, new = wsub(pf, ctx, hyp, items[0], var, val)
        return s, [new]
    c, parts = splitc(items)
    if c:
        subs = [wsub(pf, ctx, hyp, p, var, val) for p in parts]
        new = []
        for k, (_, p2) in enumerate(subs):
            if k:
                new.append(c)
            new.extend(p2)
        f = wb(ctx, "( " + rends(items) + " )", "( " + rends(new) + " )")
        if len(parts) == 3:
            hs = []
            for (s, _), p in zip(subs, parts):
                hs.append(s or pf.s("biidd", "", wb(ctx, rends(p), rends(p))))
            return pf.s("3anbi123d", hs, f), new
        (s1, _), (s2, _) = subs
        base = {"/\\": "anbi", "\\/": "orbi", "->": "imbi", "<->": "bibi"}[c]
        if s1 and s2:
            return pf.s(base + "12d", [s1, s2], f), new
        if s1:
            return pf.s(base + "1d", [s1], f), new
        return pf.s(base + "2d", [s2], f), new
    if items[0] == "-.":
        s, new = wsub(pf, ctx, hyp, items[1:], var, val)
        return pf.s("notbid", [s], wb(ctx, rends(items), rends(
            ["-."] + new))), ["-."] + new
    if items[0] in ("A.", "E.") and len(items) > 4 and items[2] == "e.":
        # A. x e. D ph with x distinct from var.
        sd, d2 = esub(pf, ctx, hyp, items[3], var, val)
        s, new = wsub(pf, ctx, hyp, items[4:], var, val)
        if s is None:
            s = pf.s("biidd", "", wb(ctx, rends(items[4:]), rends(items[4:])))
        new = items[:3] + [d2] + new
        f = wb(ctx, rends(items), rends(new))
        if sd:
            ref = "raleqbidv" if items[0] == "A." else "rexeqbidv"
            return pf.s(ref, [sd, s], f), new
        ref = "ralbidv" if items[0] == "A." else "rexbidv"
        return pf.s(ref, [s], f), new
    if items[0] in ("A.", "E."):
        # A. x ph or E. x ph with x distinct from var.
        s, new = wsub(pf, ctx, hyp, items[2:], var, val)
        new = items[:2] + new
        ref = "albidv" if items[0] == "A." else "exbidv"
        return pf.s(ref, [s], wb(ctx, rends(items), rends(new))), new
    if len(items) == 3:
        A, rel, B = items
        sa, a2 = esub(pf, ctx, hyp, A, var, val)
        sb, b2 = esub(pf, ctx, hyp, B, var, val)
        new = [a2, rel, b2]
        f = wb(ctx, rends(items), rends(new))
        if isinstance(rel, str) and rel in ("=", "e.", "=/="):
            base = {"=": "eqeq", "e.": "eleq", "=/=": "neeq"}[rel]
            if sa and sb:
                return pf.s(base + "12d", [sa, sb], f), new
            if sa:
                return pf.s(base + "1d", [sa], f), new
            return pf.s(base + "2d", [sb], f), new
        sr, r2 = esub(pf, ctx, hyp, rel, var, val)
        new = [a2, r2, b2]
        f = wb(ctx, rends(items), rends(new))
        if sr:
            if sa is None and sb is None:
                return pf.s("breqd", [sr], f), new
            if sa is None:
                sa = pf.s("eqidd", "", we(ctx, rend(A), rend(A)))
            if sb is None:
                sb = pf.s("eqidd", "", we(ctx, rend(B), rend(B)))
            return pf.s("breq123d", [sa, sr, sb], f), new
        if sa and sb:
            return pf.s("breq12d", [sa, sb], f), new
        if sa:
            return pf.s("breq1d", [sa], f), new
        return pf.s("breq2d", [sb], f), new
    raise ValueError("wsub: cannot handle " + rends(items))


def rw(pf, ctx, hyp, old, new, w):
    """Steps ( ctx -> ( w <-> w' ) ) where w' replaces the subterm ` old `
    by ` new ` , from ` hyp ` : ( ctx -> old = new ) ."""
    items = parse("( " + w + " )")
    s, res = wsub(pf, ctx, hyp, items, parse(old), parse(new))
    if s is None:
        raise ValueError("rw: no occurrence of " + old)
    return s, rends(res)


def rwe(pf, ctx, hyp, old, new, e):
    """Steps ( ctx -> e = e' ) replacing ` old ` by ` new ` ."""
    s, res = esub(pf, ctx, hyp, parse(e), parse(old), parse(new))
    if s is None:
        raise ValueError("rwe: no occurrence of " + old)
    return s, rend(res)


def subw(pf, var, val, w):
    """Steps for ( var = val -> ( w <-> w[val/var] ) ); returns
    ( step , new formula string )."""
    ctx = f"{var} = {val}"
    h = pf.s("id", "", f"( {ctx} -> {ctx} )")
    items = parse("( " + w + " )")
    s, new = wsub(pf, ctx, h, items, var, parse(val))
    if s is None:
        raise ValueError("no occurrence of " + var)
    return s, rends(new)


def sube(pf, var, val, e):
    """Steps for ( var = val -> e = e[val/var] )."""
    ctx = f"{var} = {val}"
    h = pf.s("id", "", f"( {ctx} -> {ctx} )")
    s, new = esub(pf, ctx, h, parse(e), var, parse(val))
    if s is None:
        raise ValueError("no occurrence of " + var)
    return s, rend(new)


# ---------------------------------------------------------------------------
# Contexts with closure facts.

class Env:
    """A context ` ctx ` with known facts ( ctx -> wff ) ."""

    def __init__(self, pf, ctx, parent=None):
        self.pf, self.ctx, self.parent = pf, norm(ctx), parent
        self.facts = {}

    def add(self, wff, step):
        self.facts[norm(wff)] = step
        return step

    def ext(self, cond):
        """The context ( ctx /\\ cond ) ."""
        e = Env(self.pf, f"( {self.ctx} /\\ {cond} )", self)
        e.add(cond, self.pf.s("simpr", "", f"( {e.ctx} -> {cond} )"))
        return e

    def conj(self, tree, step=None):
        """Adds facts for the conjuncts of the context."""
        if step is None:
            step = self.pf.s("id", "", f"( {self.ctx} -> {self.ctx} )")
        if isinstance(tree, str):
            self.add(tree, step)
            return
        w = cj(tree)
        self.add(w, step)
        if tree[0] == "&":
            for k, ref in ((1, "simpld"), (2, "simprd")):
                self.conj(tree[k], self.pf.s(ref, step))
        else:
            for k, ref in ((1, "simp1d"), (2, "simp2d"), (3, "simp3d")):
                self.conj(tree[k], self.pf.s(ref, step))

    def get(self, wff, required=True):
        w = norm(wff)
        if w in self.facts:
            return self.facts[w]
        if self.parent is not None:
            s = self.parent.get(w, False)
            if s:
                st = self.pf.s("adantr", s, f"( {self.ctx} -> {w} )")
                return self.add(w, st)
        s = self.derive(w)
        if s:
            return self.add(w, s)
        if required:
            raise ValueError("cannot derive " + w + " in " + self.ctx)
        return None

    def nn0(self, e):
        return self.get(f"{rend(e) if not isinstance(e, str) else e} e. NN0")

    def derive(self, w):
        pf, ctx = self.pf, self.ctx
        if w.endswith(" e. _V"):
            e = w[:-len(" e. _V")]
            f = f"( {ctx} -> {w} )"
            if len(e.split()) == 1 and e[0].islower():
                return pf.s("a1i", pf.s("vex", "", f"{e} e. _V"), f)
            n = parse(e)
            if isinstance(n, list) and len(n) == 3 and \
                    isinstance(n[1], str) and n[1] not in CONN:
                ref = "fvex" if n[1] == "`" else "ovex"
                return pf.s("a1i", pf.s(ref, "", f"{e} e. _V"), f)
            s = self.get(f"{e} e. NN0", False)
            if s:
                return pf.s("elexd", s)
            return None
        if w.endswith(" e. NN"):
            e = w[:-len(" e. NN")]
            f = f"( {ctx} -> {w} )"
            n = parse(e)
            if isinstance(n, list) and len(n) == 3 and n[1] == "+" and \
                    n[2] == "1":
                a = rend(n[0])
                sa = self.get(f"{a} e. NN0", False)
                if sa:
                    i = pf.s("nn0p1nn", "", f"( {a} e. NN0 -> {e} e. NN )")
                    return pf.s("syl", [sa, i])
            sz = self.facts.get(norm(f"-. {e} = 0"))
            if sz:
                sa = self.get(f"{e} e. NN0", False)
                if sa:
                    ne = pf.s("neqned", sz)
                    i = pf.s("elnnne0", "", f"( {e} e. NN <-> ( {e} e. NN0 "
                             f"/\\ {e} =/= 0 ) )")
                    return pf.s("sylanbrc", [sa, ne, i])
            return None
        if not w.endswith(" e. NN0"):
            return None
        e = w[:-len(" e. NN0")]
        n = parse(e)
        f = f"( {ctx} -> {w} )"
        for fw in list(self.facts):
            if fw.startswith(norm(e) + " e. dom ") and not \
                    fw.endswith("StkRec"):
                H = fw[len(norm(e) + " e. dom "):]
                sp = self.get(f"{H} e. ( NN0 ^pm NN0 )", False)
                if sp:
                    d = pf.s("elpmi", "", f"( {H} e. ( NN0 ^pm NN0 ) -> ( {H} : "
                             f"dom {H} --> NN0 /\\ dom {H} C_ NN0 ) )")
                    d = pf.s("simprd", pf.s("syl", [sp, d]))
                    return pf.s("sseldd", [d, self.facts[fw]], f)
        sn = self.facts.get(norm(f"{e} e. NN"))
        if sn:
            i = pf.s("nnnn0", "", f"( {e} e. NN -> {e} e. NN0 )")
            return pf.s("syl", [sn, i])
        if isinstance(n, str):
            if n in ("0", "1", "2", "3", "4"):
                return pf.s("a1i", pf.s(f"{n}nn0", ""), f)
            return None
        if isinstance(n, tuple) and n[0] == "pre" and n[1] == "if":
            g = n[2]
            parts, cur = [], []
            for i in g:
                if i == ",":
                    parts.append(cur)
                    cur = []
                else:
                    cur.append(i)
            parts.append(cur)
            W, a, b = rends(parts[0]), rends(parts[1]), rends(parts[2])
            e1 = self.ext(W)
            e2 = self.ext(f"-. {W}")
            sa = e1.get(f"{a} e. NN0", False)
            sb = e2.get(f"{b} e. NN0", False) if sa else None
            if not sb:
                return None
            return pf.s("ifclda", [sa, sb], f)
        if isinstance(n, tuple):
            return None
        if len(n) == 3 and isinstance(n[1], str):
            A, op, B = n
            a, b = rend(A), rend(B)
            if op == "NCPair":
                sa = self.get(f"{a} e. NN0", False)
                sb = self.get(f"{b} e. NN0", False) if sa else None
                if not sb:
                    return None
                i = pf.s("ncpaircl", "", f"( ( {a} e. NN0 /\\ {b} e. NN0 ) "
                         f"-> {e} e. NN0 )")
                return pf.s("syl2anc", [sa, sb, i], f)
            if op == "+":
                sa = self.get(f"{a} e. NN0", False)
                if not sa:
                    return None
                if b == "1":
                    i = pf.s("peano2nn0", "", f"( {a} e. NN0 -> {e} e. NN0 )")
                    return pf.s("syl", [sa, i], f)
                sb = self.get(f"{b} e. NN0", False)
                if not sb:
                    return None
                return pf.s("nn0addcld", [sa, sb], f)
            if op == "x.":
                sa = self.get(f"{a} e. NN0", False)
                sb = self.get(f"{b} e. NN0", False) if sa else None
                if not sb:
                    return None
                return pf.s("nn0mulcld", [sa, sb], f)
            if op == "-" and b == "1":
                sa = self.get(f"{a} e. NN", False)
                if not sa:
                    return None
                i = pf.s("nnm1nn0", "", f"( {a} e. NN -> {e} e. NN0 )")
                return pf.s("syl", [sa, i], f)
            if op == "_C" and b == "2":
                sa = self.get(f"{a} e. NN0", False)
                if not sa:
                    return None
                z = pf.s("a1i", pf.s("2z", ""), f"( {ctx} -> 2 e. ZZ )")
                i = pf.s("bccl", "", f"( ( {a} e. NN0 /\\ 2 e. ZZ ) -> "
                         f"{e} e. NN0 )")
                return pf.s("syl2anc", [sa, z, i], f)
            if op == "`" and a in ("NC1st", "NC2nd"):
                sb = self.get(f"{b} e. NN0", False)
                if not sb:
                    return None
                ref = "nc1stcl" if a == "NC1st" else "nc2ndcl"
                i = pf.s(ref, "", f"( {b} e. NN0 -> {e} e. NN0 )")
                return pf.s("syl", [sb, i], f)
            if op == "`":
                sd = self.get(f"{b} e. dom {a}", False)
                sp = self.get(f"{a} e. ( NN0 ^pm NN0 )", False) if sd else None
                if not sp:
                    return None
                i = pf.s("prlempmeldm", "", f"( {a} e. ( NN0 ^pm NN0 ) -> "
                         f"( {b} e. dom {a} <-> {e} e. NN0 ) )")
                i2 = pf.s("syl", [sp, i])
                return pf.s("mpbid", [sd, i2])
        return None

    def simp(self, e):
        """Simplifies a term with ~ nc1stpair and ~ nc2ndpair ; returns
        ( step or None , new string ) with ( ctx -> e = new ) ."""
        s, n = self._simp(parse(e))
        return s, rend(n)

    def _simp(self, n):
        pf, ctx = self.pf, self.ctx
        if isinstance(n, tuple) and n[0] == "pre" and n[1] == "if":
            g = n[2]
            parts, cur = [], []
            for i in g:
                if i == ",":
                    parts.append(cur)
                    cur = []
                else:
                    cur.append(i)
            parts.append(cur)
            w, a, b = parts
            a1 = a[0] if len(a) == 1 else a
            b1 = b[0] if len(b) == 1 else b
            sa, a2 = self._simp(a1)
            sb, b2 = self._simp(b1)
            sw, w2 = None, w
            if len(w) == 3 and w[1] == "=":
                s1, l2 = self._simp(w[0])
                s2, r2 = self._simp(w[2])
                if s1 or s2:
                    w2 = [l2, "=", r2]
                    f = wb(ctx, rends(w), rends(w2))
                    if s1 and s2:
                        sw = pf.s("eqeq12d", [s1, s2], f)
                    elif s1:
                        sw = pf.s("eqeq1d", [s1], f)
                    else:
                        sw = pf.s("eqeq2d", [s2], f)
            if not (sa or sb or sw):
                return None, n
            new = ("pre", "if", w2 + [","] + [a2] + [","] + [b2])
            if sw is None:
                sw = pf.s("biidd", "", wb(ctx, rends(w), rends(w)))
            if sa is None:
                sa = pf.s("eqidd", "", we(ctx, rend(a1), rend(a1)))
            if sb is None:
                sb = pf.s("eqidd", "", we(ctx, rend(b1), rend(b1)))
            return pf.s("ifbieq12d", [sw, sa, sb], we(ctx, rend(n),
                                                       rend(new))), new
        if isinstance(n, str) or isinstance(n, tuple):
            return None, n
        if len(n) == 3 and isinstance(n[1], str) and n[1] not in CONN:
            A, op, B = n
            sa, a2 = self._simp(A)
            sb, b2 = self._simp(B)
            new = [a2, op, b2]
            st = None
            if sa or sb:
                f = we(ctx, rend(n), rend(new))
                if op == "`":
                    st = pf.s("fveq2d", [sb], f) if not sa else None
                else:
                    if sa and sb:
                        st = pf.s("oveq12d", [sa, sb], f)
                    elif sa:
                        st = pf.s("oveq1d", [sa], f)
                    else:
                        st = pf.s("oveq2d", [sb], f)
            if op == "`" and a2 in ("NC1st", "NC2nd") and \
                    isinstance(b2, list) and len(b2) == 3 and \
                    b2[1] == "NCPair":
                x, y = rend(b2[0]), rend(b2[2])
                sx = self.get(f"{x} e. NN0", False)
                sy = self.get(f"{y} e. NN0", False) if sx else None
                if sy:
                    ref = "nc1stpair" if a2 == "NC1st" else "nc2ndpair"
                    res = b2[0] if a2 == "NC1st" else b2[2]
                    i = pf.s(ref, "", f"( ( {x} e. NN0 /\\ {y} e. NN0 ) -> "
                             f"{rend(new)} = {rend(res)} )")
                    s2 = pf.s("syl2anc", [sx, sy, i])
                    s3, res2 = self._simp(res)
                    if s3:
                        s2 = pf.s("eqtrd", [s2, s3])
                    if st:
                        s2 = pf.s("eqtrd", [st, s2])
                    return s2, res2
            return st, new
        return None, n


def cj(tree):
    """Renders a conjunction tree."""
    if isinstance(tree, str):
        return tree
    if tree[0] == "&":
        return f"( {cj(tree[1])} /\\ {cj(tree[2])} )"
    return f"( {cj(tree[1])} /\\ {cj(tree[2])} /\\ {cj(tree[3])} )"


def A(a, b):
    return ("&", a, b)


def A3(a, b, c):
    return ("&3", a, b, c)


def nn(x):
    return f"{x} e. NN0"


# ---------------------------------------------------------------------------
# Stack programs.

INC = "( c e. NN0 |-> ( ( ( NC1st ` c ) + 1 ) NCPair ( NC2nd ` c ) ) )"
DEC = ("( c e. NN0 |-> ( if ( ( NC1st ` c ) = 0 , 0 , ( ( NC1st ` c ) - 1 ) )"
       " NCPair ( NC2nd ` c ) ) )")
PSH = "( c e. NN0 |-> ( 0 NCPair c ) )"
POP = "NC2nd"
DUP = "( c e. NN0 |-> ( ( NC1st ` c ) NCPair c ) )"
SWP = ("( c e. NN0 |-> ( ( NC1st ` ( NC2nd ` c ) ) NCPair ( ( NC1st ` c ) "
       "NCPair ( NC2nd ` ( NC2nd ` c ) ) ) ) )")
ROT = ("( c e. NN0 |-> ( ( NC1st ` ( NC2nd ` ( NC2nd ` c ) ) ) NCPair "
       "( ( NC1st ` c ) NCPair ( ( NC1st ` ( NC2nd ` c ) ) NCPair "
       "( NC2nd ` ( NC2nd ` ( NC2nd ` c ) ) ) ) ) ) )")
ZS = "{ z e. NN0 | ( NC1st ` z ) =/= 0 }"


def WH(g):
    return f"( stkWhile ` {g} )"


def RES(g):
    return f"( {g} |` {ZS} )"


def LP(g):
    return (f"{{ <. x , y >. | ( ( x e. NN0 /\\ y e. NN0 ) /\\ ( ( x = y \\/ "
            f"x ( t* ` {RES(g)} ) y ) /\\ ( NC1st ` y ) = 0 ) ) }}")


def comp(ops):
    """The program applying ` ops[0] ` first:
    ( ( ops[n] o. ... ) o. ops[0] ) ."""
    if len(ops) == 1:
        return ops[0] if isinstance(ops[0], str) else ops[0].cls
    o = ops[0] if isinstance(ops[0], str) else ops[0].cls
    return f"( {comp(ops[1:])} o. {o} )"


class Stk:
    """A stack ( e0 NCPair ( e1 NCPair ... rest ) ) ."""

    def __init__(self, entries, rest):
        self.e = [norm(x) for x in entries]
        self.r = norm(rest)

    def __str__(self):
        s = self.r
        for x in reversed(self.e):
            s = f"( {x} NCPair {s} )"
        return s

    def drop(self, k):
        return Stk(self.e[k:], self.r)

    def need(self, k):
        if len(self.e) < k:
            raise ValueError(f"stack {self} needs {k} entries")


class Op:
    """An operation with a relational specification lemma.  ` fn ` maps a
    stack to ( ref , ants , cond , out ) where the lemma ` ref ` reads
    ( ants -> ( in cls Y <-> ( cond /\\ Y = out ) ) ) .  Alternatively
    ` custom ( env , stk , y ) ` returns ( step , cond , out ) ."""

    def __init__(self, cls, fn=None, custom=None):
        self.cls = norm(cls)
        self.fn = fn
        self.custom = custom

    def spec(self, stk):
        ref, ants, cond, out = self.fn(stk)
        return ref, ants, cond, out


def antshape(ants):
    if len(ants) == 1:
        return ants[0]
    if len(ants) == 2:
        return f"( {ants[0]} /\\ {ants[1]} )"
    if len(ants) == 3:
        return f"( {ants[0]} /\\ {ants[1]} /\\ {ants[2]} )"
    return f"( ( {ants[0]} /\\ {ants[1]} ) /\\ ( {ants[2]} /\\ {ants[3]} ) )"


def rhs(cond, y, out):
    if cond:
        return f"( {cond} /\\ {y} = {out} )"
    return f"{y} = {out}"


def applyspec(env, op, stk, y):
    """Step ( ctx -> ( stk op y <-> rhs ) ) ; returns ( step , cond , out )."""
    pf = env.pf
    if op.custom:
        return op.custom(env, stk, y)
    ref, ants, cond, out = op.spec(stk)
    inner = f"( {stk} {op.cls} {y} <-> {rhs(cond, y, out)} )"
    if not ants:
        i = pf.s(ref, "", inner)
        return pf.s("a1i", i, f"( {env.ctx} -> {inner} )"), cond, out
    ss = [env.get(a) for a in ants]
    i = pf.s(ref, "", f"( {antshape(ants)} -> {inner} )")
    comb = {1: "syl", 2: "syl2anc", 3: "syl3anc", 4: "syl22anc"}[len(ants)]
    return pf.s(comb, ss + [i]), cond, out


def setstep(env, out):
    """Step ( ctx -> out e. _V ) ."""
    pf = env.pf
    n = parse(out)
    if isinstance(n, list) and len(n) == 3 and isinstance(n[1], str):
        i = pf.s("ovex" if n[1] != "`" else "fvex", "", f"{out} e. _V")
        return pf.s("a1i", i, f"( {env.ctx} -> {out} e. _V )")
    return pf.s("elexd", env.nn0(out))


def chain(env, ops, stk, y, z="z"):
    """Evaluates the program ` comp(ops) ` at ` stk ` .  Returns
    ( step , phi , out ) with step ( ctx -> ( stk comp(ops) y <-> phi ) ) ."""
    pf = env.pf
    op = ops[0]
    if len(ops) == 1:
        s, cond, out = applyspec(env, op, stk, y)
        return s, rhs(cond, y, out), out
    sa, cond, out = applyspec(env, op, stk, z)
    sv = setstep(env, str(out))
    sx = env.get(f"{stk} e. _V")
    sy = env.get(f"{y} e. _V")
    rest = comp(ops[1:])
    if cond:
        s1 = pf.s("stkbrco", [sa, sv, sx, sy], f"( {env.ctx} -> ( {stk} "
                  f"{comp(ops)} {y} <-> ( {cond} /\\ {out} {rest} {y} ) ) )")
        env2 = env.ext(cond)
        s2, phi2, fin = chain(env2, ops[1:], out, y, z)
        s3 = pf.s("pm5.32da", s2)
        return pf.s("bitrd", [s1, s3]), f"( {cond} /\\ {phi2} )", fin
    s1 = pf.s("stkbrcot", [sa, sv, sx, sy], f"( {env.ctx} -> ( {stk} "
              f"{comp(ops)} {y} <-> {out} {rest} {y} ) )")
    s2, phi2, fin = chain(env, ops[1:], out, y, z)
    return pf.s("bitrd", [s1, s2]), phi2, fin


def opstk(ref, k, f, ants_of=None, cond=None):
    """Builds an op function for a lemma on the top ` k ` entries."""
    def fn(stk):
        stk.need(k)
        es = stk.e[:k]
        r = str(stk.drop(k))
        ants = [nn(x) for x in es] + [nn(r)]
        if ants_of:
            ants = ants_of(es, r)
        rs = stk.drop(k)
        out = Stk(f(es, r) + rs.e, rs.r)
        c = cond(es, r) if cond else None
        return ref, ants, c, out
    return fn


def pushfn(stk):
    return "stkpushbr", [nn(str(stk))], None, Stk(["0"] + stk.e, stk.r)


def popfn(stk):
    stk.need(1)
    return ("stkpopbr", [nn(stk.e[0]), nn(str(stk.drop(1)))], None,
            stk.drop(1))


def incfn(stk):
    stk.need(1)
    r = stk.drop(1)
    return ("stkincbr", [nn(stk.e[0]), nn(str(r))], None,
            Stk([f"( {stk.e[0]} + 1 )"] + r.e, r.r))


def decfn(stk):
    stk.need(1)
    x = parse(stk.e[0])
    r = stk.drop(1)
    if isinstance(x, list) and len(x) == 3 and x[1] == "+" and x[2] == "1":
        a = rend(x[0])
        return ("stkdecbr", [nn(a), nn(str(r))], None, Stk([a] + r.e, r.r))
    if x == "0":
        return ("stkdecbr0", [nn(str(r))], None, Stk(["0"] + r.e, r.r))
    a = stk.e[0]
    return ("stkdecbrnn", [f"{a} e. NN", nn(str(r))], None,
            Stk([f"( {a} - 1 )"] + r.e, r.r))


def dupfn(stk):
    stk.need(1)
    r = stk.drop(1)
    return ("stkdupbr", [nn(stk.e[0]), nn(str(r))], None,
            Stk([stk.e[0], stk.e[0]] + r.e, r.r))


def swapfn(stk):
    stk.need(2)
    r = stk.drop(2)
    a, b = stk.e[:2]
    return ("stkswapbr", [nn(a), nn(b), nn(str(r))], None,
            Stk([b, a] + r.e, r.r))


def rotfn(stk):
    stk.need(3)
    r = stk.drop(3)
    a, b, c = stk.e[:3]
    return ("stkrotbr", [nn(a), nn(b), nn(c), nn(str(r))], None,
            Stk([c, a, b] + r.e, r.r))


OINC = Op(INC, incfn)
ODEC = Op(DEC, decfn)
OPSH = Op(PSH, pushfn)
OPOP = Op(POP, popfn)
ODUP = Op(DUP, dupfn)
OSWP = Op(SWP, swapfn)
OROT = Op(ROT, rotfn)

THMS = []


def add(th):
    THMS.append(th)
    return th


# ---------------------------------------------------------------------------
# The loop ~ df-stkwhile .

def gsub(pf, w):
    """Steps for ( g = G -> ( w(g) <-> w(G) ) )."""
    return subw(pf, "g", "G", w)


LPB = ("( ( x e. NN0 /\\ y e. NN0 ) /\\ ( ( x = y \\/ x ( t* ` "
       f"{RES('g')} ) y ) /\\ ( NC1st ` y ) = 0 ) )")


def _stkwhileval():
    pf = Pf()
    s, _ = gsub(pf, LPB)
    pf.s("opabbidv", s, f"( g = G -> {LP('g')} = {LP('G')} )", name="h")
    pf.s("nn0ex", "", name="x1")
    pf.s("xpex", "x1 x1", name="x2")
    pf.s("opabssxp", "", f"{LP('G')} C_ ( NN0 X. NN0 )", name="x3")
    pf.s("ssex", "x2", f"( {LP('G')} C_ ( NN0 X. NN0 ) -> {LP('G')} e. _V )",
         name="x4")
    pf.s("ax-mp", "x3 x4", name="x5")
    pf.s("df-stkwhile", "", f"stkWhile = ( g e. _V |-> {LP('g')} )",
         name="df")
    pf.s("fvmpt", "h df x5", f"( G e. _V -> ( stkWhile ` G ) = {LP('G')} )",
         name="fv")
    pf.s("elex", "", "( G e. V -> G e. _V )", name="e")
    pf.s("syl", "e fv", name="qed")
    return T(
        "stkwhileval",
        "Value of the loop ~ df-stkwhile of a set.",
        f"( G e. V -> ( stkWhile ` G ) = {LP('G')} )",
        pf.steps, dv=["$d g x y z $.", "$d g x y G $."],
    )


stkwhileval = add(_stkwhileval())


def _stkwhiless():
    pf = Pf()
    pf.s("stkwhileval", "", f"( G e. V -> ( stkWhile ` G ) = {LP('G')} )",
         name="v")
    pf.s("opabssxp", "", f"{LP('G')} C_ ( NN0 X. NN0 )", name="x")
    pf.s("a1i", "x", f"( G e. V -> {LP('G')} C_ ( NN0 X. NN0 ) )", name="x2")
    pf.s("eqsstrd", "v x2", name="qed")
    return T(
        "stkwhiless",
        "The loop ~ df-stkwhile of a set is a relation on the nonnegative "
        "integers.",
        f"( G e. V -> ( stkWhile ` G ) C_ ( NN0 X. NN0 ) )",
        pf.steps, dv=["$d x y z $.", "$d x y G $."],
    )


stkwhiless = add(_stkwhiless())

TG = f"( t* ` {RES('G')} )"
BRB = f"( ( X = Y \\/ X {TG} Y ) /\\ ( NC1st ` Y ) = 0 )"


def _stkwhilebr():
    pf = Pf()
    C3 = "( G e. V /\\ X e. NN0 /\\ Y e. NN0 )"
    s1, w1 = subw(pf, "x", "X", LPB.replace("( g |`", "( G |`"))
    s2, w2 = subw(pf, "y", "Y", w1)
    pf.s("eqid", "", f"{LP('G')} = {LP('G')}", name="eq")
    pf.s("brabg", f"{s1} {s2} eq", f"( ( X e. NN0 /\\ Y e. NN0 ) -> "
         f"( X {LP('G')} Y <-> {w2} ) )", name="ab")
    pf.s("ibar", "", f"( ( X e. NN0 /\\ Y e. NN0 ) -> ( {BRB} <-> "
         f"( ( X e. NN0 /\\ Y e. NN0 ) /\\ {BRB} ) ) )", name="ib")
    pf.s("bitr4d", "ab ib", name="ab2")
    pf.s("3simpc", "", f"( {C3} -> ( X e. NN0 /\\ Y e. NN0 ) )", name="c2")
    pf.s("syl", "c2 ab2", name="ab3")
    pf.s("simp1", "", f"( {C3} -> G e. V )", name="c1")
    pf.s("stkwhileval", "", f"( G e. V -> ( stkWhile ` G ) = {LP('G')} )",
         name="v")
    pf.s("syl", "c1 v", name="v2")
    pf.s("breqd", "v2", f"( {C3} -> ( X ( stkWhile ` G ) Y <-> "
         f"X {LP('G')} Y ) )", name="b")
    pf.s("bitrd", "b ab3", name="qed")
    return T(
        "stkwhilebr",
        "The loop ~ df-stkwhile relates two stacks when the second is "
        "reached from the first by steps of ` G ` from stacks with nonzero "
        "top, and the top of the second is zero.",
        f"( {C3} -> ( X ( stkWhile ` G ) Y <-> {BRB} ) )",
        pf.steps, dv=["$d x y z $.", "$d x y G $.", "$d x y X $.", "$d x y Y $."],
    )


stkwhilebr = add(_stkwhilebr())

RG = RES("G")
LG = WH("G")


def _stkwhiledm():
    pf = Pf()
    pf.s("dmres", "", f"dom {RG} = ( {ZS} i^i dom G )", name="d1")
    pf.s("eleq2i", "d1", f"( X e. dom {RG} <-> X e. ( {ZS} i^i dom G ) )",
         name="d2")
    pf.s("elinel1", "", f"( X e. ( {ZS} i^i dom G ) -> X e. {ZS} )", name="d3")
    pf.s("sylbi", "d2 d3", name="d4")
    s, _ = subw(pf, "z", "X", "( NC1st ` z ) =/= 0")
    pf.s("elrab", s, f"( X e. {ZS} <-> ( X e. NN0 /\\ ( NC1st ` X ) =/= 0 ) )",
         name="d5")
    pf.s("sylib", "d4 d5", name="qed")
    return T(
        "stkwhiledm",
        "The loop ~ df-stkwhile steps only from stacks with nonzero top.",
        f"( X e. dom {RG} -> ( X e. NN0 /\\ ( NC1st ` X ) =/= 0 ) )",
        pf.steps, dv=["$d z X $."],
    )


stkwhiledm = add(_stkwhiledm())


def relfacts(pf, ctx, gstep):
    """Steps ( ctx -> ( RG e. _V /\\ Rel RG ) ) from ( ctx -> G e. V )."""
    i = pf.s("resexg", "", f"( G e. V -> {RG} e. _V )")
    a = pf.s("syl", [gstep, i])
    r = pf.s("relres", "", f"Rel {RG}")
    b = pf.s("a1i", r, f"( {ctx} -> Rel {RG} )")
    return pf.s("jca", [a, b])


def _stkwhilertnn0():
    pf = Pf()
    C = f"( G e. V /\\ B e. NN0 /\\ A {TG} B )"
    pf.s("stkwhiledm", "", f"( A e. dom {RG} -> ( A e. NN0 /\\ "
         "( NC1st ` A ) =/= 0 ) )", name="a1")
    pf.s("simpld", "a1", name="a2")
    pf.s("adantl", "a2", f"( ( {C} /\\ A e. dom {RG} ) -> A e. NN0 )",
         name="a3")
    g = pf.s("simp1", "", f"( {C} -> G e. V )")
    rv = relfacts(pf, C, g)
    rv2 = pf.s("adantr", rv, f"( ( {C} /\\ -. A e. dom {RG} ) -> "
               f"( {RG} e. _V /\\ Rel {RG} ) )")
    at = pf.s("simp3", "", f"( {C} -> A {TG} B )")
    at2 = pf.s("adantr", at, f"( ( {C} /\\ -. A e. dom {RG} ) -> A {TG} B )")
    nd = pf.s("simpr", "", f"( ( {C} /\\ -. A e. dom {RG} ) -> "
              f"-. A e. dom {RG} )")
    i = pf.s("rtrclndm", "", f"( ( ( {RG} e. _V /\\ Rel {RG} ) /\\ A {TG} B "
             f"/\\ -. A e. dom {RG} ) -> A = B )")
    b1 = pf.s("syl3anc", [rv2, at2, nd, i])
    b2 = pf.s("simp2", "", f"( {C} -> B e. NN0 )")
    b3 = pf.s("adantr", b2, f"( ( {C} /\\ -. A e. dom {RG} ) -> B e. NN0 )")
    b4 = pf.s("eqeltrd", [b1, b3])
    pf.s("pm2.61dan", ["a3", b4], name="qed")
    return T(
        "stkwhilertnn0",
        "A stack from which the loop ~ df-stkwhile reaches a nonnegative "
        "integer is a nonnegative integer.",
        f"( {C} -> A e. NN0 )", pf.steps, dv=["$d z A $."],
    )


stkwhilertnn0 = add(_stkwhilertnn0())


def brfacts(pf, ctx, gs, xs, ys, X, Y):
    """Steps ( ctx -> ( X LG Y <-> BRB ) ) from G, X, Y facts."""
    i = pf.s("stkwhilebr", "", f"( ( G e. V /\\ {X} e. NN0 /\\ {Y} e. NN0 ) "
             f"-> ( {X} {LG} {Y} <-> ( ( {X} = {Y} \\/ {X} {TG} {Y} ) /\\ "
             f"( NC1st ` {Y} ) = 0 ) ) )")
    return pf.s("syl3anc", [gs, xs, ys, i])


def nn0of(pf, ctx, gs, hb, X, Y):
    """From ( ctx -> X LG Y ) get ( ctx -> ( X e. NN0 /\\ Y e. NN0 ) )."""
    i = pf.s("stkwhiless", "", f"( G e. V -> {LG} C_ ( NN0 X. NN0 ) )")
    a = pf.s("syl", [gs, i])
    b = pf.s("ssbrd", a, f"( {ctx} -> ( {X} {LG} {Y} -> "
             f"{X} ( NN0 X. NN0 ) {Y} ) )")
    c = pf.s("mpd", [hb, b])
    d = pf.s("brxp", "", f"( {X} ( NN0 X. NN0 ) {Y} <-> ( {X} e. NN0 /\\ "
             f"{Y} e. NN0 ) )")
    return pf.s("sylib", [c, d])


def _stkwhile0():
    pf = Pf()
    C = "( G e. V /\\ X e. NN0 /\\ ( NC1st ` X ) = 0 )"
    C2 = f"( {C} /\\ X {LG} Y )"
    g = pf.s("simp1", "", f"( {C} -> G e. V )")
    x = pf.s("simp2", "", f"( {C} -> X e. NN0 )")
    t = pf.s("simp3", "", f"( {C} -> ( NC1st ` X ) = 0 )")
    g2 = pf.s("adantr", g, f"( {C2} -> G e. V )")
    x2 = pf.s("adantr", x, f"( {C2} -> X e. NN0 )")
    hb = pf.s("simpr", "", f"( {C2} -> X {LG} Y )")
    xy = nn0of(pf, C2, g2, hb, "X", "Y")
    y2 = pf.s("simprd", xy)
    br = brfacts(pf, C2, g2, x2, y2, "X", "Y")
    b1 = pf.s("mpbid", [hb, br])
    b2 = pf.s("simpld", b1)
    i1 = pf.s("idd", "", f"( {C2} -> ( X = Y -> X = Y ) )")
    rv = relfacts(pf, C2, g2)
    rv2 = pf.s("adantr", rv, f"( ( {C2} /\\ X {TG} Y ) -> "
               f"( {RG} e. _V /\\ Rel {RG} ) )")
    tt = pf.s("simpr", "", f"( ( {C2} /\\ X {TG} Y ) -> X {TG} Y )")
    nd0 = pf.s("stkwhiledm", "", f"( X e. dom {RG} -> ( X e. NN0 /\\ "
               "( NC1st ` X ) =/= 0 ) )")
    nd1 = pf.s("simprd", nd0)
    nd2 = pf.s("necon2bi", nd1, f"( ( NC1st ` X ) = 0 -> -. X e. dom {RG} )")
    nd3 = pf.s("syl", [t, nd2])
    nd4 = pf.s("adantr", nd3, f"( {C2} -> -. X e. dom {RG} )")
    nd5 = pf.s("adantr", nd4, f"( ( {C2} /\\ X {TG} Y ) -> -. X e. dom {RG} )")
    i = pf.s("rtrclndm", "", f"( ( ( {RG} e. _V /\\ Rel {RG} ) /\\ X {TG} Y "
             f"/\\ -. X e. dom {RG} ) -> X = Y )")
    e1 = pf.s("syl3anc", [rv2, tt, nd5, i])
    e2 = pf.s("ex", e1)
    e3 = pf.s("jaod", [i1, e2])
    e4 = pf.s("mpd", [b2, e3])
    e5 = pf.s("eqcomd", e4)
    fw = pf.s("ex", e5)
    br2 = brfacts(pf, C, g, x, x, "X", "X")
    q1 = pf.s("equid", "") if False else None
    q1 = pf.s("eqidd", "", f"( {C} -> X = X )")
    q2 = pf.s("orcd", q1, f"( {C} -> ( X = X \\/ X {TG} X ) )")
    q3 = pf.s("jca", [q2, t])
    q4 = pf.s("mpbird", [q3, br2])
    q5 = pf.s("breq2", "", f"( Y = X -> ( X {LG} Y <-> X {LG} X ) )")
    bw = pf.s("syl5ibrcom", [q4, q5])
    pf.s("impbid", [fw, bw], name="qed")
    return T(
        "stkwhile0",
        "The loop ~ df-stkwhile does nothing at a stack whose top is zero.",
        f"( {C} -> ( X {LG} Y <-> Y = X ) )", pf.steps, dv=["$d z X $."],
    )


stkwhile0 = add(_stkwhile0())


def _stkwhilestep():
    pf = Pf()
    C = "( G e. V /\\ X e. NN0 /\\ ( NC1st ` X ) =/= 0 )"
    C2 = f"( {C} /\\ X {LG} Y )"
    EX = f"E. w ( X G w /\\ w {LG} Y )"
    g = pf.s("simp1", "", f"( {C} -> G e. V )")
    x = pf.s("simp2", "", f"( {C} -> X e. NN0 )")
    t = pf.s("simp3", "", f"( {C} -> ( NC1st ` X ) =/= 0 )")
    rv = relfacts(pf, C, g)
    # Forward.
    g2 = pf.s("adantr", g, f"( {C2} -> G e. V )")
    x2 = pf.s("adantr", x, f"( {C2} -> X e. NN0 )")
    t2 = pf.s("adantr", t, f"( {C2} -> ( NC1st ` X ) =/= 0 )")
    hb = pf.s("simpr", "", f"( {C2} -> X {LG} Y )")
    xy = nn0of(pf, C2, g2, hb, "X", "Y")
    y2 = pf.s("simprd", xy)
    br = brfacts(pf, C2, g2, x2, y2, "X", "Y")
    b1 = pf.s("mpbid", [hb, br])
    b2 = pf.s("simpld", b1)
    ty = pf.s("simprd", b1)
    # X =/= Y because the tops differ.
    n1 = pf.s("fveq2", "", "( X = Y -> ( NC1st ` X ) = ( NC1st ` Y ) )")
    n2 = pf.s("eqeq1d", n1, "( X = Y -> ( ( NC1st ` X ) = 0 <-> "
              "( NC1st ` Y ) = 0 ) )")
    n3 = pf.s("syl5ibrcom", [ty, n2], f"( {C2} -> ( X = Y -> "
              "( NC1st ` X ) = 0 ) )")
    n4 = pf.s("neneqd", t2)
    n5 = pf.s("mtod", [n4, n3])
    xt = pf.s("ord", b2)
    xt2 = pf.s("mpd", [n5, xt])
    rv2 = pf.s("adantr", rv, f"( {C2} -> ( {RG} e. _V /\\ Rel {RG} ) )")
    i = pf.s("rtrclcasel", "", f"( ( ( {RG} e. _V /\\ Rel {RG} ) /\\ X {TG} Y ) "
             f"-> ( X = Y \\/ E. w ( X {RG} w /\\ w {TG} Y ) ) )")
    c1 = pf.s("syl2anc", [rv2, xt2, i])
    c2 = pf.s("ord", c1)
    c3 = pf.s("mpd", [n5, c2])
    # Each step of the restricted relation gives a step of G and a loop.
    C3 = f"( {C2} /\\ ( X {RG} w /\\ w {TG} Y ) )"
    d0 = pf.s("simprl", "", f"( {C3} -> X {RG} w )")
    d1 = pf.s("vex", "", "w e. _V")
    d2 = pf.s("brresi", d1, f"( X {RG} w <-> ( X e. {ZS} /\\ X G w ) )")
    d3 = pf.s("sylib", [d0, d2])
    d4 = pf.s("simprd", d3)
    g3 = pf.s("adantr", g2, f"( {C3} -> G e. V )")
    y3 = pf.s("adantr", y2, f"( {C3} -> Y e. NN0 )")
    zt = pf.s("simprr", "", f"( {C3} -> w {TG} Y )")
    i2 = pf.s("stkwhilertnn0", "", f"( ( G e. V /\\ Y e. NN0 /\\ w {TG} Y ) "
              "-> w e. NN0 )")
    w3 = pf.s("syl3anc", [g3, y3, zt, i2])
    br3 = brfacts(pf, C3, g3, w3, y3, "w", "Y")
    e1 = pf.s("olcd", zt, f"( {C3} -> ( w = Y \\/ w {TG} Y ) )")
    ty3 = pf.s("adantr", ty, f"( {C3} -> ( NC1st ` Y ) = 0 )")
    e2 = pf.s("jca", [e1, ty3])
    e3 = pf.s("mpbird", [e2, br3])
    e4 = pf.s("jca", [d4, e3])
    e5 = pf.s("ex", e4)
    e6 = pf.s("eximdv", e5, f"( {C2} -> ( E. w ( X {RG} w /\\ w {TG} Y ) -> "
              f"{EX} ) )")
    e7 = pf.s("mpd", [c3, e6])
    fw = pf.s("ex", e7)
    # Backward.
    D = f"( {C} /\\ ( X G w /\\ w {LG} Y ) )"
    gD = pf.s("adantr", g, f"( {D} -> G e. V )")
    xD = pf.s("adantr", x, f"( {D} -> X e. NN0 )")
    tD = pf.s("adantr", t, f"( {D} -> ( NC1st ` X ) =/= 0 )")
    xg = pf.s("simprl", "", f"( {D} -> X G w )")
    zl = pf.s("simprr", "", f"( {D} -> w {LG} Y )")
    zy = nn0of(pf, D, gD, zl, "w", "Y")
    zD = pf.s("simpld", zy)
    yD = pf.s("simprd", zy)
    brz = brfacts(pf, D, gD, zD, yD, "w", "Y")
    f1 = pf.s("mpbid", [zl, brz])
    f2 = pf.s("simpld", f1)
    f3 = pf.s("simprd", f1)
    sz, _ = subw(pf, "z", "X", "( NC1st ` z ) =/= 0")
    f4 = pf.s("elrab", sz, f"( X e. {ZS} <-> ( X e. NN0 /\\ "
              "( NC1st ` X ) =/= 0 ) )")
    f5 = pf.s("jca", [xD, tD])
    f6 = pf.s("sylibr", [f5, f4])
    f7 = pf.s("jca", [f6, xg])
    xr = pf.s("sylibr", [f7, d2])
    rvD = pf.s("adantr", rv, f"( {D} -> ( {RG} e. _V /\\ Rel {RG} ) )")
    # Case w = Y.
    h1 = pf.s("breq2", "", f"( w = Y -> ( X {RG} w <-> X {RG} Y ) )")
    h2 = pf.s("syl5ibcom", [xr, h1], f"( {D} -> ( w = Y -> X {RG} Y ) )")
    i3 = pf.s("rtrclbr1", "", f"( ( ( {RG} e. _V /\\ Rel {RG} ) /\\ X {RG} Y ) "
              f"-> X {TG} Y )")
    h3 = pf.s("ex", pf.s("syl2anc", [
        pf.s("adantr", rvD, f"( ( {D} /\\ X {RG} Y ) -> "
             f"( {RG} e. _V /\\ Rel {RG} ) )"),
        pf.s("simpr", "", f"( ( {D} /\\ X {RG} Y ) -> X {RG} Y )"), i3]))
    h4 = pf.s("syld", [h2, h3])
    # Case w t* Y.
    i4 = pf.s("rtrclstepl", "", f"( ( ( {RG} e. _V /\\ Rel {RG} ) /\\ X {RG} w "
              f"/\\ w {TG} Y ) -> X {TG} Y )")
    k1 = pf.s("adantr", rvD, f"( ( {D} /\\ w {TG} Y ) -> "
              f"( {RG} e. _V /\\ Rel {RG} ) )")
    k2 = pf.s("adantr", xr, f"( ( {D} /\\ w {TG} Y ) -> X {RG} w )")
    k3 = pf.s("simpr", "", f"( ( {D} /\\ w {TG} Y ) -> w {TG} Y )")
    k4 = pf.s("ex", pf.s("syl3anc", [k1, k2, k3, i4]))
    m1 = pf.s("jaod", [h4, k4])
    m2 = pf.s("mpd", [f2, m1])
    m3 = pf.s("olcd", m2, f"( {D} -> ( X = Y \\/ X {TG} Y ) )")
    m4 = pf.s("jca", [m3, f3])
    brx = brfacts(pf, D, gD, xD, yD, "X", "Y")
    m5 = pf.s("mpbird", [m4, brx])
    m6 = pf.s("ex", m5)
    bw = pf.s("exlimdv", m6, f"( {C} -> ( {EX} -> X {LG} Y ) )")
    pf.s("impbid", [fw, bw], name="qed")
    return T(
        "stkwhilestep",
        "The loop ~ df-stkwhile at a stack with nonzero top makes one step "
        "of ` G ` and continues.",
        f"( {C} -> ( X {LG} Y <-> {EX} ) )", pf.steps,
        dv=["$d w z G $.", "$d w V $.", "$d w z X $.", "$d w Y $."],
    )


stkwhilestep = add(_stkwhilestep())

# ---------------------------------------------------------------------------
# The class ~ df-stkrec .

def stc(s):
    """The closure condition of ~ df-stkrec for ` s ` ."""
    return (f"( ( {INC} e. {s} /\\ {DEC} e. {s} /\\ {PSH} e. {s} ) /\\ "
            f"( ( NC2nd e. {s} /\\ {DUP} e. {s} ) /\\ ( {SWP} e. {s} /\\ "
            f"{ROT} e. {s} ) ) /\\ A. f e. {s} A. g e. {s} ( ( f o. g ) e. {s} "
            f"/\\ ( stkWhile ` f ) e. {s} ) )")


def stq(s, f="f", g="g"):
    return f"( ( {f} o. {g} ) e. {s} /\\ ( stkWhile ` {f} ) e. {s} )"


DVS = ["$d c f g s $."]


def _elstkrec():
    pf = Pf()
    pf.s("df-stkrec", "", f"StkRec = |^| {{ s | {stc('s')} }}", name="d")
    pf.s("eleq2i", "d", f"( A e. StkRec <-> A e. |^| {{ s | {stc('s')} }} )",
         name="e")
    pf.s("elintabg", "", f"( A e. V -> ( A e. |^| {{ s | {stc('s')} }} <-> "
         f"A. s ( {stc('s')} -> A e. s ) ) )", name="g")
    pf.s("bitrid", "e g", name="qed")
    return T(
        "elstkrec",
        "Membership in ` StkRec ` :  a set belongs to it if and only if it "
        "belongs to every class closed as in ~ df-stkrec .",
        f"( A e. V -> ( A e. StkRec <-> A. s ( {stc('s')} -> A e. s ) ) )",
        pf.steps, dv=DVS + ["$d A s $.", "$d V s $."],
    )


elstkrec = add(_elstkrec())


def _stkbase(label, a, what, sel):
    pf = Pf()
    if a == "NC2nd":
        pf.s("prlemnc2ex", "", name="x")
    else:
        pf.s("nn0ex", "", name="n")
        pf.s("mptex", "n", f"{a} e. _V", name="x")
    pf.s("elstkrec", "", f"( {a} e. _V -> ( {a} e. StkRec <-> "
         f"A. s ( {stc('s')} -> {a} e. s ) ) )", name="el")
    pf.s("ax-mp", "x el", name="el2")
    if sel[0] == "simp1":
        pf.s(sel[1], "", f"( {stc('s')} -> {a} e. s )", name="a")
    else:
        pf.s("simp2", "", f"( {stc('s')} -> ( ( NC2nd e. s /\\ {DUP} e. s ) "
             f"/\\ ( {SWP} e. s /\\ {ROT} e. s ) ) )", name="a0")
        pf.s(sel[1], "a0", name="a")
    pf.s("ax-gen", "a", f"A. s ( {stc('s')} -> {a} e. s )", name="g")
    pf.s("mpbir", "g el2", name="qed")
    return T(label, f"{what} is a stack program, see ~ df-stkrec .",
             f"{a} e. StkRec", pf.steps, dv=DVS)


stkrecinc = add(_stkbase("stkrecinc", INC, "Adding one to the top entry",
                         ("simp1", "simp11")))
stkrecdec = add(_stkbase("stkrecdec", DEC, "Subtracting one from the top "
                         "entry", ("simp1", "simp12")))
stkrecpush = add(_stkbase("stkrecpush", PSH, "Pushing a zero",
                          ("simp1", "simp13")))
stkrecpop = add(_stkbase("stkrecpop", POP, "Popping the top entry",
                         ("simp2", "simplld")))
stkrecdup = add(_stkbase("stkrecdup", DUP, "Duplicating the top entry",
                         ("simp2", "simplrd")))
stkrecswap = add(_stkbase("stkrecswap", SWP, "Exchanging the two top "
                          "entries", ("simp2", "simprld")))
stkrecrot = add(_stkbase("stkrecrot", ROT, "Moving the third entry to the "
                         "top", ("simp2", "simprrd")))


def _stkrecopcl():
    pf = Pf()
    ctx = "( F e. StkRec /\\ G e. StkRec )"
    ctx2 = f"( {ctx} /\\ {stc('s')} )"
    st = {}
    for v, ad in (("F", "adantlr"), ("G", "adantll")):
        a = pf.s("elstkrec", "", f"( {v} e. StkRec -> ( {v} e. StkRec <-> "
                 f"A. s ( {stc('s')} -> {v} e. s ) ) )")
        b = pf.s("ibi", a)
        c = pf.s("19.21bi", b, f"( {v} e. StkRec -> ( {stc('s')} -> "
                 f"{v} e. s ) )")
        d = pf.s("imp", c)
        st[v] = pf.s(ad, d, f"( {ctx2} -> {v} e. s )")
    q = f"A. f e. s A. g e. s {stq('s')}"
    cl = pf.s("simp3", "", f"( {stc('s')} -> {q} )")
    cl2 = pf.s("adantl", cl, f"( {ctx2} -> {q} )")
    j = pf.s("jca", [st["F"], st["G"]])
    s1, w1 = subw(pf, "f", "F", stq("s"))
    s2, w2 = subw(pf, "g", "G", w1)
    r = pf.s("rspc2va", [s1, s2], f"( ( ( F e. s /\\ G e. s ) /\\ {q} ) -> "
             f"{stq('s', 'F', 'G')} )")
    r2 = pf.s("syl2anc", [j, cl2, r])
    pf.s("ex", r2, name="qed")
    return T(
        "stkrecopcl",
        "Lemma for the closure of ` StkRec ` :  a class closed as in "
        "~ df-stkrec contains the composition of two members and the loop "
        "~ df-stkwhile of the first.",
        f"( {ctx} -> ( {stc('s')} -> {stq('s', 'F', 'G')} ) )",
        pf.steps, dv=DVS + ["$d f g s F $.", "$d f g s G $."],
    )


stkrecopcl = add(_stkrecopcl())


def _stkrecco():
    pf = Pf()
    ctx = "( F e. StkRec /\\ G e. StkRec )"
    x = "( F o. G )"
    o = pf.s("stkrecopcl", "", f"( {ctx} -> ( {stc('s')} -> "
             f"{stq('s', 'F', 'G')} ) )")
    o1 = pf.s("simpl", "", f"( {stq('s', 'F', 'G')} -> {x} e. s )")
    o2 = pf.s("syl6", [o, o1])
    o3 = pf.s("alrimiv", o2, f"( {ctx} -> A. s ( {stc('s')} -> {x} e. s ) )")
    fp = pf.s("simpl", "", f"( {ctx} -> F e. StkRec )")
    fx = pf.s("elexd", fp)
    gp = pf.s("simpr", "", f"( {ctx} -> G e. StkRec )")
    gx = pf.s("elexd", gp)
    cx = pf.s("coexg", "", f"( ( F e. _V /\\ G e. _V ) -> {x} e. _V )")
    cx2 = pf.s("syl2anc", [fx, gx, cx])
    el = pf.s("elstkrec", "", f"( {x} e. _V -> ( {x} e. StkRec <-> "
              f"A. s ( {stc('s')} -> {x} e. s ) ) )")
    el2 = pf.s("syl", [cx2, el])
    pf.s("mpbird", [o3, el2], name="qed")
    return T("stkrecco", "The composition of two stack programs is a stack "
             "program.", f"( {ctx} -> {x} e. StkRec )", pf.steps,
             dv=DVS + ["$d f g s F $.", "$d f g s G $."])


stkrecco = add(_stkrecco())


def _stkrecwhile():
    pf = Pf()
    x = "( stkWhile ` F )"
    o = pf.s("stkrecopcl", "", f"( ( F e. StkRec /\\ F e. StkRec ) -> "
             f"( {stc('s')} -> {stq('s', 'F', 'F')} ) )")
    o0 = pf.s("anidms", o)
    o1 = pf.s("simpr", "", f"( {stq('s', 'F', 'F')} -> {x} e. s )")
    o2 = pf.s("syl6", [o0, o1])
    o3 = pf.s("alrimiv", o2, f"( F e. StkRec -> A. s ( {stc('s')} -> "
              f"{x} e. s ) )")
    cx = pf.s("fvex", "", f"{x} e. _V")
    el = pf.s("elstkrec", "", f"( {x} e. _V -> ( {x} e. StkRec <-> "
              f"A. s ( {stc('s')} -> {x} e. s ) ) )")
    el2 = pf.s("ax-mp", [cx, el])
    pf.s("sylibr", [o3, el2], name="qed")
    return T("stkrecwhile", "The loop ~ df-stkwhile of a stack program is a "
             "stack program.", f"( F e. StkRec -> {x} e. StkRec )", pf.steps,
             dv=DVS + ["$d f g s F $."])


stkrecwhile = add(_stkrecwhile())


def _stkrecmin():
    pf = Pf()
    h, _ = subw(pf, "s", "S", stc("s"))
    el = pf.s("elabg", h, f"( S e. V -> ( S e. {{ s | {stc('s')} }} <-> "
              f"{stc('S')} ) )")
    b = pf.s("biimpar", el)
    i = pf.s("intss1", "", f"( S e. {{ s | {stc('s')} }} -> "
             f"|^| {{ s | {stc('s')} }} C_ S )")
    c = pf.s("syl", [b, i])
    d = pf.s("df-stkrec", "", f"StkRec = |^| {{ s | {stc('s')} }}")
    pf.s("eqsstrid", [d, c], name="qed")
    return T(
        "stkrecmin",
        "Minimality of ` StkRec ` :  it is contained in every set closed "
        "under the operations of ~ df-stkrec .",
        f"( ( S e. V /\\ {stc('S')} ) -> StkRec C_ S )", pf.steps,
        dv=DVS + ["$d f g s S $.", "$d s V $."],
    )


stkrecmin = add(_stkrecmin())

# ---------------------------------------------------------------------------
# Relational specifications of the operations.

def _stkbrmpt():
    pf = Pf()
    M = "( c e. NN0 |-> E )"
    pf.s("eqid", "", f"{M} = {M}", name="eq")
    pf.s("fnmpti", "ev eq", f"{M} Fn NN0", name="fn")
    pf.s("fnbrfvb", "", f"( ( {M} Fn NN0 /\\ X e. NN0 ) -> ( ( {M} ` X ) = Y "
         f"<-> X {M} Y ) )", name="fb")
    pf.s("mpan", "fn fb", name="fb2")
    pf.s("fvmpt", "h eq fv", f"( X e. NN0 -> ( {M} ` X ) = F )", name="v")
    pf.s("eqeq1d", "v", f"( X e. NN0 -> ( ( {M} ` X ) = Y <-> F = Y ) )",
         name="e1")
    pf.s("bitr3d", "fb2 e1", name="e2")
    pf.s("eqcom", "", "( F = Y <-> Y = F )", name="e3")
    pf.s("bitrdi", "e2 e3", name="qed")
    return T(
        "stkbrmpt",
        "The relation given by a mapping on the nonnegative integers, used "
        "for the operations of ~ df-stkrec .",
        f"( X e. NN0 -> ( X {M} Y <-> Y = F ) )", pf.steps,
        hyps=[("h", "( c = X -> E = F )"), ("ev", "E e. _V"),
              ("fv", "F e. _V")],
        dv=["$d c X $.", "$d c F $."],
    )


stkbrmpt = add(_stkbrmpt())


def mptspec(label, text, opcls, ants, tree, X, out, eqfn=None):
    """Relational specification of a mapping ` opcls ` at the stack ` X ` ."""
    pf = Pf()
    ctx = cj(tree)
    m = parse(opcls)
    # ( c e. NN0 |-> E )
    E = rends(m[4:]) if len(m) > 5 else rend(m[4])
    h, EX = sube(pf, "c", X, E)
    ev = pf.s("ovex", "", f"{E} e. _V")
    fv = pf.s("ovex", "", f"{EX} e. _V")
    b = pf.s("stkbrmpt", [h, ev, fv], f"( {X} e. NN0 -> ( {X} {opcls} Y <-> "
             f"Y = {EX} ) )")
    env = Env(pf, ctx)
    env.conj(tree)
    b2 = pf.s("syl", [env.nn0(X), b])
    if eqfn:
        eq = eqfn(pf, env, EX)
    else:
        eq, got = env.simp(EX)
        assert norm(got) == norm(out), (got, out)
    b3 = pf.s("eqeq2d", eq, f"( {ctx} -> ( Y = {EX} <-> Y = {out} ) )")
    pf.s("bitrd", [b2, b3], name="qed")
    return T(label, text, f"( {ctx} -> ( {X} {opcls} Y <-> Y = {out} ) )",
             pf.steps, dv=["$d c A $.", "$d c B $.", "$d c C $.",
                           "$d c R $."])


stkincbr = add(mptspec(
    "stkincbr", "The stack operation that adds one to the top entry.",
    INC, None, A(nn("A"), nn("R")), "( A NCPair R )",
    "( ( A + 1 ) NCPair R )"))
stkpushbr = add(mptspec(
    "stkpushbr", "The stack operation that pushes a zero.",
    PSH, None, nn("R"), "R", "( 0 NCPair R )",
    eqfn=lambda pf, env, EX: pf.s("eqidd", "", f"( {env.ctx} -> {EX} = {EX} )")))
stkdupbr = add(mptspec(
    "stkdupbr", "The stack operation that duplicates the top entry.",
    DUP, None, A(nn("A"), nn("R")), "( A NCPair R )",
    "( A NCPair ( A NCPair R ) )"))
stkswapbr = add(mptspec(
    "stkswapbr", "The stack operation that exchanges the two top entries.",
    SWP, None, A3(nn("A"), nn("B"), nn("R")), "( A NCPair ( B NCPair R ) )",
    "( B NCPair ( A NCPair R ) )"))
stkrotbr = add(mptspec(
    "stkrotbr", "The stack operation that moves the third entry to the top.",
    ROT, None, A(A(nn("A"), nn("B")), A(nn("C"), nn("R"))),
    "( A NCPair ( B NCPair ( C NCPair R ) ) )",
    "( C NCPair ( A NCPair ( B NCPair R ) ) )"))


def decif(pf, env, EX, top, mode):
    """Equality for the value of DEC: the if part and the rest part."""
    ctx = env.ctx
    X = f"( {top} NCPair R )"
    n1 = env.get(nn(top))
    r1 = env.get(nn("R"))
    i = pf.s("nc1stpair", "", f"( ( {top} e. NN0 /\\ R e. NN0 ) -> "
             f"( NC1st ` {X} ) = {top} )")
    t1 = pf.s("syl2anc", [n1, r1, i])
    i2 = pf.s("nc2ndpair", "", f"( ( {top} e. NN0 /\\ R e. NN0 ) -> "
              f"( NC2nd ` {X} ) = R )")
    t2 = pf.s("syl2anc", [n1, r1, i2])
    IF = f"if ( ( NC1st ` {X} ) = 0 , 0 , ( ( NC1st ` {X} ) - 1 ) )"
    if mode == "zero":
        c = pf.s("iftrue", "", f"( ( NC1st ` {X} ) = 0 -> {IF} = 0 )")
        e = pf.s("syl", [t1, c])
        res = "0"
    else:
        if mode == "suc":
            a = top[2:-6]
            pn = pf.s("nn0p1nn", "", f"( {a} e. NN0 -> {top} e. NN )")
            pn = pf.s("syl", [env.get(nn(a)), pn])
        else:
            pn = env.get(f"{top} e. NN")
        ne = pf.s("nnne0", "", f"( {top} e. NN -> {top} =/= 0 )")
        ne2 = pf.s("syl", [pn, ne])
        ne3 = pf.s("eqnetrd", [t1, ne2])
        c = pf.s("ifnefalse", "", f"( ( NC1st ` {X} ) =/= 0 -> {IF} = "
                 f"( ( NC1st ` {X} ) - 1 ) )")
        e0 = pf.s("syl", [ne3, c])
        e1 = pf.s("oveq1d", t1, f"( {ctx} -> ( ( NC1st ` {X} ) - 1 ) = "
                  f"( {top} - 1 ) )")
        e = pf.s("eqtrd", [e0, e1])
        res = f"( {top} - 1 )"
        if mode == "suc":
            a = top[2:-6]
            ca = pf.s("nn0cnd", env.get(nn(a)))
            c1 = pf.s("1cnd", "", f"( {ctx} -> 1 e. CC )")
            pc = pf.s("pncan", "", f"( ( {a} e. CC /\\ 1 e. CC ) -> "
                      f"( {top} - 1 ) = {a} )")
            e = pf.s("eqtrd", [e, pf.s("syl2anc", [ca, c1, pc])])
            res = a
    return pf.s("oveq12d", [e, t2], f"( {ctx} -> {EX} = ( {res} NCPair R ) )")


stkdecbr = add(mptspec(
    "stkdecbr", "The stack operation that subtracts one from the top entry, "
    "at a top entry ` ( A + 1 ) ` .",
    DEC, None, A(nn("A"), nn("R")), "( ( A + 1 ) NCPair R )",
    "( A NCPair R )",
    eqfn=lambda pf, env, EX: decif(pf, env, EX, "( A + 1 )", "suc")))
stkdecbrnn = add(mptspec(
    "stkdecbrnn", "The stack operation that subtracts one from the top "
    "entry, at a positive top entry.",
    DEC, None, A("A e. NN", nn("R")), "( A NCPair R )",
    "( ( A - 1 ) NCPair R )",
    eqfn=lambda pf, env, EX: decif(pf, env, EX, "A", "nn")))
stkdecbr0 = add(mptspec(
    "stkdecbr0", "The stack operation that subtracts one from the top entry "
    "does nothing at a top entry zero.",
    DEC, None, nn("R"), "( 0 NCPair R )", "( 0 NCPair R )",
    eqfn=lambda pf, env, EX: decif(pf, env, EX, "0", "zero")))


def _stkpopbr():
    pf = Pf()
    ctx = "( A e. NN0 /\\ R e. NN0 )"
    X = "( A NCPair R )"
    i = pf.s("nc2ndf", "", "NC2nd : NN0 --> NN0")
    fn = pf.s("ax-mp", [i, pf.s("ffn", "", "( NC2nd : NN0 --> NN0 -> "
                                   "NC2nd Fn NN0 )")])
    fb = pf.s("fnbrfvb", "", f"( ( NC2nd Fn NN0 /\\ {X} e. NN0 ) -> "
              f"( ( NC2nd ` {X} ) = Y <-> {X} NC2nd Y ) )")
    fb2 = pf.s("mpan", [fn, fb])
    cl = pf.s("ncpaircl", "", f"( {ctx} -> {X} e. NN0 )")
    b = pf.s("syl", [cl, fb2])
    v = pf.s("nc2ndpair", "", f"( {ctx} -> ( NC2nd ` {X} ) = R )")
    e1 = pf.s("eqeq1d", v, f"( {ctx} -> ( ( NC2nd ` {X} ) = Y <-> R = Y ) )")
    e2 = pf.s("bitr3d", [b, e1])
    e3 = pf.s("eqcom", "", "( R = Y <-> Y = R )")
    pf.s("bitrdi", [e2, e3], name="qed")
    return T("stkpopbr", "The stack operation that pops the top entry.",
             f"( {ctx} -> ( {X} NC2nd Y <-> Y = R ) )", pf.steps)


stkpopbr = add(_stkpopbr())


def _stkbrco(total):
    pf = Pf()
    if total:
        H = "( ph -> ( X R z <-> z = V ) )"
        lhs, rhs_ = "z = V", "V Q Y"
    else:
        H = "( ph -> ( X R z <-> ( ps /\\ z = V ) ) )"
        lhs, rhs_ = "( ps /\\ z = V )", "( ps /\\ V Q Y )"
    pf.s("brcog", "", "( ( X e. S /\\ Y e. U ) -> ( X ( Q o. R ) Y <-> "
         "E. z ( X R z /\\ z Q Y ) ) )", name="a0")
    pf.s("syl2anc", "h3 h4 a0", name="a")
    pf.s("anbi1d", "h1", f"( ph -> ( ( X R z /\\ z Q Y ) <-> "
         f"( {lhs} /\\ z Q Y ) ) )", name="b")
    pf.s("exbidv", "b", f"( ph -> ( E. z ( X R z /\\ z Q Y ) <-> "
         f"E. z ( {lhs} /\\ z Q Y ) ) )", name="c")
    pf.s("breq1", "", "( z = V -> ( z Q Y <-> V Q Y ) )", name="e1")
    pf.s("ceqsexgv", "e1", "( V e. W -> ( E. z ( z = V /\\ z Q Y ) <-> "
         "V Q Y ) )", name="e2")
    pf.s("syl", "h2 e2", name="e3")
    if total:
        pf.s("bitrd", "c e3", name="f")
    else:
        pf.s("anass", "", "( ( ( ps /\\ z = V ) /\\ z Q Y ) <-> "
             "( ps /\\ ( z = V /\\ z Q Y ) ) )", name="d1")
        pf.s("exbii", "d1", "( E. z ( ( ps /\\ z = V ) /\\ z Q Y ) <-> "
             "E. z ( ps /\\ ( z = V /\\ z Q Y ) ) )", name="d2")
        pf.s("19.42v", "", "( E. z ( ps /\\ ( z = V /\\ z Q Y ) ) <-> "
             "( ps /\\ E. z ( z = V /\\ z Q Y ) ) )", name="d3")
        pf.s("bitri", "d2 d3", name="d4")
        pf.s("bitrdi", "c d4", name="f1")
        pf.s("anbi2d", "e3", "( ph -> ( ( ps /\\ E. z ( z = V /\\ z Q Y ) ) "
             "<-> ( ps /\\ V Q Y ) ) )", name="e4")
        pf.s("bitrd", "f1 e4", name="f")
    pf.s("bitrd", "a f", name="qed")
    lab = "stkbrcot" if total else "stkbrco"
    text = ("Composition with a relation that has a functional "
            "specification, used to evaluate stack programs step by step.")
    if total:
        text = ("Composition with a relation that is a function at ` X ` , "
                "used to evaluate stack programs step by step, see "
                "~ stkbrco .")
    return T(lab, text, f"( ph -> ( X ( Q o. R ) Y <-> {rhs_} ) )",
             pf.steps, hyps=[("h1", H), ("h2", "( ph -> V e. W )"),
                             ("h3", "( ph -> X e. S )"),
                             ("h4", "( ph -> Y e. U )")],
             dv=["$d z ph $.", "$d z ps $.", "$d z Q $.", "$d z R $.",
                 "$d z S $.", "$d z U $.",
                 "$d z V $.", "$d z W $.", "$d z X $.", "$d z Y $."])


stkbrco = add(_stkbrco(False))
stkbrcot = add(_stkbrco(True))

# ---------------------------------------------------------------------------
# Induction and iteration.

def induct(pf, ph, n, k, phi, target, base, step):
    """Applies ~ nn0indd with the motive ` phi(v) ` ; returns a step
    ( ( ph /\\ target e. NN0 ) -> phi(target) ) ."""
    hs = []
    for v in ("0", k, f"( {k} + 1 )", target):
        h, got = subw(pf, n, v, phi(n))
        assert norm(got) == norm(phi(v)), (got, phi(v))
        hs.append(h)
    return pf.s("nn0indd", hs + [base, step])


def IT(a, n, S="S"):
    """The ` n ` -fold iterate of ` S ` at ` a ` ."""
    return (f"( seq 0 ( ( u e. _V , v e. _V |-> ( {S} ` u ) ) , "
            f"( NN0 X. {{ {a} }} ) ) ` {n} )")


def _stkitnn0():
    pf = Pf()
    PH = "( S e. ( NN0 ^pm NN0 ) /\\ A e. V )"
    phi = lambda v: f"( {IT('A', v)} e. NN0 -> A e. NN0 )"
    a = pf.s("simpr", "", f"( {PH} -> A e. V )")
    i = pf.s("priterval0", "", f"( A e. V -> {IT('A', '0')} = A )")
    b = pf.s("syl", [a, i])
    c = pf.s("eleq1d", b, f"( {PH} -> ( {IT('A', '0')} e. NN0 <-> "
             "A e. NN0 ) )")
    base = pf.s("biimpd", c)
    E = f"( ( {PH} /\\ k e. NN0 ) /\\ {phi('k')} )"
    k1 = pf.s("simplr", "", f"( {E} -> k e. NN0 )")
    v1 = pf.s("pritervalsuc", "", f"( k e. NN0 -> {IT('A', '( k + 1 )')} = "
              f"( S ` {IT('A', 'k')} ) )")
    v2 = pf.s("syl", [k1, v1])
    v3 = pf.s("eleq1d", v2, f"( {E} -> ( {IT('A', '( k + 1 )')} e. NN0 <-> "
              f"( S ` {IT('A', 'k')} ) e. NN0 ) )")
    sp = pf.s("simpll", "", f"( {E} -> {PH} )")
    sp2 = pf.s("simpld", sp)
    w1 = pf.s("prlempmeldm", "", f"( S e. ( NN0 ^pm NN0 ) -> ( {IT('A', 'k')} "
              f"e. dom S <-> ( S ` {IT('A', 'k')} ) e. NN0 ) )")
    w2 = pf.s("syl", [sp2, w1])
    w3 = pf.s("bitr4d", [v3, w2])
    w4 = pf.s("biimpd", w3)
    d1 = pf.s("elpmi", "", "( S e. ( NN0 ^pm NN0 ) -> ( S : dom S --> NN0 "
              "/\\ dom S C_ NN0 ) )")
    d2 = pf.s("simprd", d1)
    d3 = pf.s("syl", [sp2, d2])
    d4 = pf.s("ssel", "", f"( dom S C_ NN0 -> ( {IT('A', 'k')} e. dom S -> "
              f"{IT('A', 'k')} e. NN0 ) )")
    d5 = pf.s("syl", [d3, d4])
    ih = pf.s("simpr", "", f"( {E} -> {phi('k')} )")
    e1 = pf.s("syld", [w4, d5])
    step = pf.s("syld", [e1, ih])
    ind = induct(pf, PH, "n", "k", phi, "K", base, step)
    pf.s("3impa", ind, name="qed")
    return T(
        "stkitnn0",
        "If an iterate of a partial function on ` NN0 ` at ` A ` is a "
        "nonnegative integer, then so is ` A ` .  The iterate is written as "
        "in ~ priterval0 .",
        f"( ( S e. ( NN0 ^pm NN0 ) /\\ A e. V /\\ K e. NN0 ) -> "
        f"( {IT('A', 'K')} e. NN0 -> A e. NN0 ) )",
        pf.steps, dv=["$d u v S $.", "$d k n A $.", "$d k n K $.",
                      "$d k n S $.", "$d k n V $.", "$d k n u v $."],
    )


stkitnn0 = add(_stkitnn0())


def _stkitsh():
    pf = Pf()
    C = "( A e. V /\\ K e. NN0 )"
    i1 = pf.s("priteradd", "", f"( ( K e. NN0 /\\ 1 e. NN0 ) -> "
              f"{IT('A', '( K + 1 )')} = {IT(IT('A', '1'), 'K')} )")
    k = pf.s("simpr", "", f"( {C} -> K e. NN0 )")
    o = pf.s("a1i", pf.s("1nn0", ""), f"( {C} -> 1 e. NN0 )")
    i2 = pf.s("syl2anc", [k, o, i1])
    j1 = pf.s("pritervalsuc", "", f"( 0 e. NN0 -> {IT('A', '( 0 + 1 )')} = "
              f"( S ` {IT('A', '0')} ) )")
    j2 = pf.s("ax-mp", [pf.s("0nn0", ""), j1])
    j3 = pf.s("fveq2i", pf.s("0p1e1", ""), f"{IT('A', '( 0 + 1 )')} = "
              f"{IT('A', '1')}")
    j4 = pf.s("eqtr3i", [j3, j2])
    j5 = pf.s("priterval0", "", f"( A e. V -> {IT('A', '0')} = A )")
    j6 = pf.s("fveq2d", j5, f"( A e. V -> ( S ` {IT('A', '0')} ) = "
              "( S ` A ) )")
    j7 = pf.s("eqtrid", [j4, j6])
    j8 = pf.s("adantr", j7, f"( {C} -> {IT('A', '1')} = ( S ` A ) )")
    j9, _ = rwe(pf, C, j8, IT("A", "1"), "( S ` A )", IT(IT("A", "1"), "K"))
    pf.s("eqtrd", [i2, j9], name="qed")
    return T(
        "stkitsh",
        "The ` ( K + 1 ) ` -fold iterate at ` A ` is the ` K ` -fold "
        "iterate at ` ( S `` A ) ` , see ~ priteradd .",
        f"( {C} -> {IT('A', '( K + 1 )')} = {IT('( S ` A )', 'K')} )",
        pf.steps, dv=["$d u v S $."],
    )


stkitsh = add(_stkitsh())


def _stkwhilerel():
    pf = Pf()
    a = pf.s("stkwhiless", "", f"( G e. _V -> {LG} C_ ( NN0 X. NN0 ) )")
    b = pf.s("relxp", "", "Rel ( NN0 X. NN0 )")
    c = pf.s("relss", "", f"( {LG} C_ ( NN0 X. NN0 ) -> ( Rel ( NN0 X. NN0 ) "
             f"-> Rel {LG} ) )")
    d = pf.s("mpi", [b, c])
    e = pf.s("syl", [a, d])
    f = pf.s("fvprc", "", f"( -. G e. _V -> {LG} = (/) )")
    g = pf.s("releq", "", f"( {LG} = (/) -> ( Rel {LG} <-> Rel (/) ) )")
    h = pf.s("syl", [f, g])
    i = pf.s("mpbiri", [pf.s("rel0", ""), h])
    pf.s("pm2.61i", [e, i], name="qed")
    return T("stkwhilerel", "The loop ~ df-stkwhile is a relation.",
             f"Rel {LG}", pf.steps)


stkwhilerel = add(_stkwhilerel())


def upgradeY(pf, ctx, sall, X, R, relref, C, V, t="t"):
    """From ( ctx -> A. t ( X R t <-> ( C /\\ t = V ) ) ) get the same for a
    class ` Y ` .  ` relref ` proves Rel R .  ` C ` may be None ."""
    def body(y):
        return f"( {X} {R} {y} <-> {rhs(C, y, V)} )"
    h, got = subw(pf, t, "Y", body(t))
    assert norm(got) == norm(body("Y")), got
    s2 = pf.s("spcgv", h, f"( Y e. _V -> ( A. {t} {body(t)} -> {body('Y')} ) )")
    s3 = pf.s("com12", s2)
    s4 = pf.s("syl", [sall, s3])
    rl = pf.s(relref[0], relref[1], f"Rel {R}")
    b1 = pf.s("brrelex2i", rl, f"( {X} {R} Y -> Y e. _V )")
    b2 = pf.s("a1i", b1, f"( {ctx} -> ( {X} {R} Y -> Y e. _V ) )")
    e1 = pf.s("eleq1", "", f"( Y = {V} -> ( Y e. _V <-> {V} e. _V ) )")
    e2 = pf.s("mpbiri", [pf.s("ovex", "", f"{V} e. _V"), e1])
    if C:
        e2 = pf.s("adantl", e2, f"( {rhs(C, 'Y', V)} -> Y e. _V )")
    e3 = pf.s("a1i", e2, f"( {ctx} -> ( {rhs(C, 'Y', V)} -> Y e. _V ) )")
    return pf.s("pm5.21ndd", [b2, e3, s4])


def _stkfor():
    pf = Pf()
    L = LG
    PH = "ph"
    rhsn = lambda a, n, t: (f"( {IT(a, n)} e. NN0 /\\ {t} = "
                            f"( 0 NCPair {IT(a, n)} ) )")
    psi = lambda n, a, t: f"( ( {n} NCPair {a} ) {L} {t} <-> {rhsn(a, n, t)} )"
    phi = lambda n: f"A. a e. NN0 A. t {psi(n, 'a', 't')}"
    # Base.
    B0 = "( ph /\\ a e. NN0 )"
    env = Env(pf, B0)
    env.conj(A("ph", nn("a")))
    g0 = pf.s("adantr", "h1", f"( {B0} -> G e. V )")
    X0 = "( 0 NCPair a )"
    x0 = env.nn0(X0)
    t0 = pf.s("nc1stpair", "", f"( ( 0 e. NN0 /\\ a e. NN0 ) -> "
              f"( NC1st ` {X0} ) = 0 )")
    t0 = pf.s("syl2anc", [env.nn0("0"), env.nn0("a"), t0])
    w0 = pf.s("stkwhile0", "", f"( ( G e. V /\\ {X0} e. NN0 /\\ "
              f"( NC1st ` {X0} ) = 0 ) -> ( {X0} {L} t <-> t = {X0} ) )")
    w0 = pf.s("syl3anc", [g0, x0, t0, w0])
    i0 = pf.s("priterval0", "", f"( a e. NN0 -> {IT('a', '0')} = a )")
    i0 = pf.s("syl", [env.nn0("a"), i0])
    r0, got = rw(pf, B0, i0, IT("a", "0"), "a", rhsn("a", "0", "t"))
    ib = pf.s("ibar", "", f"( a e. NN0 -> ( t = {X0} <-> ( a e. NN0 /\\ "
              f"t = {X0} ) ) )")
    ib = pf.s("syl", [env.nn0("a"), ib])
    c0 = pf.s("bitrd", [w0, ib])
    c1 = pf.s("bitr4d", [c0, r0])
    c2 = pf.s("alrimiv", c1, f"( {B0} -> A. t {psi('0', 'a', 't')} )")
    base = pf.s("ralrimiva", c2, f"( ph -> {phi('0')} )")
    # Step.
    E1 = f"( ( ph /\\ k e. NN0 ) /\\ {phi('k')} )"
    E2 = f"( {E1} /\\ s e. NN0 )"
    env = Env(pf, E2)
    env.conj(A(A(A("ph", nn("k")), phi("k")), nn("s")))
    p2 = env.get("ph")
    g2 = pf.s("syl", [p2, "h1"])
    sp = pf.s("syl", [p2, "h2"])
    env.add("S e. ( NN0 ^pm NN0 )", sp)
    X = "( ( k + 1 ) NCPair s )"
    V = "( k NCPair ( S ` s ) )"
    x2 = env.nn0(X)
    tx = pf.s("nc1stpair", "", f"( ( ( k + 1 ) e. NN0 /\\ s e. NN0 ) -> "
              f"( NC1st ` {X} ) = ( k + 1 ) )")
    tx = pf.s("syl2anc", [env.nn0("( k + 1 )"), env.nn0("s"), tx])
    pn = pf.s("nn0p1nn", "", "( k e. NN0 -> ( k + 1 ) e. NN )")
    pn = pf.s("syl", [env.nn0("k"), pn])
    ne = pf.s("nnne0", "", "( ( k + 1 ) e. NN -> ( k + 1 ) =/= 0 )")
    ne = pf.s("syl", [pn, ne])
    tx2 = pf.s("eqnetrd", [tx, ne])
    a1 = pf.s("stkwhilestep", "", f"( ( G e. V /\\ {X} e. NN0 /\\ "
              f"( NC1st ` {X} ) =/= 0 ) -> ( {X} {L} w <-> "
              f"E. y ( {X} G y /\\ y {L} w ) ) )")
    a1 = pf.s("syl3anc", [g2, x2, tx2, a1])
    hc = pf.s("jca", [p2, pf.s("jca", [env.nn0("k"), env.nn0("s")])])
    h3 = pf.s("syl", [hc, "h3"])
    b = pf.s("anbi1d", h3, f"( {E2} -> ( ( {X} G y /\\ y {L} w ) <-> "
             f"( ( s e. dom S /\\ y = {V} ) /\\ y {L} w ) ) )")
    c = pf.s("exbidv", b, f"( {E2} -> ( E. y ( {X} G y /\\ y {L} w ) <-> "
             f"E. y ( ( s e. dom S /\\ y = {V} ) /\\ y {L} w ) ) )")
    d1 = pf.s("anass", "", f"( ( ( s e. dom S /\\ y = {V} ) /\\ y {L} w ) "
              f"<-> ( s e. dom S /\\ ( y = {V} /\\ y {L} w ) ) )")
    d2 = pf.s("exbii", d1, f"( E. y ( ( s e. dom S /\\ y = {V} ) /\\ "
              f"y {L} w ) <-> E. y ( s e. dom S /\\ ( y = {V} /\\ "
              f"y {L} w ) ) )")
    d3 = pf.s("19.42v", "", f"( E. y ( s e. dom S /\\ ( y = {V} /\\ "
              f"y {L} w ) ) <-> ( s e. dom S /\\ E. y ( y = {V} /\\ "
              f"y {L} w ) ) )")
    d4 = pf.s("bitri", [d2, d3])
    e1 = pf.s("breq1", "", f"( y = {V} -> ( y {L} w <-> {V} {L} w ) )")
    e2 = pf.s("ceqsexv", [pf.s("ovex", "", f"{V} e. _V"), e1])
    e3 = pf.s("anbi2i", e2, f"( ( s e. dom S /\\ E. y ( y = {V} /\\ "
              f"y {L} w ) ) <-> ( s e. dom S /\\ {V} {L} w ) )")
    f1 = pf.s("bitrdi", [c, d4])
    f2 = pf.s("bitrdi", [f1, e3])
    a2 = pf.s("bitrd", [a1, f2])
    env3 = env.ext("s e. dom S")
    sv = env3.nn0("( S ` s )")
    ih = env3.get(phi("k"))
    hs, got = subw(pf, "a", "( S ` s )", f"A. t {psi('k', 'a', 't')}")
    rs = pf.s("rspcv", hs, f"( ( S ` s ) e. NN0 -> ( {phi('k')} -> {got} ) )")
    rs2 = pf.s("sylc", [sv, ih, rs])
    hw, _ = subw(pf, "t", "w", psi('k', '( S ` s )', 't'))
    sv2 = pf.s("spvv", hw, f"( A. t {psi('k', '( S ` s )', 't')} -> "
               f"{psi('k', '( S ` s )', 'w')} )")
    rs3 = pf.s("syl", [rs2, sv2])
    a4 = pf.s("pm5.32da", rs3)
    a3 = pf.s("bitrd", [a2, a4])
    e = pf.s("stkitsh", "", f"( ( s e. NN0 /\\ k e. NN0 ) -> "
             f"{IT('s', '( k + 1 )')} = {IT('( S ` s )', 'k')} )")
    e = pf.s("syl2anc", [env.nn0("s"), env.nn0("k"), e])
    r5, got = rw(pf, E2, e, IT("s", "( k + 1 )"), IT("( S ` s )", "k"),
                 rhsn("s", "( k + 1 )", "w"))
    q1 = pf.s("stkitnn0", "", f"( ( S e. ( NN0 ^pm NN0 ) /\\ ( S ` s ) e. _V "
              f"/\\ k e. NN0 ) -> ( {IT('( S ` s )', 'k')} e. NN0 -> "
              "( S ` s ) e. NN0 ) )")
    fv = pf.s("a1i", pf.s("fvex", "", "( S ` s ) e. _V"),
              f"( {E2} -> ( S ` s ) e. _V )")
    q1 = pf.s("syl3anc", [sp, fv, env.nn0("k"), q1])
    q2 = pf.s("prlempmeldm", "", "( S e. ( NN0 ^pm NN0 ) -> ( s e. dom S <-> "
              "( S ` s ) e. NN0 ) )")
    q2 = pf.s("syl", [sp, q2])
    q3 = pf.s("biimprd", q2)
    q4 = pf.s("syld", [q1, q3])
    q5 = pf.s("adantrd", q4, f"( {E2} -> ( {rhsn('( S ` s )', 'k', 'w')} -> "
              "s e. dom S ) )")
    q6 = pf.s("pm4.71rd", q5)
    a5 = pf.s("bitrd", [r5, q6])
    a6 = pf.s("bitr4d", [a3, a5])
    al = pf.s("alrimiv", a6, f"( {E2} -> A. w {psi('( k + 1 )', 's', 'w')} )")
    ra = pf.s("ralrimiva", al, f"( {E1} -> A. s e. NN0 A. w "
              f"{psi('( k + 1 )', 's', 'w')} )")
    hq, _ = subw(pf, "w", "t", psi('( k + 1 )', 's', 'w'))
    cq = pf.s("cbvalvw", hq, f"( A. w {psi('( k + 1 )', 's', 'w')} <-> "
              f"A. t {psi('( k + 1 )', 's', 't')} )")
    cr = pf.s("ralbii", cq, f"( A. s e. NN0 A. w {psi('( k + 1 )', 's', 'w')} "
              f"<-> A. s e. NN0 A. t {psi('( k + 1 )', 's', 't')} )")
    hc, got = subw(pf, "s", "a", f"A. t {psi('( k + 1 )', 's', 't')}")
    cb = pf.s("cbvralvw", hc, f"( A. s e. NN0 A. t {psi('( k + 1 )', 's', 't')} "
              f"<-> {phi('( k + 1 )')} )")
    step = pf.s("sylib", [ra, pf.s("bitri", [cr, cb])])
    ind = induct(pf, "ph", "n", "k", phi, "K", base, step)
    F0 = "( ph /\\ ( K e. NN0 /\\ A e. NN0 ) )"
    f1 = pf.s("simpl", "", f"( {F0} -> ph )")
    f2 = pf.s("simprl", "", f"( {F0} -> K e. NN0 )")
    f3 = pf.s("simprr", "", f"( {F0} -> A e. NN0 )")
    f4 = pf.s("syl2anc", [f1, f2, ind])
    hA, got = subw(pf, "a", "A", f"A. t {psi('K', 'a', 't')}")
    f5 = pf.s("rspcv", hA, f"( A e. NN0 -> ( {phi('K')} -> {got} ) )")
    f6 = pf.s("sylc", [f3, f4, f5])
    up = upgradeY(pf, F0, f6, "( K NCPair A )", L, ("stkwhilerel", ""),
                  f"{IT('A', 'K')} e. NN0", f"( 0 NCPair {IT('A', 'K')} )")
    pf.steps[-1] = ("qed",) + pf.steps[-1][1:]
    return T(
        "stkfor",
        "A counting loop of stack programs:  if one step of ` G ` decreases "
        "a positive top entry by one and applies the partial function ` S ` "
        "to the rest of the stack, then the loop ~ df-stkwhile applies the "
        "iterate of ` S ` as many times as the top entry says, and is "
        "undefined if some iterate is undefined.",
        f"( {F0} -> ( ( K NCPair A ) {L} Y <-> {rhsn('A', 'K', 'Y')} ) )",
        pf.steps,
        hyps=[("h1", "( ph -> G e. V )"),
              ("h2", "( ph -> S e. ( NN0 ^pm NN0 ) )"),
              ("h3", "( ( ph /\\ ( k e. NN0 /\\ s e. NN0 ) ) -> ( ( ( k + 1 ) "
               "NCPair s ) G y <-> ( s e. dom S /\\ y = ( k NCPair "
               "( S ` s ) ) ) ) )")],
        dv=["$d u v S $."], free=("k", "s", "y"),
    )


stkfor = add(_stkfor())


def _stkfort():
    pf = Pf()
    F0 = "( ph /\\ ( K e. NN0 /\\ A e. NN0 ) )"
    C = "( ph /\\ ( k e. NN0 /\\ s e. NN0 ) )"
    V = "( k NCPair ( S ` s ) )"
    p2 = pf.s("syl", ["h2", pf.s("prlemfpm", "", "( S : NN0 --> NN0 -> "
                                 "S e. ( NN0 ^pm NN0 ) )")])
    d1 = pf.s("fdm", "", "( S : NN0 --> NN0 -> dom S = NN0 )")
    d2 = pf.s("syl", ["h2", d1])
    d3 = pf.s("eleq2d", d2, "( ph -> ( s e. dom S <-> s e. NN0 ) )")
    d4 = pf.s("adantr", d3, f"( {C} -> ( s e. dom S <-> s e. NN0 ) )")
    d5 = pf.s("simprr", "", f"( {C} -> s e. NN0 )")
    d6 = pf.s("mpbird", [d5, d4])
    ib = pf.s("biantrurd", d6, f"( {C} -> ( y = {V} <-> ( s e. dom S /\\ "
              f"y = {V} ) ) )")
    h3 = pf.s("bitrd", ["h3", ib])
    f = pf.s("stkfor", ["h1", p2, h3], f"( {F0} -> ( ( K NCPair A ) {LG} Y "
             f"<-> ( {IT('A', 'K')} e. NN0 /\\ Y = ( 0 NCPair {IT('A', 'K')} ) ) ) )")
    a = pf.s("simpl", "", f"( {F0} -> ph )")
    sf = pf.s("syl", [a, "h2"])
    ka = pf.s("simprl", "", f"( {F0} -> K e. NN0 )")
    aa = pf.s("simprr", "", f"( {F0} -> A e. NN0 )")
    c = pf.s("pritercl", "", f"( ( S : NN0 --> NN0 /\\ A e. NN0 /\\ K e. NN0 ) "
             f"-> {IT('A', 'K')} e. NN0 )")
    c2 = pf.s("syl3anc", [sf, aa, ka, c])
    b = pf.s("biantrurd", c2, f"( {F0} -> ( Y = ( 0 NCPair {IT('A', 'K')} ) <-> "
             f"( {IT('A', 'K')} e. NN0 /\\ Y = ( 0 NCPair {IT('A', 'K')} ) ) ) )")
    pf.s("bitr4d", [f, b], name="qed")
    return T(
        "stkfort",
        "A counting loop of stack programs with a total step, see ~ stkfor .",
        f"( {F0} -> ( ( K NCPair A ) {LG} Y <-> Y = ( 0 NCPair {IT('A', 'K')} ) ) )",
        pf.steps,
        hyps=[("h1", "( ph -> G e. V )"),
              ("h2", "( ph -> S : NN0 --> NN0 )"),
              ("h3", f"( {C} -> ( ( ( k + 1 ) NCPair s ) G y <-> y = {V} ) )")],
        dv=["$d u v S $."], free=("k", "s", "y"),
    )


stkfort = add(_stkfort())


def _stkeqrel():
    pf = Pf()
    out = {}
    for P, h, d in (("P", "e1", "e3"), ("Q", "e2", "e4")):
        a = pf.s("adantr", h, f"( ( ph /\\ x {P} y ) -> Rel {P} )")
        b = pf.s("simpr", "", f"( ( ph /\\ x {P} y ) -> x {P} y )")
        c = pf.s("releldm", "", f"( ( Rel {P} /\\ x {P} y ) -> x e. dom {P} )")
        e = pf.s("ex", pf.s("syl2anc", [a, b, c]))
        g = pf.s("sseld", d, f"( ph -> ( x e. dom {P} -> x e. NN0 ) )")
        i = pf.s("syld", [e, g])
        j = pf.s("con3d", i)
        out[P] = pf.s("imp", j)
    b = pf.s("2falsed", [out["P"], out["Q"]])
    c = pf.s("pm2.61dan", ["e5", b])
    pf.s("eqbrrdv", ["e1", "e2", c], name="qed")
    return T(
        "stkeqrel",
        "Two relations on stacks are equal if they agree on stacks, that "
        "is on nonnegative integers.",
        "( ph -> P = Q )", pf.steps,
        hyps=[("e1", "( ph -> Rel P )"), ("e2", "( ph -> Rel Q )"),
              ("e3", "( ph -> dom P C_ NN0 )"),
              ("e4", "( ph -> dom Q C_ NN0 )"),
              ("e5", "( ( ph /\\ x e. NN0 ) -> ( x P y <-> x Q y ) )")],
        free=("x", "y"),
    )


stkeqrel = add(_stkeqrel())


def _stkwhiledmss():
    pf = Pf()
    a = pf.s("stkwhiless", "", f"( G e. _V -> {LG} C_ ( NN0 X. NN0 ) )")
    b = pf.s("dmss", "", f"( {LG} C_ ( NN0 X. NN0 ) -> dom {LG} C_ "
             "dom ( NN0 X. NN0 ) )")
    c = pf.s("syl", [a, b])
    d = pf.s("dmxpss", "", "dom ( NN0 X. NN0 ) C_ NN0")
    e = pf.s("sstrdi", [c, d])
    f = pf.s("fvprc", "", f"( -. G e. _V -> {LG} = (/) )")
    g = pf.s("dmeqd", f, f"( -. G e. _V -> dom {LG} = dom (/) )")
    h = pf.s("dm0", "")
    i = pf.s("eqtrdi", [g, h])
    j = pf.s("0ss", "", "(/) C_ NN0")
    k = pf.s("eqsstrdi", [i, j])
    pf.s("pm2.61i", [e, k], name="qed")
    return T("stkwhiledmss", "The domain of a loop ~ df-stkwhile consists "
             "of stacks, that is of nonnegative integers.",
             f"dom {LG} C_ NN0", pf.steps)


stkwhiledmss = add(_stkwhiledmss())

# ---------------------------------------------------------------------------
# Programs: membership, domains and evaluation.

MEMS = {INC: "stkrecinc", DEC: "stkrecdec", PSH: "stkrecpush",
        "NC2nd": "stkrecpop", DUP: "stkrecdup", SWP: "stkrecswap",
        ROT: "stkrecrot"}
MEMS = {norm(k): v for k, v in MEMS.items()}


def memstep(pf, cls):
    """Step ( cls e. StkRec ) for a program built from known members."""
    cls = norm(cls)
    if cls in MEMS:
        return pf.s(MEMS[cls], "", f"{cls} e. StkRec")
    n = parse(cls)
    if isinstance(n, list) and len(n) == 3 and n[1] == "o.":
        a, b = rend(n[0]), rend(n[2])
        sa, sb = memstep(pf, a), memstep(pf, b)
        i = pf.s("stkrecco", "", f"( ( {a} e. StkRec /\\ {b} e. StkRec ) -> "
                 f"{cls} e. StkRec )")
        return pf.s("mp2an", [sa, sb, i])
    if isinstance(n, list) and len(n) == 3 and n[0] == "stkWhile":
        g = rend(n[2])
        sg = memstep(pf, g)
        i = pf.s("stkrecwhile", "", f"( {g} e. StkRec -> {cls} e. StkRec )")
        return pf.s("ax-mp", [sg, i])
    raise ValueError("memstep: unknown " + cls)


def domstep(pf, cls):
    """Step ( dom cls C_ NN0 ) ."""
    cls = norm(cls)
    n = parse(cls)
    if cls == "NC2nd":
        a = pf.s("fdm", "", "( NC2nd : NN0 --> NN0 -> dom NC2nd = NN0 )")
        b = pf.s("ax-mp", [pf.s("nc2ndf", ""), a])
        return pf.s("eqimssi", b)
    if isinstance(n, list) and n[0] == "c" and n[1] == "e.":
        e = pf.s("eqid", "", f"{cls} = {cls}")
        return pf.s("dmmptss", e, f"dom {cls} C_ NN0")
    if isinstance(n, list) and len(n) == 3 and n[1] == "o.":
        a, b = rend(n[0]), rend(n[2])
        i = pf.s("dmcoss", "", f"dom {cls} C_ dom {b}")
        return pf.s("sstri", [i, domstep(pf, b)])
    if isinstance(n, list) and len(n) == 3 and n[0] == "stkWhile":
        return pf.s("stkwhiledmss", "", f"dom {cls} C_ NN0")
    raise ValueError("domstep: unknown " + cls)


def relstep(pf, cls):
    """Step ( Rel cls ) ."""
    cls = norm(cls)
    n = parse(cls)
    if isinstance(n, list) and len(n) == 3 and n[1] == "o.":
        return pf.s("relco", "", f"Rel {cls}")
    if isinstance(n, list) and len(n) == 3 and n[0] == "stkWhile":
        return pf.s("stkwhilerel", "", f"Rel {cls}")
    if isinstance(n, list) and n[0] == "c" and n[1] == "e.":
        f = pf.s("funmpt", "", f"Fun {cls}")
        return pf.s("funrel", f, f"Rel {cls}") if False else \
            pf.s("ax-mp", [f, pf.s("funrel", "", f"( Fun {cls} -> Rel {cls} )")])
    raise ValueError("relstep: unknown " + cls)


def decomp(env, x, depth):
    """Step ( ctx -> x = D ) with D the decomposition of ` x ` into
    ` depth ` entries; returns ( step , D , Stk )."""
    pf = env.pf
    ents = []
    cur = x
    eqs = []
    for i in range(depth):
        ents.append(f"( NC1st ` {cur} )")
        nxt = f"( NC2nd ` {cur} )"
        a = pf.s("ncpair1st2nd", "", f"( {cur} e. NN0 -> ( ( NC1st ` {cur} ) "
                 f"NCPair ( NC2nd ` {cur} ) ) = {cur} )")
        b = pf.s("syl", [env.nn0(cur), a])
        eqs.append((cur, pf.s("eqcomd", b)))
        cur = nxt
    stk = Stk(ents, cur)
    # Combine: x = ( e0 NCPair NC2nd x ) , NC2nd x = ( e1 NCPair ... ) ...
    D = str(stk)
    total = None
    acc = f"( {ents[0]} NCPair ( NC2nd ` {x} ) )"
    total = eqs[0][1]
    for i in range(1, depth):
        old, st = eqs[i]
        s2, acc2 = rwe(pf, env.ctx, st, old, f"( {ents[i]} NCPair "
                       f"( NC2nd ` {old} ) )", acc)
        total = pf.s("eqtrd", [total, s2])
        acc = acc2
    assert norm(acc) == norm(D), (acc, D)
    return total, D, stk


def setc(pf, e):
    """Closed step ( e e. _V ) ."""
    if len(e.split()) == 1 and e[0].islower():
        return pf.s("vex", "", f"{e} e. _V")
    n = parse(e)
    if isinstance(n, list) and len(n) == 3 and isinstance(n[1], str):
        return pf.s("fvex" if n[1] == "`" else "ovex", "", f"{e} e. _V")
    raise ValueError("setc: " + e)


def mptval(pf, env, M, X):
    """Step ( ctx -> ( M ` X ) = E[X] ) for an mpt ` M ` over ` c ` ."""
    m = parse(M)
    E = rends(m[4:]) if len(m) > 5 else rend(m[4])
    h, EX = sube(pf, "c", X, E)
    st = pf.s("fvmptd3", [pf.s("eqid", "", f"{M} = {M}"), h, env.nn0(X),
                          env.get(f"{EX} e. _V")],
              f"( {env.ctx} -> ( {M} ` {X} ) = {EX} )")
    return st, EX


def progeq(label, text, M, ops, depth, eqfn=None):
    """Proves ` M e. StkRec ` for an mpt ` M ` computed by ` comp(ops) ` ."""
    pf = Pf()
    P = comp(ops)
    m1 = memstep(pf, P)
    rp = pf.s("a1i", relstep(pf, P), f"( T. -> Rel {P} )")
    rm = pf.s("a1i", relstep(pf, M), f"( T. -> Rel {M} )")
    dp = pf.s("a1i", domstep(pf, P), f"( T. -> dom {P} C_ NN0 )")
    dm = pf.s("a1i", domstep(pf, M), f"( T. -> dom {M} C_ NN0 )")
    ctx = "( T. /\\ x e. NN0 )"
    env = Env(pf, ctx)
    env.conj(A("T.", nn("x")))
    dec, D, stk = decomp(env, "x", depth)
    r1, _ = rw(pf, ctx, dec, "x", D, f"x {P} y")
    ch, phi, out = chain(env, ops, stk, "y")
    m = parse(M)
    E = rends(m[4:]) if len(m) > 5 else rend(m[4])
    h, EX = sube(pf, "c", "x", E)
    b = pf.s("stkbrmpt", [h, pf.s("ovex", "", f"{E} e. _V"),
                          pf.s("ovex", "", f"{EX} e. _V")],
             f"( x e. NN0 -> ( x {M} y <-> y = {EX} ) )")
    b2 = pf.s("syl", [env.nn0("x"), b])
    if norm(str(out)) == norm(EX):
        c = pf.s("bitrd", [r1, ch])
    else:
        e = eqfn(pf, env, str(out), EX)
        e2 = pf.s("eqeq2d", e, f"( {ctx} -> ( y = {out} <-> y = {EX} ) )")
        c = pf.s("bitrd", [pf.s("bitrd", [r1, ch]), e2])
    main = pf.s("bitr4d", [c, b2])
    eq = pf.s("stkeqrel", [rp, rm, dp, dm, main], f"( T. -> {P} = {M} )")
    eq2 = pf.s("mptru", eq)
    pf.s("eqeltri", [pf.s("eqcomi", eq2), m1], name="qed") if False else \
        pf.s("eqeltrri", [eq2, m1], name="qed")
    return T(label, text, f"{M} e. StkRec", pf.steps)


def forop(body, S, depth, itfn, sf):
    """The loop ` ( stkWhile ` comp(body) ) ` with total step ` S ` (an mpt
    member of StkRec) acting on ` depth ` entries below the counter.
    ` itfn ( env , K , stk ) ` returns ( step , closed Stk ) for the
    iterate of ` S ` ; ` sf ` is the label of ` S : NN0 --> NN0 ` ."""
    G = comp(body)
    cls = WH(G)

    def custom(env, stk, y):
        pf = env.pf
        stk.need(1)
        K = stk.e[0]
        Ar = stk.drop(1)
        Astr = str(Ar)
        ctx = env.ctx
        gm = memstep(pf, G)
        g1 = pf.s("elexi", gm, f"{G} e. _V")
        h1 = pf.s("a1i", g1, f"( {ctx} -> {G} e. _V )")
        h2 = pf.s("a1i", pf.s(sf, "", f"{S} : NN0 --> NN0"),
                  f"( {ctx} -> {S} : NN0 --> NN0 )")
        C2 = f"( {ctx} /\\ ( k e. NN0 /\\ s e. NN0 ) )"
        e2 = Env(pf, C2)
        e2.conj(A(ctx, A(nn("k"), nn("s"))))
        X = "( ( k + 1 ) NCPair s )"
        if depth:
            dec, D, sstk = decomp(e2, "s", depth)
            r1, _ = rw(pf, C2, dec, "s", D, f"{X} {G} w")
        else:
            sstk = Stk([], "s")
            r1 = pf.s("biidd", "", wb(C2, f"{X} {G} w", f"{X} {G} w"))
        bstk = Stk(["( k + 1 )"] + sstk.e, sstk.r)
        ch, phi, out = chain(e2, body, bstk, "w", z="z")
        fv, EX = mptval(pf, e2, S, "s")
        want = f"( k NCPair {EX} )"
        if norm(str(out)) != norm(want):
            raise ValueError(f"forop: body gives {out}, want {want}")
        e3 = pf.s("eqcomd", fv)
        e4 = pf.s("oveq2d", e3, f"( {C2} -> ( k NCPair {EX} ) = "
                  f"( k NCPair ( {S} ` s ) ) )")
        e5 = pf.s("eqeq2d", e4, f"( {C2} -> ( w = ( k NCPair {EX} ) <-> "
                  f"w = ( k NCPair ( {S} ` s ) ) ) )")
        h3 = pf.s("bitrd", [pf.s("bitrd", [r1, ch]), e5])
        F0 = f"( {ctx} /\\ ( {K} e. NN0 /\\ {Astr} e. NN0 ) )"
        IA = IT(Astr, K, S)
        lp = pf.s("stkfort", [h1, h2, h3], f"( {F0} -> ( ( {K} NCPair {Astr} ) "
                  f"{cls} {y} <-> {y} = ( 0 NCPair {IA} ) ) )")
        idc = pf.s("id", "", f"( {ctx} -> {ctx} )")
        ka = pf.s("jca", [env.nn0(K), env.nn0(Astr)])
        lp2 = pf.s("syl2anc", [idc, ka, lp])
        it, cl = itfn(env, K, Ar)
        it2 = pf.s("oveq2d", it, f"( {ctx} -> ( 0 NCPair {IA} ) = "
                   f"( 0 NCPair {cl} ) )")
        it3 = pf.s("eqeq2d", it2, f"( {ctx} -> ( {y} = ( 0 NCPair {IA} ) <-> "
                   f"{y} = ( 0 NCPair {cl} ) ) )")
        st = pf.s("bitrd", [lp2, it3])
        return st, None, Stk(["0"] + cl.e, cl.r)

    return Op(cls, custom=custom)


def mptfv(label, text, M, tree, X, out):
    """Theorem ( ants -> ( M ` X ) = out ) ."""
    pf = Pf()
    ctx = cj(tree)
    env = Env(pf, ctx)
    env.conj(tree)
    v, EX = mptval(pf, env, M, X)
    e, got = env.simp(EX)
    assert norm(got) == norm(out), (got, out)
    pf.s("eqtrd", [v, e], name="qed")
    return T(label, text, f"( {ctx} -> ( {M} ` {X} ) = {out} )", pf.steps,
             cdv=True)


def mptf(label, text, M, extra=None):
    """Theorem ( M : NN0 --> NN0 ) for an mpt over ` c ` ."""
    pf = Pf()
    m = parse(M)
    E = rends(m[4:]) if len(m) > 5 else rend(m[4])
    env = Env(pf, "c e. NN0")
    env.add("c e. NN0", pf.s("id", "", "( c e. NN0 -> c e. NN0 )"))
    st = env.nn0(E)
    pf.s("fmpti", [pf.s("eqid", "", f"{M} = {M}"), st],
         f"{M} : NN0 --> NN0", name="qed")
    return T(label, text, f"{M} : NN0 --> NN0", pf.steps)


stkincf = add(mptf("stkincf", "Adding one to the top entry maps stacks to "
                   "stacks.", INC))
stkincfv = add(mptfv("stkincfv", "Value of the stack operation that adds "
                     "one to the top entry.", INC, A(nn("A"), nn("R")),
                     "( A NCPair R )", "( ( A + 1 ) NCPair R )"))


def _stkitinc():
    pf = Pf()
    PH = "( B e. NN0 /\\ R e. NN0 )"
    X = "( B NCPair R )"
    phi = lambda v: f"{IT(X, v, INC)} = ( ( B + {v} ) NCPair R )"
    env = Env(pf, PH)
    env.conj(A(nn("B"), nn("R")))
    a = pf.s("priterval0", "", f"( {X} e. NN0 -> {IT(X, '0', INC)} = {X} )")
    a = pf.s("syl", [env.nn0(X), a])
    b = pf.s("addridd", pf.s("nn0cnd", env.nn0("B")))
    b2 = pf.s("oveq1d", b, f"( {PH} -> ( ( B + 0 ) NCPair R ) = {X} )")
    base = pf.s("eqtr4d", [a, b2])
    E = f"( ( {PH} /\\ k e. NN0 ) /\\ {phi('k')} )"
    e = Env(pf, E)
    e.conj(A(A(A(nn("B"), nn("R")), nn("k")), phi("k")))
    s1 = pf.s("pritervalsuc", "", f"( k e. NN0 -> {IT(X, '( k + 1 )', INC)} = "
              f"( {INC} ` {IT(X, 'k', INC)} ) )")
    s1 = pf.s("syl", [e.nn0("k"), s1])
    s2 = pf.s("fveq2d", e.get(phi("k")), f"( {E} -> ( {INC} ` {IT(X, 'k', INC)} "
              f") = ( {INC} ` ( ( B + k ) NCPair R ) ) )")
    s3 = pf.s("stkincfv", "", f"( ( ( B + k ) e. NN0 /\\ R e. NN0 ) -> "
              f"( {INC} ` ( ( B + k ) NCPair R ) ) = ( ( ( B + k ) + 1 ) "
              "NCPair R ) )")
    s3 = pf.s("syl2anc", [e.nn0("( B + k )"), e.nn0("R"), s3])
    cb = pf.s("nn0cnd", e.nn0("B"))
    ck = pf.s("nn0cnd", e.nn0("k"))
    c1 = pf.s("1cnd", "", f"( {E} -> 1 e. CC )")
    s4 = pf.s("addassd", [cb, ck, c1])
    s5 = pf.s("oveq1d", s4, f"( {E} -> ( ( ( B + k ) + 1 ) NCPair R ) = "
              "( ( B + ( k + 1 ) ) NCPair R ) )")
    step = pf.s("eqtrd", [pf.s("eqtrd", [pf.s("eqtrd", [s1, s2]), s3]), s5])
    ind = induct(pf, PH, "n", "k", phi, "K", base, step)
    pf.s("3impa", ind, name="qed")
    return T(
        "stkitinc",
        "Iterating the stack operation that adds one to the top entry.",
        f"( ( B e. NN0 /\\ R e. NN0 /\\ K e. NN0 ) -> {IT(X, 'K', INC)} = "
        "( ( B + K ) NCPair R ) )",
        pf.steps, dv=["$d u v c $."], cdv=True,
    )


stkitinc = add(_stkitinc())

ADDM = ("( c e. NN0 |-> ( ( ( NC1st ` c ) + ( NC1st ` ( NC2nd ` c ) ) ) "
        "NCPair ( NC2nd ` ( NC2nd ` c ) ) ) )")
stkaddbr = add(mptspec(
    "stkaddbr", "The stack program that adds the two top entries, see "
    "~ stkadd .", ADDM, None, A3(nn("A"), nn("B"), nn("R")),
    "( A NCPair ( B NCPair R ) )", "( ( A + B ) NCPair R )"))


def itinc(env, K, stk):
    pf = env.pf
    stk.need(1)
    b, r = stk.e[0], str(stk.drop(1))
    i = pf.s("stkitinc", "", f"( ( {b} e. NN0 /\\ {r} e. NN0 /\\ {K} e. NN0 )"
             f" -> {IT(str(stk), K, INC)} = ( ( {b} + {K} ) NCPair {r} ) )")
    st = pf.s("syl3anc", [env.nn0(b), env.nn0(r), env.nn0(K), i])
    return st, Stk([f"( {b} + {K} )"], r)


def addcomeq(pf, env, out, EX):
    """( ctx -> ( ( B + A ) NCPair R ) = ( ( A + B ) NCPair R ) ) ."""
    o = parse(out)
    a, b = rend(o[0][0]), rend(o[0][2])
    r = rend(o[2])
    c = pf.s("addcomd", [pf.s("nn0cnd", env.nn0(a)), pf.s("nn0cnd", env.nn0(b))])
    return pf.s("oveq1d", c, f"( {env.ctx} -> {out} = ( ( {b} + {a} ) "
                f"NCPair {r} ) )")


BADD = [ODEC, OSWP, OINC, OSWP]
LADD = forop(BADD, INC, 1, itinc, "stkincf")
stkadd = add(progeq(
    "stkadd", "Adding the two top entries of the stack is a stack program.",
    ADDM, [LADD, OPOP], 2, eqfn=addcomeq))

MEMS[norm(ADDM)] = "stkadd"
OADD = Op(ADDM, opstk("stkaddbr", 2,
                      lambda es, r: [f"( {es[0]} + {es[1]} )"]))

STRIM = ("( c e. NN0 |-> ( ( ( NC1st ` c ) + 1 ) NCPair ( ( ( NC1st ` "
         "( NC2nd ` c ) ) + ( ( NC1st ` c ) + 1 ) ) NCPair ( NC2nd ` "
         "( NC2nd ` c ) ) ) ) )")
stkstribr = add(mptspec(
    "stkstribr", "The step of the stack program for triangular numbers, see "
    "~ stkstri .", STRIM, None, A3(nn("A"), nn("B"), nn("R")),
    "( A NCPair ( B NCPair R ) )",
    "( ( A + 1 ) NCPair ( ( B + ( A + 1 ) ) NCPair R ) )"))
stkstri = add(progeq(
    "stkstri", "The step of the stack program for triangular numbers:  add "
    "one to the top entry and add the result to the second entry.",
    STRIM, [OINC, ODUP, OROT, OADD, OSWP], 2))
MEMS[norm(STRIM)] = "stkstri"
OSTRI = Op(STRIM, opstk("stkstribr", 2, lambda es, r: [
    f"( {es[0]} + 1 )", f"( {es[1]} + ( {es[0]} + 1 ) )"]))
stkstrif = add(mptf("stkstrif", "The step ~ stkstri maps stacks to stacks.",
                    STRIM))
stkstrifv = add(mptfv(
    "stkstrifv", "Value of the step ~ stkstri .", STRIM,
    A3(nn("A"), nn("B"), nn("R")), "( A NCPair ( B NCPair R ) )",
    "( ( A + 1 ) NCPair ( ( B + ( A + 1 ) ) NCPair R ) )"))

TRIV = lambda k: f"( ( {k} + 1 ) _C 2 )"


def _stkitstri():
    pf = Pf()
    PH = "R e. NN0"
    X = "( 0 NCPair ( 0 NCPair R ) )"
    phi = lambda v: (f"{IT(X, v, STRIM)} = ( {v} NCPair ( {TRIV(v)} NCPair "
                     "R ) )")
    env = Env(pf, PH)
    env.add(PH, pf.s("id", "", f"( {PH} -> {PH} )"))
    a = pf.s("priterval0", "", f"( {X} e. NN0 -> {IT(X, '0', STRIM)} = {X} )")
    a = pf.s("syl", [env.nn0(X), a])
    t1 = pf.s("ncpairtri", "", f"( 0 e. NN0 -> {TRIV('0')} = ( ( 0 _C 2 ) "
              "+ 0 ) )")
    t2 = pf.s("ax-mp", [pf.s("0nn0", ""), t1])
    t3 = pf.s("bc0k", "", "( 2 e. NN -> ( 0 _C 2 ) = 0 )")
    t4 = pf.s("ax-mp", [pf.s("2nn", ""), t3])
    t5 = pf.s("oveq1i", t4, "( ( 0 _C 2 ) + 0 ) = ( 0 + 0 )")
    t6 = pf.s("eqtri", [t2, t5])
    t7 = pf.s("eqtri", [t6, pf.s("00id", "")])
    t8 = pf.s("oveq1i", t7, f"( {TRIV('0')} NCPair R ) = ( 0 NCPair R )")
    t9 = pf.s("oveq2i", t8, f"( 0 NCPair ( {TRIV('0')} NCPair R ) ) = {X}")
    t10 = pf.s("a1i", t9, f"( {PH} -> ( 0 NCPair ( {TRIV('0')} NCPair R ) ) "
               f"= {X} )")
    base = pf.s("eqtr4d", [a, t10])
    E = f"( ( {PH} /\\ k e. NN0 ) /\\ {phi('k')} )"
    e = Env(pf, E)
    e.conj(A(A(PH, nn("k")), phi("k")))
    s1 = pf.s("pritervalsuc", "", f"( k e. NN0 -> {IT(X, '( k + 1 )', STRIM)} "
              f"= ( {STRIM} ` {IT(X, 'k', STRIM)} ) )")
    s1 = pf.s("syl", [e.nn0("k"), s1])
    Y = f"( k NCPair ( {TRIV('k')} NCPair R ) )"
    s2 = pf.s("fveq2d", e.get(phi("k")), f"( {E} -> ( {STRIM} ` "
              f"{IT(X, 'k', STRIM)} ) = ( {STRIM} ` {Y} ) )")
    W = f"( ( k + 1 ) NCPair ( ( {TRIV('k')} + ( k + 1 ) ) NCPair R ) )"
    s3 = pf.s("stkstrifv", "", f"( ( k e. NN0 /\\ {TRIV('k')} e. NN0 /\\ "
              f"R e. NN0 ) -> ( {STRIM} ` {Y} ) = {W} )")
    s3 = pf.s("syl3anc", [e.nn0("k"), e.nn0(TRIV("k")), e.nn0("R"), s3])
    n1 = pf.s("ncpairtri", "", f"( ( k + 1 ) e. NN0 -> {TRIV('( k + 1 )')} = "
              f"( {TRIV('k')} + ( k + 1 ) ) )")
    n1 = pf.s("syl", [e.nn0("( k + 1 )"), n1])
    n2 = pf.s("eqcomd", n1)
    n3 = pf.s("oveq1d", n2, f"( {E} -> ( ( {TRIV('k')} + ( k + 1 ) ) NCPair R )"
              f" = ( {TRIV('( k + 1 )')} NCPair R ) )")
    n4 = pf.s("oveq2d", n3, f"( {E} -> {W} = ( ( k + 1 ) NCPair "
              f"( {TRIV('( k + 1 )')} NCPair R ) ) )")
    step = pf.s("eqtrd", [pf.s("eqtrd", [pf.s("eqtrd", [s1, s2]), s3]), n4])
    ind = induct(pf, PH, "n", "k", phi, "K", base, step)
    pf.s("ancoms", ind, f"( ( K e. NN0 /\\ R e. NN0 ) -> {phi('K')} )")
    pf.s("ancoms", pf.steps[-1][0], f"( ( R e. NN0 /\\ K e. NN0 ) -> "
         f"{phi('K')} )", name="qed")
    return T(
        "stkitstri",
        "Iterating the step ~ stkstri from two zeros gives the counter and "
        "the triangular number.",
        f"( ( R e. NN0 /\\ K e. NN0 ) -> {phi('K')} )",
        pf.steps, dv=["$d u v c $."], cdv=True,
    )


stkitstri = add(_stkitstri())


def itstri(env, K, stk):
    pf = env.pf
    r = str(stk.drop(2))
    assert stk.e[:2] == ["0", "0"], stk
    i = pf.s("stkitstri", "", f"( ( {r} e. NN0 /\\ {K} e. NN0 ) -> "
             f"{IT(str(stk), K, STRIM)} = ( {K} NCPair ( {TRIV(K)} NCPair "
             f"{r} ) ) )")
    st = pf.s("syl2anc", [env.nn0(r), env.nn0(K), i])
    return st, Stk([K, TRIV(K)], r)


TRIM = ("( c e. NN0 |-> ( ( ( ( NC1st ` c ) + 1 ) _C 2 ) NCPair "
        "( NC2nd ` c ) ) )")
stktribr = add(mptspec(
    "stktribr", "The stack program for triangular numbers, see ~ stktri .",
    TRIM, None, A(nn("A"), nn("R")), "( A NCPair R )",
    f"( {TRIV('A')} NCPair R )"))
BTRI = [ODEC, OROT, OROT, OSTRI, OROT]
LTRI = forop(BTRI, STRIM, 2, itstri, "stkstrif")
stktri = add(progeq(
    "stktri", "Replacing the top entry ` n ` by the triangular number "
    "` ( ( n + 1 ) _C 2 ) ` is a stack program.",
    TRIM, [OPSH, OPSH, OROT, LTRI, OPOP, OPOP], 1))
MEMS[norm(TRIM)] = "stktri"
OTRI = Op(TRIM, opstk("stktribr", 1, lambda es, r: [TRIV(es[0])]))

PAIRM = ("( c e. NN0 |-> ( ( ( NC1st ` c ) NCPair ( NC1st ` ( NC2nd ` c ) ) ) "
         "NCPair ( NC2nd ` ( NC2nd ` c ) ) ) )")
stkpairbr = add(mptspec(
    "stkpairbr", "The stack program that pairs the two top entries, see "
    "~ stkpair .", PAIRM, None, A3(nn("A"), nn("B"), nn("R")),
    "( A NCPair ( B NCPair R ) )", "( ( A NCPair B ) NCPair R )"))


def pairval(pf, env, out, EX):
    o = parse(out)
    r = rend(o[2])
    ex = parse(EX)
    a, b = rend(ex[0][0]), rend(ex[0][2])
    i = pf.s("ncpairval", "", f"( ( {a} e. NN0 /\\ {b} e. NN0 ) -> ( {a} "
             f"NCPair {b} ) = ( ( ( ( {a} + {b} ) + 1 ) _C 2 ) + {b} ) )")
    i = pf.s("syl2anc", [env.nn0(a), env.nn0(b), i])
    j = pf.s("eqcomd", i)
    return pf.s("oveq1d", j, f"( {env.ctx} -> {out} = {EX} )")


stkpair = add(progeq(
    "stkpair", "Replacing the two top entries by their Cantor pair is a "
    "stack program.", PAIRM, [OSWP, ODUP, OROT, OADD, OTRI, OADD], 2,
    eqfn=pairval))
MEMS[norm(PAIRM)] = "stkpair"
OPAIR = Op(PAIRM, opstk("stkpairbr", 2, lambda es, r: [
    f"( {es[0]} NCPair {es[1]} )"]))


def _stkwhilez():
    pf = Pf()
    C = "( G e. V /\\ S e. NN0 )"
    env = Env(pf, C)
    env.conj(A("G e. V", nn("S")))
    X = "( 0 NCPair S )"
    t = pf.s("nc1stpair", "", f"( ( 0 e. NN0 /\\ S e. NN0 ) -> ( NC1st ` {X} ) "
             "= 0 )")
    t = pf.s("syl2anc", [env.nn0("0"), env.nn0("S"), t])
    w = pf.s("stkwhile0", "", f"( ( G e. V /\\ {X} e. NN0 /\\ ( NC1st ` {X} ) "
             f"= 0 ) -> ( {X} {LG} Y <-> Y = {X} ) )")
    pf.s("syl3anc", [env.get("G e. V"), env.nn0(X), t, w], name="qed")
    return T("stkwhilez", "The loop ~ df-stkwhile does nothing at a stack "
             "with top zero.",
             f"( {C} -> ( {X} {LG} Y <-> Y = {X} ) )", pf.steps)


stkwhilez = add(_stkwhilez())


def _stkwhile1():
    pf = Pf()
    X = "( T NCPair S )"
    V0 = "( 0 NCPair V )"
    env = Env(pf, "ph")
    env.add("G e. W", "h1")
    env.add("T e. NN", "h2")
    env.add(nn("S"), "h3")
    env.add(nn("V"), "h4")
    tn = pf.s("nnnn0", "", "( T e. NN -> T e. NN0 )")
    env.add(nn("T"), pf.s("syl", ["h2", tn]))
    t = pf.s("nc1stpair", "", f"( ( T e. NN0 /\\ S e. NN0 ) -> ( NC1st ` {X} ) "
             "= T )")
    t = pf.s("syl2anc", [env.nn0("T"), env.nn0("S"), t])
    ne = pf.s("nnne0", "", "( T e. NN -> T =/= 0 )")
    ne = pf.s("syl", ["h2", ne])
    t2 = pf.s("eqnetrd", [t, ne])
    a = pf.s("stkwhilestep", "", f"( ( G e. W /\\ {X} e. NN0 /\\ ( NC1st ` {X} )"
             f" =/= 0 ) -> ( {X} {LG} Y <-> E. z ( {X} G z /\\ z {LG} Y ) ) )")
    a = pf.s("syl3anc", ["h1", env.nn0(X), t2, a])
    b = pf.s("anbi1d", "h5", f"( ph -> ( ( {X} G z /\\ z {LG} Y ) <-> "
             f"( z = {V0} /\\ z {LG} Y ) ) )")
    c = pf.s("exbidv", b, f"( ph -> ( E. z ( {X} G z /\\ z {LG} Y ) <-> "
             f"E. z ( z = {V0} /\\ z {LG} Y ) ) )")
    e1 = pf.s("breq1", "", f"( z = {V0} -> ( z {LG} Y <-> {V0} {LG} Y ) )")
    e2 = pf.s("ceqsexv", [pf.s("ovex", "", f"{V0} e. _V"), e1])
    d = pf.s("bitrdi", [c, e2])
    z = pf.s("stkwhilez", "", f"( ( G e. W /\\ V e. NN0 ) -> ( {V0} {LG} Y <-> "
             f"Y = {V0} ) )")
    z = pf.s("syl2anc", ["h1", "h4", z])
    pf.s("bitrd", [pf.s("bitrd", [a, d]), z], name="qed")
    return T(
        "stkwhile1",
        "A loop ~ df-stkwhile whose body clears a nonzero top entry runs "
        "once.",
        f"( ph -> ( {X} {LG} Y <-> Y = {V0} ) )", pf.steps,
        hyps=[("h1", "( ph -> G e. W )"), ("h2", "( ph -> T e. NN )"),
              ("h3", "( ph -> S e. NN0 )"), ("h4", "( ph -> V e. NN0 )"),
              ("h5", f"( ph -> ( {X} G z <-> z = {V0} ) )")],
        free=("z",),
    )


stkwhile1 = add(_stkwhile1())


def ifnzop(pops):
    """The conditional ` ( stkWhile ` ( ( PSH o. P ) o. NC2nd ) ) ` : run the
    total program ` P ` on the rest of the stack when the top is nonzero,
    and replace the top by zero."""
    body = [OPOP] + pops + [OPSH]
    B = comp(body)
    cls = WH(B)

    def custom(env, stk, y):
        pf = env.pf
        stk.need(1)
        t = stk.e[0]
        S = stk.drop(1)
        gm = memstep(pf, B)
        gv = pf.s("elexi", gm, f"{B} e. _V")
        if t == "0":
            i = pf.s("stkwhilez", "", f"( ( {B} e. _V /\\ {S} e. NN0 ) -> "
                     f"( ( 0 NCPair {S} ) {cls} {y} <-> {y} = ( 0 NCPair {S} ) ) )")
            st = pf.s("syl2anc", [pf.s("a1i", gv, f"( {env.ctx} -> {B} e. _V )"),
                                  env.nn0(str(S)), i])
            return st, None, Stk(["0"] + S.e, S.r)
        ch, phi, out = chain(env, body, stk, "q", z="z")
        V = out.drop(1)
        st = pf.s("stkwhile1", [pf.s("a1i", gv, f"( {env.ctx} -> {B} e. _V )"),
                                env.get(f"{t} e. NN"), env.nn0(str(S)),
                                env.nn0(str(V)), ch],
                  f"( {env.ctx} -> ( {stk} {cls} {y} <-> {y} = {out} ) )")
        return st, None, out

    return Op(cls, custom=custom)


def E1(a, b):
    return f"if ( {a} = 0 , ( {b} + 1 ) , ( {a} - 1 ) )"


def E2(a, b):
    return f"if ( {a} = 0 , 0 , ( {b} + 1 ) )"


C1, C21 = "( NC1st ` c )", "( NC1st ` ( NC2nd ` c ) )"
ENUMM = (f"( c e. NN0 |-> ( {E1(C1, C21)} NCPair ( {E2(C1, C21)} NCPair "
         "( NC2nd ` ( NC2nd ` c ) ) ) ) )")
stkenumbr = add(mptspec(
    "stkenumbr", "The step of the enumeration of pairs, see ~ stkenum .",
    ENUMM, None, A3(nn("A"), nn("B"), nn("R")),
    "( A NCPair ( B NCPair R ) )",
    f"( {E1('A', 'B')} NCPair ( {E2('A', 'B')} NCPair R ) )"))
stkenumf = add(mptf("stkenumf", "The step ~ stkenum maps stacks to stacks.",
                    ENUMM))
stkenumfv = add(mptfv(
    "stkenumfv", "Value of the step ~ stkenum .", ENUMM,
    A3(nn("A"), nn("B"), nn("R")), "( A NCPair ( B NCPair R ) )",
    f"( {E1('A', 'B')} NCPair ( {E2('A', 'B')} NCPair R ) )"))

OA = [ODEC, OSWP, ODEC, OROT, OINC, OROT, OSWP, OROT, OROT]
OBP = [OPOP, OINC, OPSH, OSWP]
ENUMOPS = [OPSH, OINC, OSWP, ODUP, ifnzop(OA), OPOP, OSWP, ifnzop(OBP), OPOP]


def _stkenum():
    pf = Pf()
    M = ENUMM
    ops = ENUMOPS
    P = comp(ops)
    m1 = memstep(pf, P)
    rp = pf.s("a1i", relstep(pf, P), f"( T. -> Rel {P} )")
    rm = pf.s("a1i", relstep(pf, M), f"( T. -> Rel {M} )")
    dp = pf.s("a1i", domstep(pf, P), f"( T. -> dom {P} C_ NN0 )")
    dm = pf.s("a1i", domstep(pf, M), f"( T. -> dom {M} C_ NN0 )")
    ctx = "( T. /\\ x e. NN0 )"
    env = Env(pf, ctx)
    env.conj(A("T.", nn("x")))
    dec, D, stk = decomp(env, "x", 2)
    r1, _ = rw(pf, ctx, dec, "x", D, f"x {P} y")
    m = parse(M)
    E = rends(m[4:]) if len(m) > 5 else rend(m[4])
    h, EX = sube(pf, "c", "x", E)
    b = pf.s("stkbrmpt", [h, pf.s("ovex", "", f"{E} e. _V"),
                          pf.s("ovex", "", f"{EX} e. _V")],
             f"( x e. NN0 -> ( x {M} y <-> y = {EX} ) )")
    b2 = pf.s("syl", [env.nn0("x"), b])
    p, q = stk.e
    r = stk.r
    W = f"{p} = 0"
    res = []
    for case in (W, f"-. {W}"):
        e1 = env.ext(case)
        c1 = e1.ctx
        if case == W:
            z1, D0 = rw(pf, c1, e1.get(W), p, "0", f"{D} {P} y")
            s0 = Stk(["0", q], r)
        else:
            z1 = pf.s("biidd", "", wb(c1, f"{D} {P} y", f"{D} {P} y"))
            s0 = stk
        ch, phi, out = chain(e1, ops, s0, "y")
        a1 = e1.get(f"{E1(p, q)} e. NN0") if False else None
        if case == W:
            i1 = pf.s("iftrued", e1.get(W), f"( {c1} -> {E1(p, q)} = ( {q} + 1 ) )")
            i2 = pf.s("iftrued", e1.get(W), f"( {c1} -> {E2(p, q)} = 0 )")
        else:
            i1 = pf.s("iffalsed", e1.get(case), f"( {c1} -> {E1(p, q)} = "
                      f"( {p} - 1 ) )")
            i2 = pf.s("iffalsed", e1.get(case), f"( {c1} -> {E2(p, q)} = "
                      f"( {q} + 1 ) )")
        i3 = pf.s("oveq1d", i2, f"( {c1} -> ( {E2(p, q)} NCPair {r} ) = "
                  f"( {rend(parse(str(out))[2][0])} NCPair {r} ) )")
        i4 = pf.s("oveq12d", [i1, i3], f"( {c1} -> {EX} = {out} )")
        i5 = pf.s("eqcomd", i4)
        i6 = pf.s("eqeq2d", i5, f"( {c1} -> ( y = {out} <-> y = {EX} ) )")
        ra = pf.s("adantr", r1, f"( {c1} -> ( x {P} y <-> {D} {P} y ) )")
        rb = pf.s("adantr", b2, f"( {c1} -> ( x {M} y <-> y = {EX} ) )")
        k1 = pf.s("bitrd", [ra, z1])
        k2 = pf.s("bitrd", [k1, ch])
        k3 = pf.s("bitrd", [k2, i6])
        res.append(pf.s("bitr4d", [k3, rb]))
    main = pf.s("pm2.61dan", res)
    eq = pf.s("stkeqrel", [rp, rm, dp, dm, main], f"( T. -> {P} = {M} )")
    eq2 = pf.s("mptru", eq)
    pf.s("eqeltrri", [eq2, m1], name="qed")
    return T(
        "stkenum",
        "The step of the enumeration of pairs in the order of ~ df-ncpair "
        "is a stack program:  the two top entries ` a ` , ` b ` become "
        "` ( b + 1 ) ` , ` 0 ` if ` a = 0 ` and ` ( a - 1 ) ` , "
        "` ( b + 1 ) ` otherwise, see ~ ncpairsuc and ~ ncpair0suc .",
        f"{M} e. StkRec", pf.steps)


stkenum = add(_stkenum())

MEMS[norm(ENUMM)] = "stkenum"
OENUM = Op(ENUMM, opstk("stkenumbr", 2, lambda es, r: [
    E1(es[0], es[1]), E2(es[0], es[1])]))


def _ncpairsucif():
    pf = Pf()
    a, b = "( NC1st ` N )", "( NC2nd ` N )"
    ctx = "N e. NN0"
    env = Env(pf, ctx)
    env.add(ctx, pf.s("id", "", f"( {ctx} -> {ctx} )"))
    R = f"( {E1(a, b)} NCPair {E2(a, b)} )"
    n = pf.s("ncpair1st2nd", "", f"( N e. NN0 -> ( {a} NCPair {b} ) = N )")
    n2 = pf.s("oveq1d", pf.s("eqcomd", n), f"( {ctx} -> ( N + 1 ) = "
              f"( ( {a} NCPair {b} ) + 1 ) )")
    res = []
    for case in (f"{a} = 0", f"-. {a} = 0"):
        e = env.ext(case)
        c = e.ctx
        if not case.startswith("-."):
            x1 = pf.s("oveq1d", e.get(case), f"( {c} -> ( {a} NCPair {b} ) = "
                      f"( 0 NCPair {b} ) )")
            x2 = pf.s("oveq1d", x1, f"( {c} -> ( ( {a} NCPair {b} ) + 1 ) = "
                      f"( ( 0 NCPair {b} ) + 1 ) )")
            x3 = pf.s("ncpair0suc", "", f"( {b} e. NN0 -> ( ( 0 NCPair {b} ) "
                      f"+ 1 ) = ( ( {b} + 1 ) NCPair 0 ) )")
            x3 = pf.s("syl", [e.nn0(b), x3])
            i1 = pf.s("iftrued", e.get(case), f"( {c} -> {E1(a, b)} = "
                      f"( {b} + 1 ) )")
            i2 = pf.s("iftrued", e.get(case), f"( {c} -> {E2(a, b)} = 0 )")
            RR = f"( ( {b} + 1 ) NCPair 0 )"
        else:
            m1 = pf.s("npcan", "", f"( ( {a} e. CC /\\ 1 e. CC ) -> "
                      f"( ( {a} - 1 ) + 1 ) = {a} )")
            m1 = pf.s("syl2anc", [pf.s("nn0cnd", e.nn0(a)),
                                  pf.s("1cnd", "", f"( {c} -> 1 e. CC )"), m1])
            x1 = pf.s("oveq1d", pf.s("eqcomd", m1), f"( {c} -> ( {a} NCPair {b} ) = "
                      f"( ( ( {a} - 1 ) + 1 ) NCPair {b} ) )")
            x2 = pf.s("oveq1d", x1, f"( {c} -> ( ( {a} NCPair {b} ) + 1 ) = "
                      f"( ( ( ( {a} - 1 ) + 1 ) NCPair {b} ) + 1 ) )")
            x3 = pf.s("ncpairsuc", "", f"( ( ( {a} - 1 ) e. NN0 /\\ {b} e. NN0 ) -> "
                      f"( ( ( ( {a} - 1 ) + 1 ) NCPair {b} ) + 1 ) = "
                      f"( ( {a} - 1 ) NCPair ( {b} + 1 ) ) )")
            x3 = pf.s("syl2anc", [e.nn0(f"( {a} - 1 )"), e.nn0(b), x3])
            i1 = pf.s("iffalsed", e.get(case), f"( {c} -> {E1(a, b)} = "
                      f"( {a} - 1 ) )")
            i2 = pf.s("iffalsed", e.get(case), f"( {c} -> {E2(a, b)} = "
                      f"( {b} + 1 ) )")
            RR = f"( ( {a} - 1 ) NCPair ( {b} + 1 ) )"
        i3 = pf.s("oveq12d", [i1, i2], f"( {c} -> {R} = {RR} )")
        x4 = pf.s("eqtrd", [x2, x3])
        x5 = pf.s("eqtr4d", [x4, i3])
        n3 = pf.s("adantr", n2, f"( {c} -> ( N + 1 ) = ( ( {a} NCPair {b} ) "
                  "+ 1 ) )")
        res.append(pf.s("eqtrd", [n3, x5]))
    pf.s("pm2.61dan", res, name="qed")
    return T(
        "ncpairsucif",
        "The successor of the code of a pair in the enumeration order of "
        "~ df-ncpair , see ~ ncpairsuc and ~ ncpair0suc .",
        f"( N e. NN0 -> ( N + 1 ) = {R} )", pf.steps)


ncpairsucif = add(_ncpairsucif())


def _stkitenum():
    pf = Pf()
    PH = "R e. NN0"
    X = "( 0 NCPair ( 0 NCPair R ) )"
    phi = lambda v: (f"{IT(X, v, ENUMM)} = ( ( NC1st ` {v} ) NCPair "
                     f"( ( NC2nd ` {v} ) NCPair R ) )")
    env = Env(pf, PH)
    env.add(PH, pf.s("id", "", f"( {PH} -> {PH} )"))
    a = pf.s("priterval0", "", f"( {X} e. NN0 -> {IT(X, '0', ENUMM)} = {X} )")
    a = pf.s("syl", [env.nn0(X), a])
    z1 = pf.s("nc2nd0", "")
    z2 = pf.s("oveq1i", z1, "( ( NC2nd ` 0 ) NCPair R ) = ( 0 NCPair R )")
    z3 = pf.s("oveq12i", [pf.s("nc1st0", ""), z2],
              f"( ( NC1st ` 0 ) NCPair ( ( NC2nd ` 0 ) NCPair R ) ) = {X}")
    z4 = pf.s("a1i", z3, f"( {PH} -> ( ( NC1st ` 0 ) NCPair ( ( NC2nd ` 0 ) "
              f"NCPair R ) ) = {X} )")
    base = pf.s("eqtr4d", [a, z4])
    E = f"( ( {PH} /\\ k e. NN0 ) /\\ {phi('k')} )"
    e = Env(pf, E)
    e.conj(A(A(PH, nn("k")), phi("k")))
    ak, bk = "( NC1st ` k )", "( NC2nd ` k )"
    s1 = pf.s("pritervalsuc", "", f"( k e. NN0 -> {IT(X, '( k + 1 )', ENUMM)} "
              f"= ( {ENUMM} ` {IT(X, 'k', ENUMM)} ) )")
    s1 = pf.s("syl", [e.nn0("k"), s1])
    Y = f"( {ak} NCPair ( {bk} NCPair R ) )"
    s2 = pf.s("fveq2d", e.get(phi("k")), f"( {E} -> ( {ENUMM} ` "
              f"{IT(X, 'k', ENUMM)} ) = ( {ENUMM} ` {Y} ) )")
    W = f"( {E1(ak, bk)} NCPair ( {E2(ak, bk)} NCPair R ) )"
    s3 = pf.s("stkenumfv", "", f"( ( {ak} e. NN0 /\\ {bk} e. NN0 /\\ "
              f"R e. NN0 ) -> ( {ENUMM} ` {Y} ) = {W} )")
    s3 = pf.s("syl3anc", [e.nn0(ak), e.nn0(bk), e.nn0("R"), s3])
    lhs = pf.s("eqtrd", [pf.s("eqtrd", [s1, s2]), s3])
    PR = f"( {E1(ak, bk)} NCPair {E2(ak, bk)} )"
    u = pf.s("ncpairsucif", "", f"( k e. NN0 -> ( k + 1 ) = {PR} )")
    u = pf.s("syl", [e.nn0("k"), u])
    u1 = pf.s("fveq2d", u, f"( {E} -> ( NC1st ` ( k + 1 ) ) = "
              f"( NC1st ` {PR} ) )")
    u2 = pf.s("fveq2d", u, f"( {E} -> ( NC2nd ` ( k + 1 ) ) = "
              f"( NC2nd ` {PR} ) )")
    f1, g1 = e.simp(f"( NC1st ` {PR} )")
    f2, g2 = e.simp(f"( NC2nd ` {PR} )")
    v1 = pf.s("eqtrd", [u1, f1])
    v2 = pf.s("eqtrd", [u2, f2])
    v3 = pf.s("oveq1d", v2, f"( {E} -> ( ( NC2nd ` ( k + 1 ) ) NCPair R ) = "
              f"( {E2(ak, bk)} NCPair R ) )")
    v4 = pf.s("oveq12d", [v1, v3], f"( {E} -> ( ( NC1st ` ( k + 1 ) ) NCPair "
              f"( ( NC2nd ` ( k + 1 ) ) NCPair R ) ) = {W} )")
    step = pf.s("eqtr4d", [lhs, v4])
    ind = induct(pf, PH, "n", "k", phi, "N", base, step)
    pf.s("ancoms", ind, f"( ( N e. NN0 /\\ R e. NN0 ) -> {phi('N')} )")
    pf.s("ancoms", pf.steps[-1][0], f"( ( R e. NN0 /\\ N e. NN0 ) -> "
         f"{phi('N')} )", name="qed")
    return T(
        "stkitenum",
        "Iterating the step ~ stkenum ` N ` times from two zeros gives the "
        "two components of ` N ` .",
        f"( ( R e. NN0 /\\ N e. NN0 ) -> {phi('N')} )",
        pf.steps, dv=["$d u v c $."], cdv=True,
    )


stkitenum = add(_stkitenum())


def itenum(env, K, stk):
    pf = env.pf
    r = str(stk.drop(2))
    assert stk.e[:2] == ["0", "0"], stk
    i = pf.s("stkitenum", "", f"( ( {r} e. NN0 /\\ {K} e. NN0 ) -> "
             f"{IT(str(stk), K, ENUMM)} = ( ( NC1st ` {K} ) NCPair "
             f"( ( NC2nd ` {K} ) NCPair {r} ) ) )")
    st = pf.s("syl2anc", [env.nn0(r), env.nn0(K), i])
    return st, Stk([f"( NC1st ` {K} )", f"( NC2nd ` {K} )"], r)


UNPM = ("( c e. NN0 |-> ( ( NC1st ` ( NC1st ` c ) ) NCPair ( ( NC2nd ` "
        "( NC1st ` c ) ) NCPair ( NC2nd ` c ) ) ) )")
stkunpbr = add(mptspec(
    "stkunpbr", "The stack program that unpairs the top entry, see "
    "~ stkunp .", UNPM, None, A(nn("A"), nn("R")), "( A NCPair R )",
    "( ( NC1st ` A ) NCPair ( ( NC2nd ` A ) NCPair R ) )"))
BENUM = [ODEC, OROT, OROT, OENUM, OROT]
LENUM = forop(BENUM, ENUMM, 2, itenum, "stkenumf")
stkunp = add(progeq(
    "stkunp", "Replacing the top entry by its two components ~ df-nc1st and "
    "~ df-nc2nd is a stack program.  It enumerates the pairs with "
    "~ stkenum .", UNPM, [OPSH, OPSH, OROT, LENUM, OPOP], 1))
MEMS[norm(UNPM)] = "stkunp"
OUNP = Op(UNPM, opstk("stkunpbr", 1, lambda es, r: [
    f"( NC1st ` {es[0]} )", f"( NC2nd ` {es[0]} )"]))

# ---------------------------------------------------------------------------
# Partial functions on the top of the stack.

def TOPB(F, x="x", y="y"):
    return (f"( {x} e. NN0 /\\ ( NC1st ` {x} ) e. dom {F} /\\ {y} = "
            f"( ( {F} ` ( NC1st ` {x} ) ) NCPair ( NC2nd ` {x} ) ) )")


def TOP(F):
    """The partial function that applies ` F ` to the top entry."""
    return f"{{ <. x , y >. | {TOPB(F)} }}"


def _stktopbr():
    pf = Pf()
    ctx = "( A e. NN0 /\\ R e. NN0 )"
    X = "( A NCPair R )"
    TP = TOP("F")
    RH = "( A e. dom F /\\ Y = ( ( F ` A ) NCPair R ) )"
    c3 = f"( {ctx} /\\ Y e. _V )"
    env = Env(pf, c3)
    env.conj(A(A(nn("A"), nn("R")), "Y e. _V"))
    s1, w1 = subw(pf, "x", X, TOPB("F"))
    s2, w2 = subw(pf, "y", "Y", w1)
    eq = pf.s("eqid", "", f"{TP} = {TP}")
    ab = pf.s("brabg", [s1, s2, eq], f"( ( {X} e. NN0 /\\ Y e. _V ) -> "
              f"( {X} {TP} Y <-> {w2} ) )")
    ab = pf.s("syl2anc", [env.nn0(X), env.get("Y e. _V"), ab])
    e1 = pf.s("nc1stpair", "", f"( {ctx} -> ( NC1st ` {X} ) = A )")
    e1 = pf.s("adantr", e1, f"( {c3} -> ( NC1st ` {X} ) = A )")
    e2 = pf.s("nc2ndpair", "", f"( {ctx} -> ( NC2nd ` {X} ) = R )")
    e2 = pf.s("adantr", e2, f"( {c3} -> ( NC2nd ` {X} ) = R )")
    r1, w3 = rw(pf, c3, e1, f"( NC1st ` {X} )", "A", w2)
    r2, w4 = rw(pf, c3, e2, f"( NC2nd ` {X} )", "R", w3)
    a3 = pf.s("3anass", "", f"( {w4} <-> ( {X} e. NN0 /\\ {RH} ) )")
    b1 = pf.s("biantrurd", env.nn0(X), f"( {c3} -> ( {RH} <-> ( {X} e. NN0 "
              f"/\\ {RH} ) ) )")
    k = pf.s("bitrd", [pf.s("bitrd", [ab, r1]), r2])
    k = pf.s("bitrdi", [k, a3])
    k = pf.s("bitr4d", [k, b1])
    k = pf.s("ex", k)
    rl = pf.s("relopab", "", f"Rel {TP}")
    v1 = pf.s("a1i", pf.s("brrelex2i", rl, f"( {X} {TP} Y -> Y e. _V )"),
              f"( {ctx} -> ( {X} {TP} Y -> Y e. _V ) )")
    q1 = pf.s("eleq1", "", "( Y = ( ( F ` A ) NCPair R ) -> ( Y e. _V <-> "
              "( ( F ` A ) NCPair R ) e. _V ) )")
    q2 = pf.s("mpbiri", [pf.s("ovex", "", "( ( F ` A ) NCPair R ) e. _V"), q1])
    q3 = pf.s("adantl", q2, f"( {RH} -> Y e. _V )")
    v2 = pf.s("a1i", q3, f"( {ctx} -> ( {RH} -> Y e. _V ) )")
    pf.s("pm5.21ndd", [v1, v2, k], name="qed")
    return T(
        "stktopbr",
        "The partial function that applies ` F ` to the top entry of a "
        "stack:  it is defined at a stack exactly when ` F ` is defined at "
        "the top entry.",
        f"( {ctx} -> ( {X} {TP} Y <-> {RH} ) )", pf.steps)


stktopbr = add(_stktopbr())


def _stktopdm():
    pf = Pf()
    TP = TOP("F")
    B2 = ("( x e. NN0 /\\ ( ( NC1st ` x ) e. dom F /\\ y = ( ( F ` ( NC1st ` "
          "x ) ) NCPair ( NC2nd ` x ) ) ) )")
    a = pf.s("3anass", "", f"( {TOPB('F')} <-> {B2} )")
    b = pf.s("opabbii", a, f"{TP} = {{ <. x , y >. | {B2} }}")
    c = pf.s("dmeqi", b, f"dom {TP} = dom {{ <. x , y >. | {B2} }}")
    d = pf.s("dmopabss", "", f"dom {{ <. x , y >. | {B2} }} C_ NN0")
    pf.s("eqsstri", [c, d], name="qed")
    return T("stktopdm", "The domain of the partial function on the top "
             "entry, see ~ stktopbr , consists of stacks.",
             f"dom {TP} C_ NN0", pf.steps)


stktopdm = add(_stktopdm())


def _stktopbrf():
    pf = Pf()
    ctx = "( F : NN0 --> NN0 /\\ A e. NN0 /\\ R e. NN0 )"
    X = "( A NCPair R )"
    TP = TOP("F")
    a = pf.s("stktopbr", "", f"( ( A e. NN0 /\\ R e. NN0 ) -> ( {X} {TP} Y <-> "
             "( A e. dom F /\\ Y = ( ( F ` A ) NCPair R ) ) ) )")
    a = pf.s("3adant1", a, f"( {ctx} -> ( {X} {TP} Y <-> "
             "( A e. dom F /\\ Y = ( ( F ` A ) NCPair R ) ) ) )")
    d = pf.s("fdm", "", "( F : NN0 --> NN0 -> dom F = NN0 )")
    d = pf.s("3ad2ant1", d, f"( {ctx} -> dom F = NN0 )")
    e = pf.s("eleqtrrd", [pf.s("simp2", "", f"( {ctx} -> A e. NN0 )"), d])
    b = pf.s("biantrurd", e, f"( {ctx} -> ( Y = ( ( F ` A ) NCPair R ) <-> "
             "( A e. dom F /\\ Y = ( ( F ` A ) NCPair R ) ) ) )")
    pf.s("bitr4d", [a, b], name="qed")
    return T("stktopbrf", "The partial function on the top entry, see "
             "~ stktopbr , for a function defined everywhere.",
             f"( {ctx} -> ( {X} {TP} Y <-> Y = ( ( F ` A ) NCPair R ) ) )",
             pf.steps)


stktopbrf = add(_stktopbrf())


def memd(env, cls):
    """Step ( ctx -> cls e. StkRec ) ."""
    pf = env.pf
    cls = norm(cls)
    s = env.get(f"{cls} e. StkRec", False)
    if s:
        return s
    if cls in MEMS:
        return pf.s("a1i", memstep(pf, cls), f"( {env.ctx} -> {cls} e. StkRec )")
    n = parse(cls)
    if isinstance(n, list) and len(n) == 3 and n[1] == "o.":
        a, b = rend(n[0]), rend(n[2])
        sa, sb = memd(env, a), memd(env, b)
        i = pf.s("stkrecco", "", f"( ( {a} e. StkRec /\\ {b} e. StkRec ) -> "
                 f"{cls} e. StkRec )")
        return pf.s("syl2anc", [sa, sb, i])
    if isinstance(n, list) and len(n) == 3 and n[0] == "stkWhile":
        g = rend(n[2])
        sg = memd(env, g)
        i = pf.s("stkrecwhile", "", f"( {g} e. StkRec -> {cls} e. StkRec )")
        return pf.s("syl", [sg, i])
    raise ValueError("memd: unknown " + cls)


def domd(env, cls):
    pf = env.pf
    cls = norm(cls)
    if cls.startswith("{ <. x , y >. | ( x e. NN0 /\\ ( NC1st ` x ) e. dom "):
        F = cls[len("{ <. x , y >. | ( x e. NN0 /\\ ( NC1st ` x ) e. dom "):]
        F = F.split(" /\\ y = ")[0]
        st = pf.s("stktopdm", "", f"dom {cls} C_ NN0")
    else:
        st = domstep(pf, cls) if not (isinstance(parse(cls), list) and
                                     len(parse(cls)) == 3 and
                                     parse(cls)[1] == "o.") else None
        if st is None:
            n = parse(cls)
            b = rend(n[2])
            i = pf.s("dmcoss", "", f"dom {cls} C_ dom {b}")
            return pf.s("sstrdi", [domd(env, b), i]) if False else \
                pf.s("sstrid", [i, domd(env, b)])
    return pf.s("a1i", st, f"( {env.ctx} -> dom {cls} C_ NN0 )")


def topop(F, total=None):
    """Op for ` TOP(F) ` ; ` total ` is a step label for
    ( F : NN0 --> NN0 ) (closed) to use ~ stktopbrf ."""
    TP = TOP(F)

    def fn(stk):
        stk.need(1)
        a = stk.e[0]
        r = stk.drop(1)
        out = Stk([f"( {F} ` {a} )"] + r.e, r.r)
        if total:
            return ("stktopbrf", [f"{F} : NN0 --> NN0", nn(a), nn(str(r))],
                    None, out)
        return ("stktopbr", [nn(a), nn(str(r))], f"{a} e. dom {F}", out)
    return Op(TP, fn)


def topeq(label, text, F, ops, ctxtree, finish, hyps=(), dv=(), pre=None):
    """Theorem ( ctx -> TOP(F) e. StkRec ) computed by ` comp(ops) ` .
    ` finish ( env , phi , out ) ` gives a step
    ( ctx' -> ( phi <-> ( a e. dom F /\\ y = ( ( F ` a ) NCPair r ) ) ) )
    in the context with ` x ` decomposed."""
    pf = Pf()
    TP = TOP(F)
    P = comp(ops)
    ctx = cj(ctxtree) if ctxtree else "T."
    env0 = Env(pf, ctx)
    if ctxtree:
        env0.conj(ctxtree)
    if pre:
        pre(env0)
    m1 = memd(env0, P)
    rp = pf.s("a1i", relstep(pf, P), f"( {ctx} -> Rel {P} )")
    rt = pf.s("a1i", pf.s("relopab", "", f"Rel {TP}"), f"( {ctx} -> Rel {TP} )")
    dp = domd(env0, P)
    dt = domd(env0, TP)
    c1 = f"( {ctx} /\\ m e. NN0 )"
    env = Env(pf, c1, env0)
    env.add(nn("m"), pf.s("simpr", "", f"( {c1} -> m e. NN0 )"))
    dec, D, stk = decomp(env, "m", 1)
    r1, _ = rw(pf, c1, dec, "m", D, f"m {P} o")
    r2, _ = rw(pf, c1, dec, "m", D, f"m {TP} o")
    ch, phi, out = chain(env, ops, stk, "o")
    a, r = stk.e[0], stk.r
    tb = pf.s("stktopbr", "", f"( ( {a} e. NN0 /\\ {r} e. NN0 ) -> ( {D} {TP} o "
              f"<-> ( {a} e. dom {F} /\\ o = ( ( {F} ` {a} ) NCPair {r} ) ) ) )")
    tb = pf.s("syl2anc", [env.nn0(a), env.nn0(r), tb])
    fin = finish(env, phi, out, a, r)
    k1 = pf.s("bitrd", [pf.s("bitrd", [r1, ch]), fin])
    k2 = pf.s("bitr4d", [k1, pf.s("bitrd", [r2, tb])])
    eq = pf.s("stkeqrel", [rp, rt, dp, dt, k2], f"( {ctx} -> {P} = {TP} )",
              name=None)
    pf.s("eqeltrd", [pf.s("eqcomd", eq), m1], name="qed0")
    if not ctxtree:
        pf.s("mptru", "qed0", name="qed")
        concl = f"{TP} e. StkRec"
    else:
        pf.steps[-1] = ("qed",) + pf.steps[-1][1:]
        concl = f"( {ctx} -> {TP} e. StkRec )"
    return T(label, text, concl, pf.steps, hyps=hyps, dv=dv)


def fintot(fstep, val):
    """finish for topeq with a function ` F : NN0 --> NN0 ` (closed step
    maker ` fstep ( pf ) ` ) and ` val ( env , a ) ` giving
    ( ctx -> ( F ` a ) = top of out ) ."""
    def finish(env, phi, out, a, r, F):
        pf = env.pf
        ctx = env.ctx
        d = pf.s("fdm", "", f"( {F} : NN0 --> NN0 -> dom {F} = NN0 )")
        d = pf.s("ax-mp", [fstep(pf), d])
        d = pf.s("a1i", d, f"( {ctx} -> dom {F} = NN0 )")
        e = pf.s("eleqtrrd", [env.nn0(a), d])
        v = val(env, a)
        V = out.e[0]
        o = pf.s("oveq1d", v, f"( {ctx} -> ( ( {F} ` {a} ) NCPair {r} ) = "
                 f"{out} )")
        q = pf.s("eqeq2d", o, f"( {ctx} -> ( o = ( ( {F} ` {a} ) NCPair {r} ) "
                 f"<-> o = {out} ) )")
        q2 = pf.s("anbi2d", q, f"( {ctx} -> ( ( {a} e. dom {F} /\\ o = "
                  f"( ( {F} ` {a} ) NCPair {r} ) ) <-> ( {a} e. dom {F} /\\ "
                  f"o = {out} ) ) )")
        b = pf.s("biantrurd", e, f"( {ctx} -> ( o = {out} <-> ( {a} e. dom {F} "
                 f"/\\ o = {out} ) ) )")
        return pf.s("bitr4d", [b, q2])
    return finish


IDM = "( c e. NN0 |-> c )"
stkidf = add(mptf("stkidf", "The identity on stacks as a mapping.", IDM))


def _stkitid():
    pf = Pf()
    PH = "A e. NN0"
    phi = lambda v: f"{IT('A', v, IDM)} = A"
    a = pf.s("priterval0", "", f"( A e. NN0 -> {IT('A', '0', IDM)} = A )")
    E = f"( ( {PH} /\\ k e. NN0 ) /\\ {phi('k')} )"
    e = Env(pf, E)
    e.conj(A(A(PH, nn("k")), phi("k")))
    s1 = pf.s("pritervalsuc", "", f"( k e. NN0 -> {IT('A', '( k + 1 )', IDM)} "
              f"= ( {IDM} ` {IT('A', 'k', IDM)} ) )")
    s1 = pf.s("syl", [e.nn0("k"), s1])
    s2 = pf.s("fveq2d", e.get(phi("k")), f"( {E} -> ( {IDM} ` "
              f"{IT('A', 'k', IDM)} ) = ( {IDM} ` A ) )")
    s3, _ = mptval(pf, e, IDM, "A")
    step = pf.s("eqtrd", [pf.s("eqtrd", [s1, s2]), s3])
    ind = induct(pf, PH, "n", "k", phi, "K", a, step)
    pf.s("ancoms", ind, f"( ( K e. NN0 /\\ A e. NN0 ) -> {phi('K')} )",
         name="qed0")
    pf.s("ancoms", "qed0", f"( ( A e. NN0 /\\ K e. NN0 ) -> {phi('K')} )",
         name="qed")
    return T("stkitid", "Iterating the identity on stacks.",
             f"( ( A e. NN0 /\\ K e. NN0 ) -> {phi('K')} )", pf.steps,
             dv=["$d u v c $."], cdv=True)


stkitid = add(_stkitid())


def itid(env, K, stk):
    pf = env.pf
    a = str(stk)
    i = pf.s("stkitid", "", f"( ( {a} e. NN0 /\\ {K} e. NN0 ) -> "
             f"{IT(a, K, IDM)} = {a} )")
    return pf.s("syl2anc", [env.nn0(a), env.nn0(K), i]), stk


def topeq2(label, text, F, ops, ctxtree, finish, hyps=(), dv=()):
    return topeq(label, text, F, ops, ctxtree,
                 lambda env, phi, out, a, r: finish(env, phi, out, a, r, F),
                 hyps, dv)


ZF = "( NN0 X. { 0 } )"


def zval(env, a):
    pf = env.pf
    i = pf.s("fvconst2g", "", f"( ( 0 e. NN0 /\\ {a} e. NN0 ) -> ( {ZF} ` {a} ) "
             "= 0 )")
    return pf.s("syl2anc", [env.nn0("0"), env.nn0(a), i])


def zfstep(pf):
    return pf.s("fconst6", pf.s("0nn0", ""), f"{ZF} : NN0 --> NN0")


LCLR = forop([ODEC], IDM, 0, itid, "stkidf")
stktop0 = add(topeq2(
    "stktop0", "The zero function on the top of the stack is a stack "
    "program:  clear the top entry with a loop.", ZF, [LCLR], None,
    fintot(zfstep, zval)))

SUC = "( n e. NN0 |-> ( n + 1 ) )"


def sucfstep(pf):
    i = pf.s("peano2nn0", "", "( n e. NN0 -> ( n + 1 ) e. NN0 )")
    return pf.s("fmpti", [pf.s("eqid", "", f"{SUC} = {SUC}"), i],
                f"{SUC} : NN0 --> NN0")


def sucval(env, a):
    pf = env.pf
    h, _ = sube(pf, "n", a, "( n + 1 )")
    i = pf.s("fvmpt", [h, pf.s("eqid", "", f"{SUC} = {SUC}"),
                       pf.s("ovex", "", f"( {a} + 1 ) e. _V")],
             f"( {a} e. NN0 -> ( {SUC} ` {a} ) = ( {a} + 1 ) )")
    return pf.s("syl", [env.nn0(a), i])


stktopsuc = add(topeq2(
    "stktopsuc", "The successor function on the top of the stack is a "
    "stack program.", SUC, [OINC], None, fintot(sucfstep, sucval),
    dv=["$d n x y $."]))


def selfval(env, a):
    return None


def fin12(which):
    def fstep(pf):
        return pf.s(f"nc{which}f", "", f"NC{which} : NN0 --> NN0")

    def val(env, a):
        F = f"NC{which}"
        return env.pf.s("eqidd", "", f"( {env.ctx} -> ( {F} ` {a} ) = "
                        f"( {F} ` {a} ) )")
    return fintot(fstep, val)


stktop1st = add(topeq2(
    "stktop1st", "The first unpairing function ~ df-nc1st on the top of "
    "the stack is a stack program.", "NC1st", [OUNP, OSWP, OPOP], None,
    fin12("1st")))
stktop2nd = add(topeq2(
    "stktop2nd", "The second unpairing function ~ df-nc2nd on the top of "
    "the stack is a stack program.", "NC2nd", [OUNP, OPOP], None,
    fin12("2nd")))

PMF = "F e. ( NN0 ^pm NN0 )"
PMG = "G e. ( NN0 ^pm NN0 )"
CFG = A(A(PMF, PMG), A(f"{TOP('F')} e. StkRec", f"{TOP('G')} e. StkRec"))


def fin_co(env, phi, out, a, r):
    pf = env.pf
    ctx = env.ctx
    FG = "( F o. G )"
    TR = f"( {a} e. dom {FG} /\\ o = ( ( {FG} ` {a} ) NCPair {r} ) )"
    fg = pf.s("syl", [env.get(PMG), pf.s("pmfun", "", f"( {PMG} -> Fun G )")])
    e2 = env.ext(f"{a} e. dom G")
    c2 = e2.ctx
    fg2 = pf.s("adantr", fg, f"( {c2} -> Fun G )")
    d = pf.s("dmfco", "", f"( ( Fun G /\\ {a} e. dom G ) -> ( {a} e. dom {FG} "
             f"<-> ( G ` {a} ) e. dom F ) )")
    d = pf.s("syl2anc", [fg2, e2.get(f"{a} e. dom G"), d])
    v = pf.s("fvco", "", f"( ( Fun G /\\ {a} e. dom G ) -> ( {FG} ` {a} ) = "
             f"( F ` ( G ` {a} ) ) )")
    v = pf.s("syl2anc", [fg2, e2.get(f"{a} e. dom G"), v])
    v2 = pf.s("oveq1d", v, f"( {c2} -> ( ( {FG} ` {a} ) NCPair {r} ) = "
              f"( ( F ` ( G ` {a} ) ) NCPair {r} ) )")
    v3 = pf.s("eqeq2d", v2, f"( {c2} -> ( o = ( ( {FG} ` {a} ) NCPair {r} ) <-> "
              f"o = ( ( F ` ( G ` {a} ) ) NCPair {r} ) ) )")
    k = pf.s("anbi12d", [d, v3])
    k2 = pf.s("pm5.32da", k)
    m0 = pf.s("dmcoss", "", f"dom {FG} C_ dom G")
    m1 = pf.s("sseli", m0, f"( {a} e. dom {FG} -> {a} e. dom G )")
    m2 = pf.s("adantr", m1, f"( {TR} -> {a} e. dom G )")
    m3 = pf.s("a1i", m2, f"( {ctx} -> ( {TR} -> {a} e. dom G ) )")
    m4 = pf.s("pm4.71rd", m3)
    return pf.s("bicomd", pf.s("bitrd", [m4, k2]))


stktopco = add(topeq(
    "stktopco", "The composition of two partial functions on the top of the "
    "stack is computed by the composition of the stack programs.",
    "( F o. G )", [topop("G"), topop("F")], CFG, fin_co))


def fin_pair(env, phi, out, a, r):
    pf = env.pf
    ctx = env.ctx
    FG = "( F prPair G )"
    PV = f"( ( F ` {a} ) NCPair ( G ` {a} ) )"
    fv = pf.s("elexd", env.get(PMF))
    gv = pf.s("elexd", env.get(PMG))
    dn = pf.s("prpairfn", "", f"( ( F e. _V /\\ G e. _V ) -> {FG} Fn "
              "( dom F i^i dom G ) )")
    dn = pf.s("syl2anc", [fv, gv, dn])
    dn = pf.s("fndmd", dn)
    e1 = pf.s("eleq2d", dn, f"( {ctx} -> ( {a} e. dom {FG} <-> {a} e. "
              "( dom F i^i dom G ) ) )")
    e2 = pf.s("bitrdi", [e1, pf.s("elin", "", f"( {a} e. ( dom F i^i dom G ) "
                                  f"<-> ( {a} e. dom F /\\ {a} e. dom G ) )")])
    c = f"( {a} e. dom F /\\ {a} e. dom G )"
    E2 = env.ext(c)
    c2 = E2.ctx
    i1 = pf.s("elin", "", f"( {a} e. ( dom F i^i dom G ) <-> {c} )")
    i2 = pf.s("sylibr", [E2.get(c), i1])
    w = pf.s("prpairfv", "", f"( ( ( F e. _V /\\ G e. _V ) /\\ {a} e. "
             f"( dom F i^i dom G ) ) -> ( {FG} ` {a} ) = {PV} )")
    w = pf.s("syl2anc", [pf.s("jca", [E2.get("F e. _V") if False else
                                      pf.s("adantr", fv, f"( {c2} -> F e. _V )"),
                                      pf.s("adantr", gv, f"( {c2} -> G e. _V )")]),
                         i2, w])
    w2 = pf.s("oveq1d", w, f"( {c2} -> ( ( {FG} ` {a} ) NCPair {r} ) = "
              f"( {PV} NCPair {r} ) )")
    w3 = pf.s("eqeq2d", w2, f"( {c2} -> ( o = ( ( {FG} ` {a} ) NCPair {r} ) <-> "
              f"o = ( {PV} NCPair {r} ) ) )")
    w4 = pf.s("pm5.32da", w3)
    a1 = pf.s("anbi1d", e2, f"( {ctx} -> ( ( {a} e. dom {FG} /\\ o = "
              f"( ( {FG} ` {a} ) NCPair {r} ) ) <-> ( {c} /\\ o = "
              f"( ( {FG} ` {a} ) NCPair {r} ) ) ) )")
    a2 = pf.s("bitrd", [a1, w4])
    a3 = pf.s("anass", "", f"( ( {c} /\\ o = ( {PV} NCPair {r} ) ) <-> "
              f"( {a} e. dom F /\\ ( {a} e. dom G /\\ o = ( {PV} NCPair {r} ) ) ) )")
    return pf.s("bicomd", pf.s("bitrdi", [a2, a3]))


stktoppair = add(topeq(
    "stktoppair", "The pairing ~ df-prpair of two partial functions on the "
    "top of the stack is a stack program:  duplicate the argument, compute "
    "both functions and pair the results.",
    "( F prPair G )", [ODUP, topop("F"), OSWP, topop("G"), OSWP, OPAIR],
    CFG, fin_pair))


def _stktoppm():
    pf = Pf()
    TP = TOP("F")
    B3 = ("( ( x e. NN0 /\\ ( NC1st ` x ) e. dom F ) /\\ y = ( ( F ` ( NC1st ` "
          "x ) ) NCPair ( NC2nd ` x ) ) )")
    a = pf.s("df-3an", "", f"( {TOPB('F')} <-> {B3} )")
    b = pf.s("opabbii", a, f"{TP} = {{ <. x , y >. | {B3} }}")
    c = pf.s("funopab4", "", f"Fun {{ <. x , y >. | {B3} }}")
    d = pf.s("funeqi", b, f"( Fun {TP} <-> Fun {{ <. x , y >. | {B3} }} )")
    fn = pf.s("mpbir", [c, d])
    fn = pf.s("a1i", fn, f"( {PMF} -> Fun {TP} )")
    dm = pf.s("a1i", pf.s("stktopdm", "", f"dom {TP} C_ NN0"),
              f"( {PMF} -> dom {TP} C_ NN0 )")
    # ran : every value is a pair of nonnegative integers.
    E = f"( {PMF} /\\ x {TP} y )"
    env = Env(pf, E)
    env.add(PMF, pf.s("simpl", "", f"( {E} -> {PMF} )"))
    h = pf.s("simpr", "", f"( {E} -> x {TP} y )")
    rl = pf.s("relopab", "", f"Rel {TP}")
    s1, w1 = subw(pf, "x", "x", TOPB("F")) if False else (None, None)
    vx = pf.s("brrelex1i", rl, f"( x {TP} y -> x e. _V )")
    vy = pf.s("brrelex2i", rl, f"( x {TP} y -> y e. _V )")
    eq = pf.s("eqid", "", f"{TP} = {TP}")
    hb1 = pf.s("biidd", "", f"( x = x -> ( {TOPB('F')} <-> {TOPB('F')} ) )") \
        if False else None
    ab = pf.s("brab2a", "", "") if False else None
    # Use the defining property via ~ brabg on sets.
    i1 = pf.s("id", "", f"( x = x -> x = x )") if False else None
    hx, wx = subw(pf, "x", "t", TOPB("F"))
    hy, wy = subw(pf, "y", "w", wx)
    br = pf.s("brabg", [hx, hy, eq], f"( ( t e. _V /\\ w e. _V ) -> "
              f"( t {TP} w <-> {wy} ) )")
    br = pf.s("mp2an", [pf.s("vex", "", "t e. _V"), pf.s("vex", "", "w e. _V"),
                        br])
    E2 = f"( {PMF} /\\ t {TP} w )"
    e2 = Env(pf, E2)
    e2.add(PMF, pf.s("simpl", "", f"( {E2} -> {PMF} )"))
    k = pf.s("sylib", [pf.s("simpr", "", f"( {E2} -> t {TP} w )"), br])
    e2.add(nn("t"), pf.s("simp1d", k))
    e2.add("( NC1st ` t ) e. dom F", pf.s("simp2d", k))
    wq = pf.s("simp3d", k)
    V = "( ( F ` ( NC1st ` t ) ) NCPair ( NC2nd ` t ) )"
    vn = e2.nn0(V)
    wn = pf.s("eqeltrd", [wq, vn])
    rn = pf.s("ex", wn)
    # ran TP C_ NN0 via ( w e. ran TP -> w e. NN0 ).
    el = pf.s("vex", "", "w e. _V")
    el2 = pf.s("elrn", el, f"( w e. ran {TP} <-> E. t t {TP} w )")
    ex = pf.s("exlimdv", rn, f"( {PMF} -> ( E. t t {TP} w -> w e. NN0 ) )")
    ex2 = pf.s("syl5bi", [el2, ex]) if False else \
        pf.s("biimtrid", [el2, ex], f"( {PMF} -> ( w e. ran {TP} -> w e. NN0 ) )")
    rs = pf.s("ssrdv", ex2, f"( {PMF} -> ran {TP} C_ NN0 )")
    i = pf.s("prlempm", "", f"( ( Fun {TP} /\\ dom {TP} C_ NN0 /\\ ran {TP} "
             f"C_ NN0 ) -> {TP} e. ( NN0 ^pm NN0 ) )")
    pf.s("syl3anc", [fn, dm, rs, i], name="qed")
    return T("stktoppm", "The partial function on the top entry, see "
             "~ stktopbr , of a partial function on ` NN0 ` is a partial "
             "function on ` NN0 ` .",
             f"( {PMF} -> {TP} e. ( NN0 ^pm NN0 ) )", pf.steps)


stktoppm = add(_stktoppm())


def _stktopeldm():
    pf = Pf()
    ctx = "( A e. NN0 /\\ R e. NN0 )"
    X = "( A NCPair R )"
    TP = TOP("F")
    V = "( ( F ` A ) NCPair R )"
    a = pf.s("eldmg", "", f"( {X} e. NN0 -> ( {X} e. dom {TP} <-> "
             f"E. w {X} {TP} w ) )")
    a = pf.s("syl", [pf.s("ncpaircl", "", f"( {ctx} -> {X} e. NN0 )"), a])
    b = pf.s("stktopbr", "", f"( {ctx} -> ( {X} {TP} w <-> ( A e. dom F /\\ "
             f"w = {V} ) ) )")
    c = pf.s("exbidv", b, f"( {ctx} -> ( E. w {X} {TP} w <-> E. w ( A e. dom F "
             f"/\\ w = {V} ) ) )")
    d = pf.s("19.42v", "", f"( E. w ( A e. dom F /\\ w = {V} ) <-> ( A e. dom F "
             f"/\\ E. w w = {V} ) )")
    e = pf.s("isseti", pf.s("ovex", "", f"{V} e. _V"), f"E. w w = {V}")
    f = pf.s("biantru", e, f"( A e. dom F <-> ( A e. dom F /\\ E. w w = {V} ) )")
    g = pf.s("bitr4i", [d, f])
    pf.s("bitrdi", [pf.s("bitrd", [a, c]), g], name="qed")
    return T("stktopeldm", "The domain of the partial function on the top "
             "entry, see ~ stktopbr .",
             f"( {ctx} -> ( {X} e. dom {TP} <-> A e. dom F ) )", pf.steps)


stktopeldm = add(_stktopeldm())


def _stktopfv():
    pf = Pf()
    ctx = f"( {PMF} /\\ A e. dom F /\\ R e. NN0 )"
    X = "( A NCPair R )"
    TP = TOP("F")
    V = "( ( F ` A ) NCPair R )"
    env = Env(pf, ctx)
    env.conj(A3(PMF, "A e. dom F", nn("R")))
    d = pf.s("elpmi", "", f"( {PMF} -> ( F : dom F --> NN0 /\\ dom F C_ NN0 ) )")
    d = pf.s("simprd", pf.s("syl", [env.get(PMF), d]))
    an = pf.s("sseldd", [d, env.get("A e. dom F")], f"( {ctx} -> A e. NN0 )")
    env.add(nn("A"), an)
    b = pf.s("stktopbr", "", f"( ( A e. NN0 /\\ R e. NN0 ) -> ( {X} {TP} {V} <-> "
             f"( A e. dom F /\\ {V} = {V} ) ) )")
    b = pf.s("syl2anc", [an, env.nn0("R"), b])
    c = pf.s("jca", [env.get("A e. dom F"), pf.s("eqidd", "", f"( {ctx} -> {V} "
                                                  f"= {V} )")])
    c = pf.s("mpbird", [c, b])
    fn = pf.s("syl", [env.get(PMF), pf.s("stktoppm", "", f"( {PMF} -> {TP} e. "
                                         "( NN0 ^pm NN0 ) )")])
    fn = pf.s("syl", [fn, pf.s("pmfun", "", f"( {TP} e. ( NN0 ^pm NN0 ) -> "
                               f"Fun {TP} )")])
    i = pf.s("funbrfv", "", f"( Fun {TP} -> ( {X} {TP} {V} -> ( {TP} ` {X} ) "
             f"= {V} ) )")
    pf.s("sylc", [fn, c, i], name="qed")
    return T("stktopfv", "Value of the partial function on the top entry, "
             "see ~ stktopbr .",
             f"( {ctx} -> ( {TP} ` {X} ) = {V} )", pf.steps)


stktopfv = add(_stktopfv())

STEPE = ("( ( NC1st ` e ) NCPair ( ( ( NC1st ` ( NC2nd ` e ) ) + 1 ) NCPair "
         "( G ` e ) ) )")
STEPF = f"( e e. dom G |-> {STEPE} )"


def stepval(X):
    return (f"( ( NC1st ` {X} ) NCPair ( ( ( NC1st ` ( NC2nd ` {X} ) ) + 1 ) "
            f"NCPair ( G ` {X} ) ) )")


def _stkstepdm():
    pf = Pf()
    a = pf.s("ovex", "", f"{STEPE} e. _V")
    b = pf.s("rgenw", a, f"A. e e. dom G {STEPE} e. _V")
    c = pf.s("dmmptg", "", f"( A. e e. dom G {STEPE} e. _V -> dom {STEPF} = "
             "dom G )")
    pf.s("ax-mp", [b, c], name="qed")
    return T("stkstepdm", "Lemma for ~ stktoprec :  the domain of the step "
             "of primitive recursion.", f"dom {STEPF} = dom G", pf.steps)


stkstepdm = add(_stkstepdm())


def _stkstepfv():
    pf = Pf()
    ctx = f"( {PMG} /\\ E e. dom G )"
    env = Env(pf, ctx)
    env.conj(A(PMG, "E e. dom G"))
    h, EX = sube(pf, "e", "E", STEPE)
    assert norm(EX) == norm(stepval("E"))
    v = pf.s("fvmptd3", [pf.s("eqid", "", f"{STEPF} = {STEPF}"), h,
                         env.get("E e. dom G"),
                         pf.s("a1i", pf.s("ovex", "", f"{EX} e. _V"),
                              f"( {ctx} -> {EX} e. _V )")],
             f"( {ctx} -> ( {STEPF} ` E ) = {EX} )", name="qed")
    return T("stkstepfv", "Lemma for ~ stktoprec :  value of the step of "
             "primitive recursion.",
             f"( {ctx} -> ( {STEPF} ` E ) = {stepval('E')} )", pf.steps,
             dv=["$d e E $."])


stkstepfv = add(_stkstepfv())


def _stksteppm():
    pf = Pf()
    fn = pf.s("a1i", pf.s("funmpt", "", f"Fun {STEPF}"),
              f"( {PMG} -> Fun {STEPF} )")
    d = pf.s("elpmi", "", f"( {PMG} -> ( G : dom G --> NN0 /\\ dom G C_ NN0 ) )")
    d = pf.s("simprd", d)
    dm = pf.s("eqsstrid", [pf.s("stkstepdm", "", f"dom {STEPF} = dom G"), d])
    E = f"( {PMG} /\\ e e. dom G )"
    env = Env(pf, E)
    env.conj(A(PMG, "e e. dom G"))
    env.add(nn("e"), pf.s("sseldd", [pf.s("adantr", d, f"( {E} -> dom G C_ NN0 )"),
                                     env.get("e e. dom G")],
                          f"( {E} -> e e. NN0 )"))
    vn = env.nn0(STEPE)
    r = pf.s("ralrimiva", vn, f"( {PMG} -> A. e e. dom G {STEPE} e. NN0 )")
    eq = pf.s("eqid", "", f"{STEPF} = {STEPF}")
    rn = pf.s("rnmptss", eq, f"( A. e e. dom G {STEPE} e. NN0 -> ran {STEPF} "
              "C_ NN0 )")
    rn = pf.s("syl", [r, rn])
    i = pf.s("prlempm", "", f"( ( Fun {STEPF} /\\ dom {STEPF} C_ NN0 /\\ "
             f"ran {STEPF} C_ NN0 ) -> {STEPF} e. ( NN0 ^pm NN0 ) )")
    pf.s("syl3anc", [fn, dm, rn, i], name="qed")
    return T("stksteppm", "Lemma for ~ stktoprec :  the step of primitive "
             "recursion is a partial function on ` NN0 ` .",
             f"( {PMG} -> {STEPF} e. ( NN0 ^pm NN0 ) )", pf.steps)


stksteppm = add(_stksteppm())


def fin_step(env, phi, out, a, r):
    pf = env.pf
    ctx = env.ctx
    F = STEPF
    V = stepval(a)
    dmeq = pf.s("a1i", pf.s("stkstepdm", "", f"dom {STEPF} = dom G"),
                f"( {ctx} -> dom {STEPF} = dom G )")
    e1 = pf.s("eleq2d", dmeq, f"( {ctx} -> ( {a} e. dom {STEPF} <-> {a} e. "
              "dom G ) )")
    E2 = env.ext(f"{a} e. dom G")
    c2 = E2.ctx
    v = pf.s("stkstepfv", "", f"( ( {PMG} /\\ {a} e. dom G ) -> ( {STEPF} ` "
             f"{a} ) = {V} )")
    v = pf.s("syl2anc", [E2.get(PMG), E2.get(f"{a} e. dom G"), v])
    v2 = pf.s("oveq1d", v, f"( {c2} -> ( ( {STEPF} ` {a} ) NCPair {r} ) = "
              f"( {V} NCPair {r} ) )")
    v3 = pf.s("eqeq2d", v2, f"( {c2} -> ( o = ( ( {STEPF} ` {a} ) NCPair {r} ) "
              f"<-> o = ( {V} NCPair {r} ) ) )")
    v4 = pf.s("pm5.32da", v3)
    a1 = pf.s("anbi1d", e1, f"( {ctx} -> ( ( {a} e. dom {STEPF} /\\ o = "
              f"( ( {STEPF} ` {a} ) NCPair {r} ) ) <-> ( {a} e. dom G /\\ o = "
              f"( ( {STEPF} ` {a} ) NCPair {r} ) ) ) )")
    assert norm(phi) == norm(f"( {a} e. dom G /\\ o = ( {V} NCPair {r} ) )"), phi
    return pf.s("bicomd", pf.s("bitrd", [a1, v4]))


STEPOPS = [ODUP, topop("G"), OSWP, OUNP, OSWP, OUNP, OSWP, OPOP, OINC, OROT,
           OSWP, OPAIR, OSWP, OPAIR]
stktopstep = add(topeq(
    "stktopstep", "Lemma for ~ stktoprec :  the step of primitive recursion "
    "on the top of the stack is a stack program.", STEPF, STEPOPS,
    A(PMG, f"{TOP('G')} e. StkRec"), fin_step))

RR = "( F prRec G )"
PFG = A(PMF, PMG)


def _stkrecdmf():
    pf = Pf()
    PH = f"( ( {PMF} /\\ {PMG} ) /\\ A e. NN0 )"
    phi = lambda v: f"( ( A NCPair {v} ) e. dom {RR} -> A e. dom F )"
    b = pf.s("prrecdm0", "", f"( {PH} -> ( ( A NCPair 0 ) e. dom {RR} <-> "
             "A e. dom F ) )")
    base = pf.s("biimpd", b)
    E = f"( ( {PH} /\\ k e. NN0 ) /\\ {phi('k')} )"
    p1 = pf.s("simpll", "", f"( {E} -> {PH} )")
    W = f"( A NCPair ( k NCPair ( {RR} ` ( A NCPair k ) ) ) )"
    i = pf.s("prrecdmsuc", "", f"( ( ( {PMF} /\\ {PMG} ) /\\ ( A e. NN0 /\\ "
             f"k e. NN0 ) ) -> ( ( A NCPair ( k + 1 ) ) e. dom {RR} <-> "
             f"( ( A NCPair k ) e. dom {RR} /\\ {W} e. dom G ) ) )")
    a1 = pf.s("simpld", p1)
    a2 = pf.s("simprd", p1)
    a3 = pf.s("simplr", "", f"( {E} -> k e. NN0 )")
    i = pf.s("syl12anc", [a1, a2, a3, i])
    j = pf.s("biimpd", i)
    j2 = pf.s("syl6", [j, pf.s("simpl", "", f"( ( ( A NCPair k ) e. dom {RR} /\\ "
                                 f"{W} e. dom G ) -> ( A NCPair k ) e. dom {RR} )")])
    ih = pf.s("simpr", "", f"( {E} -> {phi('k')} )")
    step = pf.s("syld", [j2, ih])
    ind = induct(pf, PH, "n", "k", phi, "K", base, step)
    pf.s("3impa", ind, name="qed")
    return T("stkrecdmf", "Lemma for ~ stktoprec :  if a primitive "
             "recursion ~ df-prrec is defined at ` ( A NCPair K ) ` , then "
             "its first function is defined at ` A ` .",
             f"( ( ( {PMF} /\\ {PMG} ) /\\ A e. NN0 /\\ K e. NN0 ) -> "
             f"{phi('K')} )", pf.steps)


stkrecdmf = add(_stkrecdmf())

SS = TOP(STEPF)
X0 = "( ( A NCPair ( 0 NCPair ( F ` A ) ) ) NCPair R )"


def Wr(j, a="A"):
    return f"( {a} NCPair ( {j} NCPair ( {RR} ` ( {a} NCPair {j} ) ) ) )"


def claimT(j):
    it = IT(X0, j, SS)
    return A(f"( {it} e. NN0 <-> ( A NCPair {j} ) e. dom {RR} )",
             f"( ( A NCPair {j} ) e. dom {RR} -> {it} = ( {Wr(j)} NCPair R ) )")


def claim(j):
    return cj(claimT(j))


def _stkitrec():
    pf = Pf()
    PHT = A(A(PMF, PMG), A("A e. dom F", nn("R")))
    PH = cj(PHT)
    env = Env(pf, PH)
    env.conj(PHT)
    it0 = IT(X0, "0", SS)
    i0 = pf.s("priterval0", "", f"( {X0} e. NN0 -> {it0} = {X0} )")
    i0 = pf.s("syl", [env.nn0(X0), i0])
    d0 = pf.s("prrecdm0", "", f"( ( ( {PMF} /\\ {PMG} ) /\\ A e. NN0 ) -> "
              f"( ( A NCPair 0 ) e. dom {RR} <-> A e. dom F ) )")
    d0 = pf.s("syl2anc", [env.get(f"( {PMF} /\\ {PMG} )"), env.nn0("A"), d0])
    b1 = pf.s("mpbird", [env.get("A e. dom F"), d0])
    b2 = pf.s("eqeltrd", [i0, env.nn0(X0)])
    f1 = pf.s("2thd", [b2, b1])
    v0 = pf.s("prrecfv0", "", f"( ( ( {PMF} /\\ {PMG} ) /\\ A e. NN0 ) -> "
              f"( {RR} ` ( A NCPair 0 ) ) = ( F ` A ) )")
    v0 = pf.s("syl2anc", [env.get(f"( {PMF} /\\ {PMG} )"), env.nn0("A"), v0])
    v1, got = rwe(pf, PH, v0, f"( {RR} ` ( A NCPair 0 ) )", "( F ` A )",
                  f"( {Wr('0')} NCPair R )")
    assert norm(got) == norm(X0)
    v2 = pf.s("eqtr4d", [i0, v1])
    f2 = pf.s("a1d", v2, f"( {PH} -> ( ( A NCPair 0 ) e. dom {RR} -> {it0} = "
              f"( {Wr('0')} NCPair R ) ) )")
    base = pf.s("jca", [f1, f2])
    # Step.
    E = f"( ( {PH} /\\ k e. NN0 ) /\\ {claim('k')} )"
    e = Env(pf, E)
    e.conj(A(A(PHT, nn("k")), claimT("k")))
    ih1 = e.get(f"( {IT(X0, 'k', SS)} e. NN0 <-> ( A NCPair k ) e. dom {RR} )")
    ih2 = e.get(f"( ( A NCPair k ) e. dom {RR} -> {IT(X0, 'k', SS)} = "
                f"( {Wr('k')} NCPair R ) )")
    spm = pf.s("syl", [e.get(PMG), pf.s("stksteppm", "", f"( {PMG} -> {STEPF} "
                                        "e. ( NN0 ^pm NN0 ) )")])
    e.add(f"{STEPF} e. ( NN0 ^pm NN0 )", spm)
    sspm = pf.s("syl", [spm, pf.s("stktoppm", "", f"( {STEPF} e. ( NN0 ^pm NN0 ) "
                                  f"-> {SS} e. ( NN0 ^pm NN0 ) )")])
    e.add(f"{SS} e. ( NN0 ^pm NN0 )", sspm)
    e.add(f"{RR} e. ( NN0 ^pm NN0 )", pf.s("a1i", pf.s("prrecpm", "",
                                     f"{RR} e. ( NN0 ^pm NN0 )"),
                                     f"( {E} -> {RR} e. ( NN0 ^pm NN0 ) )"))
    itk, itk1 = IT(X0, "k", SS), IT(X0, "( k + 1 )", SS)
    p1 = pf.s("pritervalsuc", "", f"( k e. NN0 -> {itk1} = ( {SS} ` {itk} ) )")
    p1 = pf.s("syl", [e.nn0("k"), p1])
    p1b = pf.s("eleq1d", p1, f"( {E} -> ( {itk1} e. NN0 <-> ( {SS} ` {itk} ) "
               "e. NN0 ) )")
    p1c = pf.s("prlempmeldm", "", f"( {SS} e. ( NN0 ^pm NN0 ) -> ( {itk} e. dom "
               f"{SS} <-> ( {SS} ` {itk} ) e. NN0 ) )")
    p1c = pf.s("syl", [sspm, p1c])
    q1 = pf.s("bitr4d", [p1b, p1c])
    p2 = pf.s("a1i", pf.s("stktopdm", "", f"dom {SS} C_ NN0"),
              f"( {E} -> dom {SS} C_ NN0 )")
    p2 = pf.s("sseld", p2, f"( {E} -> ( {itk} e. dom {SS} -> {itk} e. NN0 ) )")
    p3 = pf.s("pm4.71rd", p2)
    W = Wr("k")
    E4 = e.ext(f"{itk} e. NN0")
    c4 = E4.ctx
    d1 = pf.s("mpbid", [E4.get(f"{itk} e. NN0"), E4.get(
        f"( {itk} e. NN0 <-> ( A NCPair k ) e. dom {RR} )")])
    E4.add(f"( A NCPair k ) e. dom {RR}", d1)
    d2 = pf.s("mpd", [d1, E4.get(f"( ( A NCPair k ) e. dom {RR} -> {itk} = "
                                f"( {W} NCPair R ) )")])
    d3 = pf.s("eleq1d", d2, f"( {c4} -> ( {itk} e. dom {SS} <-> ( {W} NCPair R ) "
              f"e. dom {SS} ) )")
    d4 = pf.s("stktopeldm", "", f"( ( {W} e. NN0 /\\ R e. NN0 ) -> ( ( {W} "
              f"NCPair R ) e. dom {SS} <-> {W} e. dom {STEPF} ) )")
    d4 = pf.s("syl2anc", [E4.nn0(W), E4.nn0("R"), d4])
    dmq = pf.s("a1i", pf.s("stkstepdm", "", f"dom {STEPF} = dom G"),
               f"( {c4} -> dom {STEPF} = dom G )")
    d5 = pf.s("eleq2d", dmq, f"( {c4} -> ( {W} e. dom {STEPF} <-> {W} e. "
              "dom G ) )")
    d6 = pf.s("bitrd", [pf.s("bitrd", [d3, d4]), d5])
    p5 = pf.s("pm5.32da", d6)
    p6 = pf.s("anbi1d", ih1, f"( {E} -> ( ( {itk} e. NN0 /\\ {W} e. dom G ) <-> "
              f"( ( A NCPair k ) e. dom {RR} /\\ {W} e. dom G ) ) )")
    p7 = pf.s("prrecdmsuc", "", f"( ( ( {PMF} /\\ {PMG} ) /\\ ( A e. NN0 /\\ "
              f"k e. NN0 ) ) -> ( ( A NCPair ( k + 1 ) ) e. dom {RR} <-> "
              f"( ( A NCPair k ) e. dom {RR} /\\ {W} e. dom G ) ) )")
    p7 = pf.s("syl12anc", [e.get(PMF), e.get(PMG), e.nn0("A"), e.nn0("k"), p7]) \
        if False else pf.s("syl2anc", [e.get(f"( {PMF} /\\ {PMG} )"),
                                       pf.s("jca", [e.nn0("A"), e.nn0("k")]), p7])
    first = pf.s("bitr4d", [pf.s("bitrd", [pf.s("bitrd", [pf.s("bitrd", [q1, p3]),
                                                          p5]), p6]), p7])
    E5 = e.ext(f"( A NCPair ( k + 1 ) ) e. dom {RR}")
    c5 = E5.ctx
    q1 = pf.s("mpbid", [E5.get(f"( A NCPair ( k + 1 ) ) e. dom {RR}"),
                        pf.s("adantr", p7, f"( {c5} -> ( ( A NCPair ( k + 1 ) ) "
                             f"e. dom {RR} <-> ( ( A NCPair k ) e. dom {RR} /\\ "
                             f"{W} e. dom G ) ) )")])
    q2 = pf.s("simpld", q1)
    q3 = pf.s("simprd", q1)
    E5.add(f"( A NCPair k ) e. dom {RR}", q2)
    E5.add(f"{W} e. dom G", q3)
    q4 = pf.s("mpd", [q2, E5.get(f"( ( A NCPair k ) e. dom {RR} -> {itk} = "
                                 f"( {W} NCPair R ) )")])
    q5 = pf.s("fveq2d", q4, f"( {c5} -> ( {SS} ` {itk} ) = ( {SS} ` ( {W} NCPair "
              "R ) ) )")
    q5 = pf.s("eqtrd", [E5.get(f"{itk1} = ( {SS} ` {itk} )") if False else
                        pf.s("adantr", p1, f"( {c5} -> {itk1} = ( {SS} ` {itk} ) )"),
                        q5])
    wd = pf.s("eleqtrrd", [q3, pf.s("a1i", pf.s("stkstepdm", "", f"dom {STEPF} = "
                                               "dom G"),
                                    f"( {c5} -> dom {STEPF} = dom G )")])
    q6 = pf.s("stktopfv", "", f"( ( {STEPF} e. ( NN0 ^pm NN0 ) /\\ {W} e. dom "
              f"{STEPF} /\\ R e. NN0 ) -> ( {SS} ` ( {W} NCPair R ) ) = "
              f"( ( {STEPF} ` {W} ) NCPair R ) )")
    q6 = pf.s("syl3anc", [E5.get(f"{STEPF} e. ( NN0 ^pm NN0 )"), wd, E5.nn0("R"), q6])
    q7 = pf.s("stkstepfv", "", f"( ( {PMG} /\\ {W} e. dom G ) -> ( {STEPF} ` "
              f"{W} ) = {stepval(W)} )")
    q7 = pf.s("syl2anc", [E5.get(PMG), q3, q7])
    q8, sv = E5.simp(stepval(W))
    q9 = pf.s("prrecfvsuc", "", f"( ( ( {PMF} /\\ {PMG} ) /\\ ( A e. NN0 /\\ "
              f"k e. NN0 ) ) -> ( {RR} ` ( A NCPair ( k + 1 ) ) ) = ( G ` {W} ) )")
    q9 = pf.s("syl2anc", [E5.get(f"( {PMF} /\\ {PMG} )"),
                          pf.s("jca", [E5.nn0("A"), E5.nn0("k")]), q9])
    q10, got = rwe(pf, c5, pf.s("eqcomd", q9), f"( G ` {W} )",
                   f"( {RR} ` ( A NCPair ( k + 1 ) ) )", sv)
    assert norm(got) == norm(Wr("( k + 1 )")), got
    q11 = pf.s("eqtrd", [pf.s("eqtrd", [q7, q8]), q10])
    q12 = pf.s("oveq1d", q11, f"( {c5} -> ( ( {STEPF} ` {W} ) NCPair R ) = "
               f"( {Wr('( k + 1 )')} NCPair R ) )")
    q13 = pf.s("eqtrd", [pf.s("eqtrd", [q5, q6]), q12])
    second = pf.s("ex", q13)
    step = pf.s("jca", [first, second])
    ind = induct(pf, PH, "n", "k", claim, "J", base, step)
    pf.steps[-1] = ("qed",) + pf.steps[-1][1:]
    return T(
        "stkitrec",
        "Lemma for ~ stktoprec :  the iterates of the step of primitive "
        "recursion on stacks, see ~ stkstepfv , are defined exactly as long "
        "as the primitive recursion ~ df-prrec is defined, and they carry "
        "its values.",
        f"( ( {PH} /\\ J e. NN0 ) -> {claim('J')} )", pf.steps,
        dv=["$d u v x y e G $."])


stkitrec = add(_stkitrec())


RBODY = [ODEC, OSWP, topop(STEPF), OSWP]


def recloop():
    """The loop of ~ stktoprec , see ~ stkfor and ~ stkitrec ."""
    B = comp(RBODY)
    cls = WH(B)

    def custom(env, stk, y):
        pf = env.pf
        ctx = env.ctx
        K = stk.e[0]
        w0 = stk.e[1]
        r = str(stk.drop(2))
        Ar = stk.drop(1)
        Astr = str(Ar)
        a = rend(parse(w0)[0])
        assert norm(w0) == norm(f"( {a} NCPair ( 0 NCPair ( F ` {a} ) ) )"), w0
        h1 = pf.s("elexd", memd(env, B))
        h2 = env.get(f"{SS} e. ( NN0 ^pm NN0 )")
        C2 = f"( {ctx} /\\ ( j e. NN0 /\\ s e. NN0 ) )"
        e2 = Env(pf, C2, env)
        e2.add(nn("j"), pf.s("simprl", "", f"( {C2} -> j e. NN0 )"))
        e2.add(nn("s"), pf.s("simprr", "", f"( {C2} -> s e. NN0 )"))
        dec, D, sstk = decomp(e2, "s", 1)
        X = "( ( j + 1 ) NCPair s )"
        RH = f"( s e. dom {SS} /\\ t = ( j NCPair ( {SS} ` s ) ) )"
        r1, _ = rw(pf, C2, dec, "s", D, f"{X} {B} t")
        r2, RHD = rw(pf, C2, dec, "s", D, RH)
        s1, s2 = sstk.e[0], sstk.r
        ch, phi, out = chain(e2, RBODY, Stk(["( j + 1 )", s1], s2), "t")
        k1 = pf.s("stktopeldm", "", f"( ( {s1} e. NN0 /\\ {s2} e. NN0 ) -> "
                  f"( {D} e. dom {SS} <-> {s1} e. dom {STEPF} ) )")
        k1 = pf.s("syl2anc", [e2.nn0(s1), e2.nn0(s2), k1])
        e3 = e2.ext(f"{s1} e. dom {STEPF}")
        k2 = pf.s("stktopfv", "", f"( ( {STEPF} e. ( NN0 ^pm NN0 ) /\\ {s1} e. "
                  f"dom {STEPF} /\\ {s2} e. NN0 ) -> ( {SS} ` {D} ) = "
                  f"( ( {STEPF} ` {s1} ) NCPair {s2} ) )")
        k2 = pf.s("syl3anc", [e3.get(f"{STEPF} e. ( NN0 ^pm NN0 )"),
                              e3.get(f"{s1} e. dom {STEPF}"), e3.nn0(s2), k2])
        k3 = pf.s("oveq2d", k2, f"( {e3.ctx} -> ( j NCPair ( {SS} ` {D} ) ) = "
                  f"( j NCPair ( ( {STEPF} ` {s1} ) NCPair {s2} ) ) )")
        k4 = pf.s("eqeq2d", k3, f"( {e3.ctx} -> ( t = ( j NCPair ( {SS} ` {D} ) "
                  f") <-> t = ( j NCPair ( ( {STEPF} ` {s1} ) NCPair {s2} ) ) ) )")
        k5 = pf.s("pm5.32da", k4)
        k6 = pf.s("anbi1d", k1, f"( {C2} -> ( ( {D} e. dom {SS} /\\ t = ( j NCPair "
                  f"( {SS} ` {D} ) ) ) <-> ( {s1} e. dom {STEPF} /\\ t = ( j NCPair "
                  f"( {SS} ` {D} ) ) ) ) )")
        k7 = pf.s("bitrd", [k6, k5])
        assert norm(phi) == norm(f"( {s1} e. dom {STEPF} /\\ t = ( j NCPair "
                                  f"( ( {STEPF} ` {s1} ) NCPair {s2} ) ) )"), phi
        h3 = pf.s("bitr4d", [pf.s("bitrd", [r1, ch]), pf.s("bitrd", [r2, k7])])
        F0 = f"( {ctx} /\\ ( {K} e. NN0 /\\ {Astr} e. NN0 ) )"
        IA = IT(Astr, K, SS)
        lp = pf.s("stkfor", [h1, h2, h3], f"( {F0} -> ( ( {K} NCPair {Astr} ) "
                  f"{cls} {y} <-> ( {IA} e. NN0 /\\ {y} = ( 0 NCPair {IA} ) ) ) )")
        idc = pf.s("id", "", f"( {ctx} -> {ctx} )")
        lp2 = pf.s("syl2anc", [idc, pf.s("jca", [env.nn0(K), env.nn0(Astr)]), lp])
        # The iterates, see stkitrec.
        PH = (f"( ( {PMF} /\\ {PMG} ) /\\ ( {a} e. dom F /\\ {r} e. NN0 ) )")
        ph = pf.s("jca", [pf.s("jca", [env.get(PMF), env.get(PMG)]),
                          pf.s("jca", [env.get(f"{a} e. dom F"), env.nn0(r)])])
        ci = norm(cj(claimT(K))).replace("( ( A NCPair ( 0 NCPair ( F ` A ) ) ) "
                                         "NCPair R )", Astr)
        cl = cj(claimT(K))
        cl = cl.replace("( F ` A )", f"( F ` {a} )")
        cl = cl.replace(" R )", f" {r} )")
        cl = cl.replace("( A NCPair", f"( {a} NCPair")
        cl = norm(cl)
        ii = pf.s("stkitrec", "", f"( ( {PH} /\\ {K} e. NN0 ) -> {cl} )")
        ii = pf.s("syl2anc", [ph, env.nn0(K), ii])
        c1 = pf.s("simpld", ii)
        c2 = pf.s("simprd", ii)
        cond = f"( {a} NCPair {K} ) e. dom {RR}"
        Wk = Wr(K, a)
        m1 = pf.s("anbi1d", c1, f"( {ctx} -> ( ( {IA} e. NN0 /\\ {y} = ( 0 NCPair "
                  f"{IA} ) ) <-> ( {cond} /\\ {y} = ( 0 NCPair {IA} ) ) ) )")
        e4 = env.ext(cond)
        m2 = pf.s("mpd", [e4.get(cond), pf.s("adantr", c2, f"( {e4.ctx} -> "
                                              f"( {cond} -> {IA} = ( {Wk} NCPair "
                                              f"{r} ) ) )")])
        m3 = pf.s("oveq2d", m2, f"( {e4.ctx} -> ( 0 NCPair {IA} ) = ( 0 NCPair "
                  f"( {Wk} NCPair {r} ) ) )")
        m4 = pf.s("eqeq2d", m3, f"( {e4.ctx} -> ( {y} = ( 0 NCPair {IA} ) <-> "
                  f"{y} = ( 0 NCPair ( {Wk} NCPair {r} ) ) ) )")
        m5 = pf.s("pm5.32da", m4)
        st = pf.s("bitrd", [pf.s("bitrd", [lp2, m1]), m5])
        return st, cond, Stk(["0", Wk], r)

    return Op(cls, custom=custom)


def fin_rec(env, phi, out, n, r):
    pf = env.pf
    ctx = env.ctx
    a, k = f"( NC1st ` {n} )", f"( NC2nd ` {n} )"
    q1 = pf.s("ncpair1st2nd", "", f"( {n} e. NN0 -> ( {a} NCPair {k} ) = {n} )")
    q1 = pf.s("syl", [env.nn0(n), q1])
    r1, phi2 = rw(pf, ctx, q1, f"( {a} NCPair {k} )", n, phi)
    cond = f"{n} e. dom {RR}"
    TR = f"( {cond} /\\ o = ( ( {RR} ` {n} ) NCPair {r} ) )"
    # phi2 = ( a e. dom F /\\ ( cond /\\ o = ( V NCPair r ) ) )
    p = parse(phi2)
    inner = p[-1]
    Vt = rend(inner[-1][0])
    e3 = env.ext(cond)
    sv, got = e3.simp(Vt)
    assert norm(got) == norm(f"( {RR} ` {n} )"), got
    s2 = pf.s("oveq1d", sv, f"( {e3.ctx} -> ( {Vt} NCPair {r} ) = ( ( {RR} ` {n} ) "
              f"NCPair {r} ) )")
    s3 = pf.s("eqeq2d", s2, f"( {e3.ctx} -> ( o = ( {Vt} NCPair {r} ) <-> o = "
              f"( ( {RR} ` {n} ) NCPair {r} ) ) )")
    s4 = pf.s("pm5.32da", s3)
    s5 = pf.s("anbi2d", s4, f"( {ctx} -> ( ( {a} e. dom F /\\ {rend(inner)} ) <-> "
              f"( {a} e. dom F /\\ {TR} ) ) )")
    dmf = pf.s("stkrecdmf", "", f"( ( ( {PMF} /\\ {PMG} ) /\\ {a} e. NN0 /\\ "
               f"{k} e. NN0 ) -> ( ( {a} NCPair {k} ) e. dom {RR} -> {a} e. dom F ) )")
    dmf = pf.s("syl3anc", [env.get(f"( {PMF} /\\ {PMG} )"), env.nn0(a),
                           env.nn0(k), dmf])
    dmf2 = pf.s("eleq1d", q1, f"( {ctx} -> ( ( {a} NCPair {k} ) e. dom {RR} <-> "
                f"{cond} ) )")
    dmf3 = pf.s("sylbird", [dmf2, dmf]) if False else \
        pf.s("syl5bir", [dmf2, dmf]) if False else None
    dmf3 = pf.s("biimprd", dmf2)
    dmf4 = pf.s("syld", [dmf3, dmf])
    dmf5 = pf.s("adantrd", dmf4, f"( {ctx} -> ( {TR} -> {a} e. dom F ) )")
    s6 = pf.s("pm4.71rd", dmf5)
    return pf.s("bitr4d", [pf.s("bitrd", [r1, s5]), s6])


def recpre(env0):
    pf = env0.pf
    ctx = env0.ctx
    spm = pf.s("syl", [env0.get(PMG), pf.s("stksteppm", "", f"( {PMG} -> "
                                           f"{STEPF} e. ( NN0 ^pm NN0 ) )")])
    env0.add(f"{STEPF} e. ( NN0 ^pm NN0 )", spm)
    sspm = pf.s("syl", [spm, pf.s("stktoppm", "", f"( {STEPF} e. ( NN0 ^pm NN0 ) "
                                  f"-> {SS} e. ( NN0 ^pm NN0 ) )")])
    env0.add(f"{SS} e. ( NN0 ^pm NN0 )", sspm)
    env0.add(f"{RR} e. ( NN0 ^pm NN0 )", pf.s("a1i", pf.s(
        "prrecpm", "", f"{RR} e. ( NN0 ^pm NN0 )"),
        f"( {ctx} -> {RR} e. ( NN0 ^pm NN0 ) )"))
    st = pf.s("stktopstep", "", f"( ( {PMG} /\\ {TOP('G')} e. StkRec ) -> "
              f"{SS} e. StkRec )")
    env0.add(f"{SS} e. StkRec", pf.s("syl2anc", [env0.get(PMG), env0.get(
        f"{TOP('G')} e. StkRec"), st]))


RECOPS = [OUNP, ODUP, topop("F"), OPSH, OPAIR, OSWP, OPAIR, OSWP, recloop(),
          OPOP, OUNP, OPOP, OUNP, OPOP]
stktoprec = add(topeq(
    "stktoprec", "The primitive recursion ~ df-prrec of two partial "
    "functions on the top of the stack is a stack program:  unpair the "
    "argument into ` a ` and ` k ` , compute the first function at ` a ` "
    "and run a counting loop ` k ` times whose step applies the second "
    "function, see ~ stkitrec .", RR, RECOPS, CFG, fin_rec, pre=recpre))


def _stkwhileinv():
    pf = Pf()
    CL = "A. x e. P A. y ( ( ( NC1st ` x ) =/= 0 /\\ x G y ) -> y e. P )"
    C = f"( G e. V /\\ {CL} /\\ ( X e. P /\\ X {LG} Y ) )"
    g = pf.s("simp1", "", f"( {C} -> G e. V )")
    h = pf.s("simp2", "", f"( {C} -> {CL} )")
    xp = pf.s("simp3l", "", f"( {C} -> X e. P )")
    xl = pf.s("simp3r", "", f"( {C} -> X {LG} Y )")
    xy = nn0of(pf, C, g, xl, "X", "Y")
    br = brfacts(pf, C, g, pf.s("simpld", xy), pf.s("simprd", xy), "X", "Y")
    b1 = pf.s("mpbid", [xl, br])
    b2 = pf.s("simpld", b1)
    ty = pf.s("simprd", b1)
    e1 = pf.s("eleq1", "", "( X = Y -> ( X e. P <-> Y e. P ) )")
    e2 = pf.s("syl5ibcom", [xp, e1], f"( {C} -> ( X = Y -> Y e. P ) )")
    rv = relfacts(pf, C, g)
    # x RG y -> ( top x =/= 0 /\\ x G y )
    a1 = pf.s("brresi", pf.s("vex", "", "y e. _V"),
              f"( x {RG} y <-> ( x e. {ZS} /\\ x G y ) )")
    sz, _ = subw(pf, "z", "x", "( NC1st ` z ) =/= 0")
    a2 = pf.s("elrab", sz, f"( x e. {ZS} <-> ( x e. NN0 /\\ ( NC1st ` x ) "
              "=/= 0 ) )")
    a3 = pf.s("simprbi", a2)
    a4 = pf.s("anim1i", a3, f"( ( x e. {ZS} /\\ x G y ) -> ( ( NC1st ` x ) "
              "=/= 0 /\\ x G y ) )")
    a5 = pf.s("sylbi", [a1, a4])
    a6 = pf.s("imim1i", a5, f"( ( ( ( NC1st ` x ) =/= 0 /\\ x G y ) -> y e. P ) "
              f"-> ( x {RG} y -> y e. P ) )")
    a7 = pf.s("alimi", a6, f"( A. y ( ( ( NC1st ` x ) =/= 0 /\\ x G y ) -> "
              f"y e. P ) -> A. y ( x {RG} y -> y e. P ) )")
    a8 = pf.s("ralimi", a7, f"( {CL} -> A. x e. P A. y ( x {RG} y -> y e. P ) )")
    a9 = pf.s("syl", [h, a8])
    i = pf.s("rtrclinv", "", f"( ( ( {RG} e. _V /\\ Rel {RG} ) /\\ A. x e. P "
             f"A. y ( x {RG} y -> y e. P ) /\\ ( X e. P /\\ X {TG} Y ) ) -> "
             "Y e. P )")
    k = f"( {C} /\\ X {TG} Y )"
    i2 = pf.s("syl3anc", [pf.s("adantr", rv, f"( {k} -> ( {RG} e. _V /\\ "
                                 f"Rel {RG} ) )"),
                          pf.s("adantr", a9, f"( {k} -> A. x e. P A. y "
                               f"( x {RG} y -> y e. P ) )"),
                          pf.s("jca", [pf.s("adantr", xp, f"( {k} -> X e. P )"),
                                       pf.s("simpr", "", f"( {k} -> X {TG} Y )")]),
                          i])
    i3 = pf.s("ex", i2)
    j = pf.s("jaod", [e2, i3])
    pf.s("jca", [pf.s("mpd", [b2, j]), ty], name="qed")
    return T(
        "stkwhileinv",
        "Invariant rule for the loop ~ df-stkwhile :  a class ` P ` that is "
        "kept by the steps of ` G ` from stacks with nonzero top contains "
        "the result of the loop, whose top is zero.",
        f"( {C} -> ( Y e. P /\\ ( NC1st ` Y ) = 0 ) )", pf.steps,
        dv=["$d x y z $.", "$d x y G $.", "$d x y P $.", "$d z X $.",
            "$d x y V $.", "$d x y X $.", "$d x y Y $."])


stkwhileinv = add(_stkwhileinv())

PMN = "( prMin ` F )"
PMB = ("( ( x e. NN0 /\\ n e. NN0 ) /\\ ( ( F ` ( x NCPair n ) ) = 0 /\\ "
       "A. m e. ( 0 ..^ n ) ( F ` ( x NCPair m ) ) e. NN ) )")


def _stkminbr():
    pf = Pf()
    C = "( F e. V /\\ A e. NN0 /\\ N e. NN0 )"
    OP = f"{{ <. x , n >. | {PMB} }}"
    RH = ("( ( F ` ( A NCPair N ) ) = 0 /\\ A. m e. ( 0 ..^ N ) "
          "( F ` ( A NCPair m ) ) e. NN )")
    v = pf.s("prminval", "", f"( F e. V -> {PMN} = {OP} )")
    v = pf.s("syl", [pf.s("simp1", "", f"( {C} -> F e. V )"), v])
    b = pf.s("breqd", v, f"( {C} -> ( A {PMN} N <-> A {OP} N ) )")
    s1, w1 = subw(pf, "x", "A", PMB)
    s2, w2 = subw(pf, "n", "N", w1)
    eq = pf.s("eqid", "", f"{OP} = {OP}")
    ab = pf.s("brabg", [s1, s2, eq], f"( ( A e. NN0 /\\ N e. NN0 ) -> "
              f"( A {OP} N <-> {w2} ) )")
    ab = pf.s("3adant1", ab, f"( {C} -> ( A {OP} N <-> {w2} ) )")
    an = pf.s("3simpc", "", f"( {C} -> ( A e. NN0 /\\ N e. NN0 ) )")
    c = pf.s("biantrurd", an, f"( {C} -> ( {RH} <-> {w2} ) )")
    pf.s("bitr4d", [pf.s("bitrd", [b, ab]), c], name="qed")
    return T("stkminbr", "The relation given by a minimization ~ df-prmin "
             "of a partial function.",
             f"( {C} -> ( A {PMN} N <-> {RH} ) )", pf.steps,
             dv=["$d m n x A $.", "$d m n x F $.", "$d m n x N $."])


stkminbr = add(_stkminbr())


def XN(n):
    return f"( ( F ` ( A NCPair {n} ) ) NCPair ( ( A NCPair {n} ) NCPair R ) )"


def DN(n):
    return f"( A NCPair {n} ) e. dom F"


NV = f"( {PMN} ` A )"
YF = f"( 0 NCPair ( ( A NCPair {NV} ) NCPair R ) )"
PSB = lambda s, i: (f"( {s} = {XN(i)} /\\ {DN(i)} /\\ A. m e. ( 0 ..^ {i} ) "
                    f"( F ` ( A NCPair m ) ) e. NN )")
PSET = f"{{ s | E. i e. NN0 {PSB('s', 'i')} }}"
CLP = (f"A. x e. {PSET} A. y ( ( ( NC1st ` x ) =/= 0 /\\ x G y ) -> "
       f"y e. {PSET} )")


def elpset(pf, X, sx):
    """Step ( X e. PSET <-> E. i e. NN0 PSB(X, i) ) from ( X e. _V )
    given as a closed step label or None (then elabg with X e. V)."""
    h, got = subw(pf, "s", X, f"E. i e. NN0 {PSB('s', 'i')}")
    return pf.s("elab", [sx, h], f"( {X} e. {PSET} <-> {got} )")


def step5(y):
    return (f"( ( ph /\\ ( n e. NN0 /\\ {DN('n')} ) ) -> ( ( {XN('( n + 1 )')} = "
            f"{y} /\\ {DN('( n + 1 )')} ) <-> {XN('n')} G {y} ) )")


def _stkminloop():
    pf = Pf()
    m5 = step5("y")
    C5 = f"( ph /\\ ( n e. NN0 /\\ {DN('n')} ) )"
    X1, D1 = XN("( n + 1 )"), DN("( n + 1 )")
    k1 = pf.s("bicomd", "step")
    k2 = pf.s("ancom", "", f"( ( {X1} = y /\\ {D1} ) <-> ( {D1} /\\ {X1} = y ) )")
    k3 = pf.s("eqcom", "", f"( {X1} = y <-> y = {X1} )")
    k4 = pf.s("anbi2i", k3, f"( ( {D1} /\\ {X1} = y ) <-> ( {D1} /\\ y = {X1} ) )")
    pf.s("bitrdi", [k1, pf.s("bitri", [k2, k4])], f"( {C5} -> ( {XN('n')} G y "
         f"<-> ( {D1} /\\ y = {X1} ) ) )", name="m5")
    base = Env(pf, "ph")
    base.add("G e. V", "m1")
    base.add(PMF, "m2")
    base.add(nn("A"), "m3")
    base.add(nn("R"), "m4")
    # Closure of the invariant.
    CA = "( ( ph /\\ n e. NN0 ) /\\ " + PSB("x", "n") + " )"
    CC = f"( {CA} /\\ ( ( NC1st ` x ) =/= 0 /\\ x G y ) )"
    e = Env(pf, CC, None)
    e.conj(A(A(A("ph", nn("n")), A3(f"x = {XN('n')}", DN("n"),
                                     f"A. m e. ( 0 ..^ n ) ( F ` ( A NCPair m ) ) e. NN")),
             A("( NC1st ` x ) =/= 0", "x G y")))
    for w, st in (("G e. V", "m1"), (PMF, "m2"), (nn("A"), "m3"), (nn("R"), "m4")):
        e.add(w, pf.s("syl", [e.get("ph"), st]) if False else
              pf.s("adantr", pf.s("adantr", pf.s("adantr", st,
                   f"( ( ph /\\ n e. NN0 ) -> {w} )"), f"( {CA} -> {w} )"),
                   f"( {CC} -> {w} )"))
    xe = e.get(f"x = {XN('n')}")
    fn0 = e.nn0(f"( F ` ( A NCPair n ) )")
    tx = pf.s("nc1stpair", "", f"( ( ( F ` ( A NCPair n ) ) e. NN0 /\\ "
              f"( ( A NCPair n ) NCPair R ) e. NN0 ) -> ( NC1st ` {XN('n')} ) = "
              f"( F ` ( A NCPair n ) ) )")
    tx = pf.s("syl2anc", [fn0, e.nn0("( ( A NCPair n ) NCPair R )"), tx])
    t1 = pf.s("fveq2d", xe, f"( {CC} -> ( NC1st ` x ) = ( NC1st ` {XN('n')} ) )")
    t2 = pf.s("eqtrd", [t1, tx])
    t3 = pf.s("eqnetrrd", [t2, e.get("( NC1st ` x ) =/= 0")])
    i = pf.s("elnnne0", "", f"( ( F ` ( A NCPair n ) ) e. NN <-> ( ( F ` ( A "
             f"NCPair n ) ) e. NN0 /\\ ( F ` ( A NCPair n ) ) =/= 0 ) )")
    fnn = pf.s("sylanbrc", [fn0, t3, i])
    xg = pf.s("mpbid", [e.get("x G y"), pf.s("breq1d", xe, f"( {CC} -> ( x G y "
                                              f"<-> {XN('n')} G y ) )")])
    mc = pf.s("jca", [e.get("ph"), pf.s("jca", [e.nn0("n"), e.get(DN("n"))])])
    mm = pf.s("syl", [mc, "m5"])
    q = pf.s("mpbid", [xg, mm])
    d1 = pf.s("simpld", q)
    y1 = pf.s("simprd", q)
    # A. m e. ( 0 ..^ ( n + 1 ) )
    u1 = pf.s("eleq2i", pf.s("nn0uz", ""), "( n e. NN0 <-> n e. ( ZZ>= ` 0 ) )")
    u2 = pf.s("sylib", [e.nn0("n"), u1])
    u3 = pf.s("fzosplitsn", "", "( n e. ( ZZ>= ` 0 ) -> ( 0 ..^ ( n + 1 ) ) = "
              "( ( 0 ..^ n ) u. { n } ) )")
    u4 = pf.s("syl", [u2, u3])
    PSI = "( F ` ( A NCPair m ) ) e. NN"
    u5 = pf.s("raleqdv", u4, f"( {CC} -> ( A. m e. ( 0 ..^ ( n + 1 ) ) {PSI} <-> "
              f"A. m e. ( ( 0 ..^ n ) u. {{ n }} ) {PSI} ) )")
    u6 = pf.s("ralunb", "", f"( A. m e. ( ( 0 ..^ n ) u. {{ n }} ) {PSI} <-> "
              f"( A. m e. ( 0 ..^ n ) {PSI} /\\ A. m e. {{ n }} {PSI} ) )")
    hs, _ = subw(pf, "m", "n", PSI)
    u7 = pf.s("ralsng", hs, f"( n e. NN0 -> ( A. m e. {{ n }} {PSI} <-> ( F ` "
              "( A NCPair n ) ) e. NN ) )")
    u8 = pf.s("mpbird", [fnn, pf.s("syl", [e.nn0("n"), u7])])
    u9 = pf.s("jca", [e.get(f"A. m e. ( 0 ..^ n ) {PSI}"), u8])
    u10 = pf.s("mpbird", [pf.s("sylibr", [u9, u6]), u5])
    w = pf.s("3jca", [y1, d1, u10])
    w2 = pf.s("peano2nn0", "", "( n e. NN0 -> ( n + 1 ) e. NN0 )")
    w2 = pf.s("syl", [e.nn0("n"), w2])
    hr, got = subw(pf, "i", "( n + 1 )", PSB("y", "i"))
    w3 = pf.s("rspcev", hr, f"( ( ( n + 1 ) e. NN0 /\\ {got} ) -> E. i e. NN0 "
              f"{PSB('y', 'i')} )")
    w4 = pf.s("syl2anc", [w2, w, w3])
    ely = elpset(pf, "y", pf.s("vex", "", "y e. _V"))
    w5 = pf.s("sylibr", [w4, ely])
    w6 = pf.s("ex", w5)
    w7 = pf.s("ex", w6, f"( ( ( ph /\\ n e. NN0 ) ) -> ( {PSB('x', 'n')} -> "
              f"( ( ( NC1st ` x ) =/= 0 /\\ x G y ) -> y e. {PSET} ) ) )") \
        if False else pf.s("ex", w6)
    w8 = pf.s("rexlimdva", w7, f"( ph -> ( E. n e. NN0 {PSB('x', 'n')} -> "
              f"( ( ( NC1st ` x ) =/= 0 /\\ x G y ) -> y e. {PSET} ) ) )")
    elx = elpset(pf, "x", pf.s("vex", "", "x e. _V"))
    hc, _ = subw(pf, "i", "n", PSB("x", "i"))
    cbx = pf.s("cbvrexvw", hc, f"( E. i e. NN0 {PSB('x', 'i')} <-> E. n e. NN0 "
               f"{PSB('x', 'n')} )")
    elx2 = pf.s("bitri", [elx, cbx])
    w9 = pf.s("biimtrid", [elx2, w8], f"( ph -> ( x e. {PSET} -> ( ( ( NC1st ` x ) "
              f"=/= 0 /\\ x G y ) -> y e. {PSET} ) ) )")
    w10 = pf.s("alrimdv", w9, f"( ph -> ( x e. {PSET} -> A. y ( ( ( NC1st ` x ) "
               f"=/= 0 /\\ x G y ) -> y e. {PSET} ) ) )")
    clp = pf.s("ralrimiv", w10, f"( ph -> {CLP} )")
    # Forward direction.
    C0 = f"( ph /\\ {DN('0')} )"
    C1 = f"( {C0} /\\ {XN('0')} {LG} Y )"
    e1 = Env(pf, C1)
    e1.conj(A(A("ph", DN("0")), f"{XN('0')} {LG} Y"))
    for w_, st in (("G e. V", "m1"), (PMF, "m2"), (nn("A"), "m3"), (nn("R"), "m4"),
                   (CLP, clp)):
        e1.add(w_, pf.s("syl", [e1.get("ph"), st]))
    z0 = pf.s("a1i", pf.s("0nn0", ""), f"( {C1} -> 0 e. NN0 )")
    r0 = pf.s("eqidd", "", f"( {C1} -> {XN('0')} = {XN('0')} )")
    f0 = pf.s("fzo0", "", "( 0 ..^ 0 ) = (/)")
    f1 = pf.s("raleqi", f0, f"( A. m e. ( 0 ..^ 0 ) {PSI} <-> A. m e. (/) {PSI} )")
    f2 = pf.s("mpbir", [pf.s("ral0", "", f"A. m e. (/) {PSI}"), f1])
    f3 = pf.s("a1i", f2, f"( {C1} -> A. m e. ( 0 ..^ 0 ) {PSI} )")
    x0 = pf.s("3jca", [r0, e1.get(DN("0")), f3])
    h0, got = subw(pf, "i", "0", PSB(XN("0"), "i"))
    x1 = pf.s("rspcev", h0, f"( ( 0 e. NN0 /\\ {got} ) -> E. i e. NN0 "
              f"{PSB(XN('0'), 'i')} )")
    x2 = pf.s("syl2anc", [z0, x0, x1])
    elx0 = elpset(pf, XN("0"), pf.s("ovex", "", f"{XN('0')} e. _V"))
    x3 = pf.s("sylibr", [x2, elx0])
    iv = pf.s("stkwhileinv", "", f"( ( G e. V /\\ {CLP} /\\ ( {XN('0')} e. "
              f"{PSET} /\\ {XN('0')} {LG} Y ) ) -> ( Y e. {PSET} /\\ "
              "( NC1st ` Y ) = 0 ) )")
    iv = pf.s("syl3anc", [e1.get("G e. V"), e1.get(CLP),
                          pf.s("jca", [x3, e1.get(f"{XN('0')} {LG} Y")]), iv])
    yp = pf.s("simpld", iv)
    ty = pf.s("simprd", iv)
    yv = pf.s("brrelex2i", pf.s("stkwhilerel", "", f"Rel {LG}"),
              f"( {XN('0')} {LG} Y -> Y e. _V )")
    yv = pf.s("syl", [e1.get(f"{XN('0')} {LG} Y"), yv])
    hy, goty = subw(pf, "s", "Y", f"E. i e. NN0 {PSB('s', 'i')}")
    ely = pf.s("elabg", hy, f"( Y e. _V -> ( Y e. {PSET} <-> {goty} ) )")
    ey = pf.s("mpbid", [yp, pf.s("syl", [yv, ely])])
    CD = f"( ( {C1} /\\ i e. NN0 ) /\\ {PSB('Y', 'i')} )"
    e2 = Env(pf, CD, None)
    e2.conj(A(A(C1, nn("i")), A3(f"Y = {XN('i')}", DN("i"),
                                 f"A. m e. ( 0 ..^ i ) {PSI}")))
    for w_ in ("G e. V", PMF, nn("A"), nn("R"), "( NC1st ` Y ) = 0"):
        src = e1.get(w_) if w_ != "( NC1st ` Y ) = 0" else ty
        e2.add(w_, pf.s("adantr", pf.s("adantr", src, f"( ( {C1} /\\ i e. NN0 ) "
                                       f"-> {w_} )"), f"( {CD} -> {w_} )"))
    ye = e2.get(f"Y = {XN('i')}")
    fi = e2.nn0("( F ` ( A NCPair i ) )")
    tx = pf.s("nc1stpair", "", f"( ( ( F ` ( A NCPair i ) ) e. NN0 /\\ "
              f"( ( A NCPair i ) NCPair R ) e. NN0 ) -> ( NC1st ` {XN('i')} ) = "
              "( F ` ( A NCPair i ) ) )")
    tx = pf.s("syl2anc", [fi, e2.nn0("( ( A NCPair i ) NCPair R )"), tx])
    ty2 = pf.s("fveq2d", ye, f"( {CD} -> ( NC1st ` Y ) = ( NC1st ` {XN('i')} ) )")
    fz = pf.s("eqtr3d", [pf.s("eqtrd", [ty2, tx]), e2.get("( NC1st ` Y ) = 0")])
    mbr = pf.s("stkminbr", "", f"( ( F e. ( NN0 ^pm NN0 ) /\\ A e. NN0 /\\ "
               f"i e. NN0 ) -> ( A {PMN} i <-> ( ( F ` ( A NCPair i ) ) = 0 /\\ "
               f"A. m e. ( 0 ..^ i ) {PSI} ) ) )")
    mbr = pf.s("syl3anc", [e2.get(PMF), e2.nn0("A"), e2.nn0("i"), mbr])
    apm = pf.s("mpbird", [pf.s("jca", [fz, e2.get(f"A. m e. ( 0 ..^ i ) {PSI}")]),
                          mbr])
    pfun = pf.s("prminfun", "", f"Fun {PMN}")
    rel = pf.s("ax-mp", [pfun, pf.s("funrel", "", f"( Fun {PMN} -> Rel {PMN} )")])
    adm = pf.s("releldm", "", f"( ( Rel {PMN} /\\ A {PMN} i ) -> A e. dom {PMN} )")
    adm = pf.s("sylancr", [rel, apm, adm])
    nvi = pf.s("funbrfv", "", f"( Fun {PMN} -> ( A {PMN} i -> {NV} = i ) )")
    nvi = pf.s("mpsyl", [pfun, apm, nvi]) if False else \
        pf.s("syl", [apm, pf.s("ax-mp", [pfun, nvi])])
    g1, got1 = rwe(pf, CD, fz, "( F ` ( A NCPair i ) )", "0", XN("i"))
    g2, got2 = rwe(pf, CD, pf.s("eqcomd", nvi), "i", NV, got1)
    assert norm(got2) == norm(YF), got2
    yf = pf.s("eqtrd", [pf.s("eqtrd", [ye, g1]), g2])
    fw0 = pf.s("jca", [adm, yf])
    fw1 = pf.s("ex", fw0)
    fw2 = pf.s("rexlimdva", fw1, f"( {C1} -> ( {goty} -> ( A e. dom {PMN} /\\ "
               f"Y = {YF} ) ) )")
    fw = pf.s("ex", pf.s("mpd", [ey, fw2]))
    # Backward direction.
    CE = f"( ph /\\ A e. dom {PMN} )"
    e3 = Env(pf, CE)
    e3.conj(A("ph", f"A e. dom {PMN}"))
    for w_, st in (("G e. V", "m1"), (PMF, "m2"), (nn("A"), "m3"), (nn("R"), "m4")):
        e3.add(w_, pf.s("syl", [e3.get("ph"), st]))
    pmp = pf.s("a1i", pf.s("prminpm", "", f"{PMN} e. ( NN0 ^pm NN0 )"),
               f"( {CE} -> {PMN} e. ( NN0 ^pm NN0 ) )")
    e3.add(f"{PMN} e. ( NN0 ^pm NN0 )", pmp)
    nv0 = e3.nn0(NV)
    ab = pf.s("funfvbrb", "", f"( Fun {PMN} -> ( A e. dom {PMN} <-> A {PMN} {NV} ) )")
    ab = pf.s("mpbid", [e3.get(f"A e. dom {PMN}"), pf.s("a1i", pf.s("ax-mp",
                        [pfun, ab]), f"( {CE} -> ( A e. dom {PMN} <-> "
                        f"A {PMN} {NV} ) )")])
    mb = pf.s("stkminbr", "", f"( ( F e. ( NN0 ^pm NN0 ) /\\ A e. NN0 /\\ "
              f"{NV} e. NN0 ) -> ( A {PMN} {NV} <-> ( ( F ` ( A NCPair {NV} ) ) = "
              f"0 /\\ A. m e. ( 0 ..^ {NV} ) {PSI} ) ) )")
    mb = pf.s("mpbid", [ab, pf.s("syl3anc", [e3.get(PMF), e3.nn0("A"), nv0, mb])])
    fzN = pf.s("simpld", mb)
    alN = pf.s("simprd", mb)
    e3.add(f"( F ` ( A NCPair {NV} ) ) = 0", fzN)
    e3.add(f"A. m e. ( 0 ..^ {NV} ) {PSI}", alN)
    PHI = lambda d: (f"A. i e. NN0 ( ( i + {d} ) = {NV} -> {XN('i')} {LG} "
                     f"{YF} )")
    # base
    B1 = f"( ( {CE} /\\ n e. NN0 ) /\\ ( n + 0 ) = {NV} )"
    eb = Env(pf, B1, None)
    eb.conj(A(A(CE, nn("n")), f"( n + 0 ) = {NV}"))
    for w_ in ("G e. V", PMF, nn("A"), nn("R"), f"( F ` ( A NCPair {NV} ) ) = 0",
               f"{PMN} e. ( NN0 ^pm NN0 )", f"A e. dom {PMN}"):
        eb.add(w_, pf.s("adantr", pf.s("adantr", e3.get(w_), f"( ( {CE} /\\ "
                        f"n e. NN0 ) -> {w_} )"), f"( {B1} -> {w_} )"))
    nn0n = pf.s("addridd", pf.s("nn0cnd", eb.nn0("n")))
    nN = pf.s("eqtr3d", [nn0n, eb.get(f"( n + 0 ) = {NV}")])
    b1, gb = rwe(pf, B1, nN, "n", NV, XN("n"))
    b2, gb2 = rwe(pf, B1, eb.get(f"( F ` ( A NCPair {NV} ) ) = 0"),
                  f"( F ` ( A NCPair {NV} ) )", "0", gb)
    assert norm(gb2) == norm(YF)
    b3 = pf.s("eqtrd", [b1, b2])
    b4 = pf.s("breq1d", b3, f"( {B1} -> ( {XN('n')} {LG} {YF} <-> {YF} {LG} "
              f"{YF} ) )")
    zz = pf.s("stkwhilez", "", f"( ( G e. V /\\ ( ( A NCPair {NV} ) NCPair R ) "
              f"e. NN0 ) -> ( {YF} {LG} {YF} <-> {YF} = {YF} ) )")
    zz = pf.s("syl2anc", [eb.get("G e. V"), eb.nn0(f"( ( A NCPair {NV} ) NCPair R )"),
                          zz])
    zz2 = pf.s("mpbird", [pf.s("eqidd", "", f"( {B1} -> {YF} = {YF} )"), zz])
    b5 = pf.s("mpbird", [zz2, b4])
    b6 = pf.s("ex", b5)
    b7 = pf.s("ralrimiva", b6, f"( {CE} -> A. n e. NN0 ( ( n + 0 ) = {NV} -> "
              f"{XN('n')} {LG} {YF} ) )")
    hb, _ = subw(pf, "n", "i", f"( ( n + 0 ) = {NV} -> {XN('n')} {LG} {YF} )")
    b8 = pf.s("cbvralvw", hb, f"( A. n e. NN0 ( ( n + 0 ) = {NV} -> {XN('n')} {LG} "
              f"{YF} ) <-> {PHI('0')} )")
    bse = pf.s("sylib", [b7, b8])
    # step
    S1 = f"( ( {CE} /\\ k e. NN0 ) /\\ {PHI('k')} )"
    S2 = f"( ( {S1} /\\ n e. NN0 ) /\\ ( n + ( k + 1 ) ) = {NV} )"
    es = Env(pf, S2, None)
    es.conj(A(A(A(A(CE, nn("k")), PHI("k")), nn("n")),
              f"( n + ( k + 1 ) ) = {NV}"))
    for w_ in ("ph", "G e. V", PMF, nn("A"), nn("R"), f"( F ` ( A NCPair {NV} ) ) = 0",
               f"A. m e. ( 0 ..^ {NV} ) {PSI}", f"{PMN} e. ( NN0 ^pm NN0 )",
               f"A e. dom {PMN}"):
        src = e3.get(w_)
        a1_ = pf.s("adantr", src, f"( ( {CE} /\\ k e. NN0 ) -> {w_} )")
        a2_ = pf.s("adantr", a1_, f"( {S1} -> {w_} )")
        a3_ = pf.s("adantr", a2_, f"( ( {S1} /\\ n e. NN0 ) -> {w_} )")
        es.add(w_, pf.s("adantr", a3_, f"( {S2} -> {w_} )"))
    cn, ck = pf.s("nn0cnd", es.nn0("n")), pf.s("nn0cnd", es.nn0("k"))
    c1_ = pf.s("1cnd", "", f"( {S2} -> 1 e. CC )")
    a1 = pf.s("addcomd", [ck, c1_])
    a2 = pf.s("oveq2d", a1, f"( {S2} -> ( n + ( k + 1 ) ) = ( n + ( 1 + k ) ) )")
    a3 = pf.s("addassd", [cn, c1_, ck])
    a4 = pf.s("eqtr4d", [a2, a3])
    a5 = pf.s("eqtr3d", [a4, es.get(f"( n + ( k + 1 ) ) = {NV}")])
    hi, goti = subw(pf, "i", "( n + 1 )", f"( ( i + k ) = {NV} -> {XN('i')} {LG} {YF} )")
    ih = pf.s("rspcv", hi, f"( ( n + 1 ) e. NN0 -> ( {PHI('k')} -> {goti} ) )")
    ih = pf.s("sylc", [es.nn0("( n + 1 )"), es.get(PHI("k")), ih])
    ih2 = pf.s("mpd", [a5, ih])
    # n < NV and ( n + 1 ) <_ NV
    rn = pf.s("nn0red", es.nn0("n"))
    r1n = pf.s("nn0red", es.nn0("( n + 1 )"))
    rN = pf.s("nn0red", es.nn0(NV))
    l1 = pf.s("ltp1d", rn)
    l2 = pf.s("nn0addge1", "", f"( ( ( n + 1 ) e. RR /\\ k e. NN0 ) -> ( n + 1 ) "
              "<_ ( ( n + 1 ) + k ) )")
    l2 = pf.s("syl2anc", [r1n, es.nn0("k"), l2])
    l3 = pf.s("breqtrd", [l2, a5])
    l4 = pf.s("ltletrd", [rn, r1n, rN, l1, l3])
    el0 = pf.s("elfzo0z", "", f"( n e. ( 0 ..^ {NV} ) <-> ( n e. NN0 /\\ {NV} e. "
               f"ZZ /\\ n < {NV} ) )")
    el1 = pf.s("syl3anbrc", [es.nn0("n"), pf.s("nn0zd", es.nn0(NV)), l4, el0])
    hm, _ = subw(pf, "m", "n", PSI)
    fnn = pf.s("rspcv", hm, f"( n e. ( 0 ..^ {NV} ) -> ( A. m e. ( 0 ..^ {NV} ) "
               f"{PSI} -> ( F ` ( A NCPair n ) ) e. NN ) )")
    fnn = pf.s("sylc", [el1, es.get(f"A. m e. ( 0 ..^ {NV} ) {PSI}"), fnn])
    fn0n = pf.s("nnnn0d", fnn)
    dmi = pf.s("prlempmeldm", "", f"( {PMF} -> ( ( A NCPair n ) e. dom F <-> "
               f"( F ` ( A NCPair n ) ) e. NN0 ) )")
    dn = pf.s("mpbird", [fn0n, pf.s("syl", [es.get(PMF), dmi])])
    es.add(DN("n"), dn)
    # D ( n + 1 )
    lo = pf.s("leloe", "", f"( ( ( n + 1 ) e. RR /\\ {NV} e. RR ) -> ( ( n + 1 ) "
              f"<_ {NV} <-> ( ( n + 1 ) < {NV} \\/ ( n + 1 ) = {NV} ) ) )")
    lo = pf.s("mpbid", [l3, pf.s("syl2anc", [r1n, rN, lo])])
    o1 = pf.s("elfzo0z", "", f"( ( n + 1 ) e. ( 0 ..^ {NV} ) <-> ( ( n + 1 ) e. "
              f"NN0 /\\ {NV} e. ZZ /\\ ( n + 1 ) < {NV} ) )")
    S3 = f"( {S2} /\\ ( n + 1 ) < {NV} )"
    o2 = pf.s("syl3anbrc", [pf.s("adantr", es.nn0("( n + 1 )"), f"( {S3} -> "
                                 f"( n + 1 ) e. NN0 )"),
                            pf.s("adantr", pf.s("nn0zd", es.nn0(NV)),
                                 f"( {S3} -> {NV} e. ZZ )"),
                            pf.s("simpr", "", f"( {S3} -> ( n + 1 ) < {NV} )"), o1])
    hm1, _ = subw(pf, "m", "( n + 1 )", PSI)
    o3 = pf.s("rspcv", hm1, f"( ( n + 1 ) e. ( 0 ..^ {NV} ) -> ( A. m e. ( 0 ..^ "
              f"{NV} ) {PSI} -> ( F ` ( A NCPair ( n + 1 ) ) ) e. NN ) )")
    o4 = pf.s("sylc", [o2, pf.s("adantr", es.get(f"A. m e. ( 0 ..^ {NV} ) {PSI}"),
                                f"( {S3} -> A. m e. ( 0 ..^ {NV} ) {PSI} )"), o3])
    o5 = pf.s("ex", pf.s("nnnn0d", o4))
    S4 = f"( {S2} /\\ ( n + 1 ) = {NV} )"
    p1_ = pf.s("simpr", "", f"( {S4} -> ( n + 1 ) = {NV} )")
    p2_, gp = rwe(pf, S4, p1_, "( n + 1 )", NV, "( F ` ( A NCPair ( n + 1 ) ) )")
    p3_ = pf.s("eqtrd", [p2_, pf.s("adantr", es.get(f"( F ` ( A NCPair {NV} ) ) = 0"),
                                   f"( {S4} -> ( F ` ( A NCPair {NV} ) ) = 0 )")])
    p4_ = pf.s("eqeltrd", [p3_, pf.s("a1i", pf.s("0nn0", ""), f"( {S4} -> 0 e. NN0 )")])
    p5_ = pf.s("ex", p4_)
    o6 = pf.s("mpd", [lo, pf.s("jaod", [o5, p5_])])
    dmi1 = pf.s("prlempmeldm", "", f"( {PMF} -> ( ( A NCPair ( n + 1 ) ) e. dom F "
                f"<-> ( F ` ( A NCPair ( n + 1 ) ) ) e. NN0 ) )")
    dn1 = pf.s("mpbird", [o6, pf.s("syl", [es.get(PMF), dmi1])])
    # The loop makes one step.
    tX = pf.s("nc1stpair", "", f"( ( ( F ` ( A NCPair n ) ) e. NN0 /\\ "
              f"( ( A NCPair n ) NCPair R ) e. NN0 ) -> ( NC1st ` {XN('n')} ) = "
              "( F ` ( A NCPair n ) ) )")
    tX = pf.s("syl2anc", [fn0n, es.nn0("( ( A NCPair n ) NCPair R )"), tX])
    tX2 = pf.s("eqnetrd", [tX, pf.s("nnne0d", fnn)])
    st = pf.s("stkwhilestep", "", f"( ( G e. V /\\ {XN('n')} e. NN0 /\\ "
              f"( NC1st ` {XN('n')} ) =/= 0 ) -> ( {XN('n')} {LG} {YF} <-> "
              f"E. y ( {XN('n')} G y /\\ y {LG} {YF} ) ) )")
    st = pf.s("syl3anc", [es.get("G e. V"), es.nn0(XN("n")), tX2, st])
    mc = pf.s("jca", [es.get("ph"), pf.s("jca", [es.nn0("n"), dn])])
    m5i = pf.s("syl", [mc, "m5"])
    V1 = XN("( n + 1 )")
    D1 = DN("( n + 1 )")
    q1 = pf.s("anbi1d", m5i, f"( {S2} -> ( ( {XN('n')} G y /\\ y {LG} {YF} ) <-> "
              f"( ( {D1} /\\ y = {V1} ) /\\ y {LG} {YF} ) ) )")
    q2 = pf.s("exbidv", q1, f"( {S2} -> ( E. y ( {XN('n')} G y /\\ y {LG} {YF} ) "
              f"<-> E. y ( ( {D1} /\\ y = {V1} ) /\\ y {LG} {YF} ) ) )")
    q3 = pf.s("anass", "", f"( ( ( {D1} /\\ y = {V1} ) /\\ y {LG} {YF} ) <-> "
              f"( {D1} /\\ ( y = {V1} /\\ y {LG} {YF} ) ) )")
    q4 = pf.s("exbii", q3, f"( E. y ( ( {D1} /\\ y = {V1} ) /\\ y {LG} {YF} ) <-> "
              f"E. y ( {D1} /\\ ( y = {V1} /\\ y {LG} {YF} ) ) )")
    q5 = pf.s("19.42v", "", f"( E. y ( {D1} /\\ ( y = {V1} /\\ y {LG} {YF} ) ) "
              f"<-> ( {D1} /\\ E. y ( y = {V1} /\\ y {LG} {YF} ) ) )")
    q6 = pf.s("breq1", "", f"( y = {V1} -> ( y {LG} {YF} <-> {V1} {LG} {YF} ) )")
    q7 = pf.s("ceqsexv", [pf.s("ovex", "", f"{V1} e. _V"), q6])
    q8 = pf.s("anbi2i", q7, f"( ( {D1} /\\ E. y ( y = {V1} /\\ y {LG} {YF} ) ) "
              f"<-> ( {D1} /\\ {V1} {LG} {YF} ) )")
    q9 = pf.s("bitrdi", [pf.s("bitrdi", [pf.s("bitrdi", [pf.s("bitrd", [st, q2]),
                                                         q4]), q5]), q8])
    q10 = pf.s("mpbird", [pf.s("jca", [dn1, ih2]), q9])
    q11 = pf.s("ex", q10)
    q12 = pf.s("ralrimiva", q11, f"( {S1} -> A. n e. NN0 ( ( n + ( k + 1 ) ) = {NV} "
               f"-> {XN('n')} {LG} {YF} ) )")
    hq, _ = subw(pf, "n", "i", f"( ( n + ( k + 1 ) ) = {NV} -> {XN('n')} {LG} {YF} )")
    q13 = pf.s("cbvralvw", hq, f"( A. n e. NN0 ( ( n + ( k + 1 ) ) = {NV} -> "
               f"{XN('n')} {LG} {YF} ) <-> {PHI('( k + 1 )')} )")
    stp = pf.s("sylib", [q12, q13])
    ind = induct(pf, CE, "d", "k", PHI, NV, bse, stp)
    i0 = pf.s("syl2anc", [pf.s("id", "", f"( {CE} -> {CE} )"), nv0, ind])
    h0, got0 = subw(pf, "i", "0", f"( ( i + {NV} ) = {NV} -> {XN('i')} {LG} {YF} )")
    i1 = pf.s("rspcv", h0, f"( 0 e. NN0 -> ( {PHI(NV)} -> {got0} ) )")
    i2 = pf.s("sylc", [pf.s("a1i", pf.s("0nn0", ""), f"( {CE} -> 0 e. NN0 )"), i0, i1])
    i3 = pf.s("addlid", "", f"( {NV} e. CC -> ( 0 + {NV} ) = {NV} )")
    i3 = pf.s("syl", [pf.s("nn0cnd", nv0), i3])
    i4 = pf.s("mpd", [i3, i2])
    # Combine.
    CB = f"( {C0} /\\ ( A e. dom {PMN} /\\ Y = {YF} ) )"
    k1 = pf.s("simpll", "", f"( {CB} -> ph )")
    k2 = pf.s("simprl", "", f"( {CB} -> A e. dom {PMN} )")
    k3 = pf.s("sylc", [k1, k2, pf.s("ex", i4)]) if False else \
        pf.s("syl2anc", [k1, k2, i4])
    k4 = pf.s("simprr", "", f"( {CB} -> Y = {YF} )")
    k5 = pf.s("breq2d", k4, f"( {CB} -> ( {XN('0')} {LG} Y <-> {XN('0')} {LG} "
              f"{YF} ) )")
    bw = pf.s("ex", pf.s("mpbird", [k3, k5]))
    pf.s("impbid", [fw, bw], name="qed")
    return T(
        "stkminloop",
        "Lemma for ~ stktopmin :  the search loop of minimization.  If one "
        "step of ` G ` moves from the stack with entries ` ( F `` ( A NCPair "
        "n ) ) ` and ` ( A NCPair n ) ` to the next ` n ` , then the loop "
        "~ df-stkwhile stops exactly at the least ` n ` where ` F ` is zero, "
        "as in ~ df-prmin .",
        f"( {C0} -> ( {XN('0')} {LG} Y <-> ( A e. dom {PMN} /\\ Y = {YF} ) ) )",
        pf.steps,
        hyps=[("m1", "( ph -> G e. V )"), ("m2", f"( ph -> {PMF} )"),
              ("m3", "( ph -> A e. NN0 )"), ("m4", "( ph -> R e. NN0 )"),
              ("step", m5)],
        free=("n", "y"))


stkminloop = add(_stkminloop())


def _stkmindm0():
    pf = Pf()
    C = f"( {PMF} /\\ A e. dom {PMN} )"
    e = Env(pf, C)
    e.conj(A(PMF, f"A e. dom {PMN}"))
    e.add(f"{PMN} e. ( NN0 ^pm NN0 )", pf.s("a1i", pf.s("prminpm", "",
          f"{PMN} e. ( NN0 ^pm NN0 )"), f"( {C} -> {PMN} e. ( NN0 ^pm NN0 ) )"))
    pfun = pf.s("prminfun", "", f"Fun {PMN}")
    ab = pf.s("funfvbrb", "", f"( Fun {PMN} -> ( A e. dom {PMN} <-> A {PMN} {NV} ) )")
    ab = pf.s("mpbid", [e.get(f"A e. dom {PMN}"), pf.s("a1i", pf.s("ax-mp",
                        [pfun, ab]), f"( {C} -> ( A e. dom {PMN} <-> "
                        f"A {PMN} {NV} ) )")])
    d = pf.s("elpmi", "", f"( {PMN} e. ( NN0 ^pm NN0 ) -> ( {PMN} : dom {PMN} "
             f"--> NN0 /\\ dom {PMN} C_ NN0 ) )")
    PSI = "( F ` ( A NCPair m ) ) e. NN"
    an = e.nn0("A")
    nv = e.nn0(NV)
    mb = pf.s("stkminbr", "", f"( ( F e. ( NN0 ^pm NN0 ) /\\ A e. NN0 /\\ "
              f"{NV} e. NN0 ) -> ( A {PMN} {NV} <-> ( ( F ` ( A NCPair {NV} ) ) = "
              f"0 /\\ A. m e. ( 0 ..^ {NV} ) {PSI} ) ) )")
    mb = pf.s("mpbid", [ab, pf.s("syl3anc", [e.get(PMF), an, nv, mb])])
    res = []
    for case in (f"{NV} = 0", f"-. {NV} = 0"):
        e2 = e.ext(case)
        c2 = e2.ctx
        if not case.startswith("-."):
            z1, _ = rwe(pf, c2, e2.get(case), NV, "0",
                        f"( F ` ( A NCPair {NV} ) )")
            z2 = pf.s("eqtr3d", [z1, pf.s("simpld", pf.s("adantr", mb, f"( {c2} -> "
                      f"( ( F ` ( A NCPair {NV} ) ) = 0 /\\ A. m e. ( 0 ..^ {NV} ) "
                      f"{PSI} ) )"))])
            v = pf.s("eqeltrd", [z2, pf.s("a1i", pf.s("0nn0", ""),
                                          f"( {c2} -> 0 e. NN0 )")])
        else:
            nn_ = e2.get(f"{NV} e. NN")
            l0 = pf.s("lbfzo0", "", f"( 0 e. ( 0 ..^ {NV} ) <-> {NV} e. NN )")
            l1 = pf.s("sylibr", [nn_, l0])
            hm, _ = subw(pf, "m", "0", PSI)
            r0 = pf.s("rspcv", hm, f"( 0 e. ( 0 ..^ {NV} ) -> ( A. m e. ( 0 ..^ {NV} ) "
                      f"{PSI} -> ( F ` ( A NCPair 0 ) ) e. NN ) )")
            r1 = pf.s("sylc", [l1, pf.s("simprd", pf.s("adantr", mb, f"( {c2} -> "
                      f"( ( F ` ( A NCPair {NV} ) ) = 0 /\\ A. m e. ( 0 ..^ {NV} ) "
                      f"{PSI} ) )")), r0])
            v = pf.s("nnnn0d", r1)
        i = pf.s("prlempmeldm", "", f"( {PMF} -> ( ( A NCPair 0 ) e. dom F <-> "
                 "( F ` ( A NCPair 0 ) ) e. NN0 ) )")
        res.append(pf.s("mpbird", [v, pf.s("syl", [e2.get(PMF), i])]))
    pf.s("pm2.61dan", res, name="qed")
    return T("stkmindm0", "Lemma for ~ stktopmin :  where a minimization "
             "~ df-prmin is defined, the function is defined at the first "
             "candidate.", f"( {C} -> ( A NCPair 0 ) e. dom F )", pf.steps,
             dv=["$d m A $.", "$d m F $."])


stkmindm0 = add(_stkmindm0())

MBODY = [OPOP, OUNP, OSWP, OINC, OSWP, OPAIR, ODUP, topop("F")]


def minloop():
    B = comp(MBODY)
    cls = WH(B)

    def custom(env, stk, y):
        pf = env.pf
        ctx = env.ctx
        top, w0 = stk.e[0], stk.e[1]
        r = str(stk.drop(2))
        a = rend(parse(w0)[0])
        sub = lambda t: norm(t).replace("( A NCPair", f"( {a} NCPair").replace(
            " R )", f" {r} )")
        assert norm(str(stk)) == sub(XN("0")), (str(stk), sub(XN("0")))
        m1 = pf.s("elexd", memd(env, B))
        m2 = env.get(PMF)
        m3 = env.nn0(a)
        m4 = env.nn0(r)
        C5 = f"( {ctx} /\\ ( n e. NN0 /\\ ( {a} NCPair n ) e. dom F ) )"
        e5 = Env(pf, C5, env)
        e5.add(nn("n"), pf.s("simprl", "", f"( {C5} -> n e. NN0 )"))
        e5.add(f"( {a} NCPair n ) e. dom F", pf.s("simprr", "", f"( {C5} -> "
               f"( {a} NCPair n ) e. dom F )"))
        Xn = sub(XN("n"))
        ch, phi, out = chain(e5, MBODY, Stk([f"( F ` ( {a} NCPair n ) )",
                                             f"( {a} NCPair n )"], r), "t")
        wp = f"( ( NC1st ` ( {a} NCPair n ) ) NCPair ( ( NC2nd ` ( {a} NCPair n ) ) + 1 ) )"
        sw, got = e5.simp(wp)
        assert norm(got) == norm(f"( {a} NCPair ( n + 1 ) )"), got
        r1, phi2 = rw(pf, C5, sw, wp, f"( {a} NCPair ( n + 1 ) )", phi)
        want = (f"( {sub(DN('( n + 1 )'))} /\\ t = {sub(XN('( n + 1 )'))} )")
        assert norm(phi2) == norm(want), (phi2, want)
        m5a = pf.s("bitrd", [ch, r1])
        X1s, D1s = sub(XN('( n + 1 )')), sub(DN('( n + 1 )'))
        k2 = pf.s("ancom", "", f"( ( {X1s} = t /\\ {D1s} ) <-> ( {D1s} /\\ "
                  f"{X1s} = t ) )")
        k3 = pf.s("eqcom", "", f"( {X1s} = t <-> t = {X1s} )")
        k4 = pf.s("anbi2i", k3, f"( ( {D1s} /\\ {X1s} = t ) <-> ( {D1s} /\\ "
                  f"t = {X1s} ) )")
        m5 = pf.s("bitr4di", [m5a, pf.s("bitri", [k2, k4])])
        m5 = pf.s("bicomd", m5)
        C0 = f"( {ctx} /\\ ( {a} NCPair 0 ) e. dom F )"
        YFa = sub(YF).replace("( ( prMin ` F ) ` A )", f"( ( prMin ` F ) ` {a} )")
        lp = pf.s("stkminloop", [m1, m2, m3, m4, m5],
                  f"( {C0} -> ( {stk} {cls} {y} <-> ( {a} e. dom {PMN} /\\ "
                  f"{y} = {YFa} ) ) )")
        lp2 = pf.s("syl2anc", [pf.s("id", "", f"( {ctx} -> {ctx} )"),
                               env.get(f"( {a} NCPair 0 ) e. dom F"), lp])
        return lp2, f"{a} e. dom {PMN}", Stk(["0", f"( {a} NCPair ( {PMN} ` {a} ) )"], r)

    return Op(cls, custom=custom)


def fin_min(env, phi, out, a, r):
    pf = env.pf
    ctx = env.ctx
    N = f"( {PMN} ` {a} )"
    cond = f"{a} e. dom {PMN}"
    TR = f"( {cond} /\\ o = ( {N} NCPair {r} ) )"
    p = parse(phi)
    inner = p[-1]
    Vt = rend(inner[-1][0])
    e3 = env.ext(cond)
    e3.add(f"{PMN} e. ( NN0 ^pm NN0 )", pf.s("a1i", pf.s("prminpm", "",
           f"{PMN} e. ( NN0 ^pm NN0 )"), f"( {e3.ctx} -> {PMN} e. ( NN0 ^pm NN0 ) )"))
    sv, got = e3.simp(Vt)
    assert norm(got) == norm(N), got
    s2 = pf.s("oveq1d", sv, f"( {e3.ctx} -> ( {Vt} NCPair {r} ) = ( {N} NCPair {r} ) )")
    s3 = pf.s("eqeq2d", s2, f"( {e3.ctx} -> ( o = ( {Vt} NCPair {r} ) <-> o = "
              f"( {N} NCPair {r} ) ) )")
    s4 = pf.s("pm5.32da", s3)
    D0 = f"( {a} NCPair 0 ) e. dom F"
    s5 = pf.s("anbi2d", s4, f"( {ctx} -> ( ( {D0} /\\ {rend(inner)} ) <-> "
              f"( {D0} /\\ {TR} ) ) )")
    dm = pf.s("stkmindm0", "", f"( ( {PMF} /\\ {cond} ) -> {D0} )")
    dm = pf.s("ex", pf.s("sylan", [env.get(PMF), dm]) if False else
              pf.s("syl2an", [env.get(PMF), pf.s("id", "", f"( {cond} -> {cond} )"),
                              dm]))
    dm2 = pf.s("adantrd", dm, f"( {ctx} -> ( {TR} -> {D0} ) )")
    s6 = pf.s("pm4.71rd", dm2)
    return pf.s("bitr4d", [s5, s6])


MINOPS = [OPSH, OSWP, OPAIR, ODUP, topop("F"), minloop(), OPOP, OUNP, OPOP]
stktopmin = add(topeq(
    "stktopmin", "The minimization ~ df-prmin of a partial function on the "
    "top of the stack is a stack program:  search with a loop for the least "
    "` n ` where the function is zero at ` ( a NCPair n ) ` , see "
    "~ stkminloop .", PMN, MINOPS, A(PMF, f"{TOP('F')} e. StkRec"), fin_min,
    pre=lambda env0: env0.add(f"{PMN} e. ( NN0 ^pm NN0 )", env0.pf.s(
        "a1i", env0.pf.s("prminpm", "", f"{PMN} e. ( NN0 ^pm NN0 )"),
        f"( {env0.ctx} -> {PMN} e. ( NN0 ^pm NN0 ) )"))))


def _partrecstk():
    pf = Pf()
    ph = f"{TOP('h')} e. StkRec"
    hs = []
    for val in (ZF, SUC, "NC1st", "NC2nd", "p", "q", "( p o. q )",
                "( p prPair q )", "( p prRec q )", "( prMin ` p )", "F"):
        h, _ = subw(pf, "h", val, ph)
        hs.append(h)
    bases = [pf.s("stktop0", "", f"{TOP(ZF)} e. StkRec"),
             pf.s("stktopsuc", "", f"{TOP(SUC)} e. StkRec"),
             pf.s("stktop1st", "", f"{TOP('NC1st')} e. StkRec"),
             pf.s("stktop2nd", "", f"{TOP('NC2nd')} e. StkRec")]
    pm = "( NN0 ^pm NN0 )"
    sp = pf.s("partrecpm", "", f"PartRec C_ {pm}")
    p1 = pf.s("sseli", sp, f"( p e. PartRec -> p e. {pm} )")
    q1 = pf.s("sseli", sp, f"( q e. PartRec -> q e. {pm} )")
    pq = pf.s("anim12i", [p1, q1], f"( ( p e. PartRec /\\ q e. PartRec ) -> "
              f"( p e. {pm} /\\ q e. {pm} ) )")
    TT = f"( {TOP('p')} e. StkRec /\\ {TOP('q')} e. StkRec )"
    ops = []
    for lab, op in (("stktopco", "( p o. q )"), ("stktoppair", "( p prPair q )"),
                    ("stktoprec", "( p prRec q )")):
        i = pf.s(lab, "", f"( ( ( p e. {pm} /\\ q e. {pm} ) /\\ {TT} ) -> "
                 f"{TOP(op)} e. StkRec )")
        ops.append(pf.s("sylan", [pq, i]))
    i = pf.s("stktopmin", "", f"( ( p e. {pm} /\\ {TOP('p')} e. StkRec ) -> "
             f"{TOP('( prMin ` p )')} e. StkRec )")
    mn = pf.s("sylan", [p1, i])
    pf.s("partrecind", hs + bases + ops + [mn], name="qed")
    return T(
        "partrecstk",
        "Every partial recursive function can be computed on the top of the "
        "stack by a stack program:  the partial function that replaces the "
        "top entry ` a ` of a stack by ` ( F `` a ) ` , defined exactly when "
        "` F ` is defined at ` a ` , belongs to ` StkRec ` .  The stack "
        "programs are built in ~ stktop0 , ~ stktopsuc , ~ stktop1st , "
        "~ stktop2nd , ~ stktopco , ~ stktoppair , ~ stktoprec and "
        "~ stktopmin .",
        f"( F e. PartRec -> {TOP('F')} e. StkRec )", pf.steps)


partrecstk = add(_partrecstk())

# ---------------------------------------------------------------------------
# Stack programs are partial functions.

def _stkwhilefun():
    pf = Pf()
    H = "( G e. V /\\ Fun G )"
    C = f"( {H} /\\ ( a {LG} b /\\ a {LG} d ) )"
    e = Env(pf, C)
    e.conj(A(A("G e. V", "Fun G"), A(f"a {LG} b", f"a {LG} d")))
    g = e.get("G e. V")
    ab = nn0of(pf, C, g, e.get(f"a {LG} b"), "a", "b")
    ad = nn0of(pf, C, g, e.get(f"a {LG} d"), "a", "d")
    e.add(nn("a"), pf.s("simpld", ab))
    e.add(nn("b"), pf.s("simprd", ab))
    e.add(nn("d"), pf.s("simprd", ad))
    res = []
    out = {}
    for v in ("b", "d"):
        br = brfacts(pf, C, g, e.nn0("a"), e.nn0(v), "a", v)
        b1 = pf.s("mpbid", [e.get(f"a {LG} {v}"), br])
        out[v] = (pf.s("simpld", b1), pf.s("simprd", b1))
    # Case: top of a is zero.
    c1 = e.ext("( NC1st ` a ) = 0")
    eqs = []
    for v in ("b", "d"):
        w0 = pf.s("stkwhile0", "", f"( ( G e. V /\\ a e. NN0 /\\ ( NC1st ` a ) = 0 ) "
                  f"-> ( a {LG} {v} <-> {v} = a ) )")
        w0 = pf.s("syl3anc", [c1.get("G e. V"), c1.nn0("a"),
                              c1.get("( NC1st ` a ) = 0"), w0])
        eqs.append(pf.s("mpbid", [c1.get(f"a {LG} {v}"), w0]))
    res.append(pf.s("eqtr4d", eqs))
    # Case: top of a is not zero.
    c2 = e.ext("-. ( NC1st ` a ) = 0")
    rv = relfacts(pf, c2.ctx, c2.get("G e. V"))
    fr = pf.s("funres", "", f"( Fun G -> Fun {RG} )")
    fr = pf.s("syl", [c2.get("Fun G"), fr])
    rf = pf.s("jca", [pf.s("simpld", rv), fr])
    parts = []
    for v in ("b", "d"):
        orr = pf.s("adantr", out[v][0], f"( {c2.ctx} -> ( a = {v} \\/ a {TG} {v} ) )")
        tv = pf.s("adantr", out[v][1], f"( {c2.ctx} -> ( NC1st ` {v} ) = 0 )")
        n1 = pf.s("fveq2", "", f"( a = {v} -> ( NC1st ` a ) = ( NC1st ` {v} ) )")
        n2 = pf.s("eqeq1d", n1, f"( a = {v} -> ( ( NC1st ` a ) = 0 <-> "
                  f"( NC1st ` {v} ) = 0 ) )")
        n3 = pf.s("syl5ibrcom", [tv, n2], f"( {c2.ctx} -> ( a = {v} -> "
                  "( NC1st ` a ) = 0 ) )")
        n5 = pf.s("mtod", [c2.get("-. ( NC1st ` a ) = 0"), n3])
        at = pf.s("mpd", [n5, pf.s("ord", orr)])
        nd0 = pf.s("stkwhiledm", "", f"( {v} e. dom {RG} -> ( {v} e. NN0 /\\ "
                   f"( NC1st ` {v} ) =/= 0 ) )")
        nd1 = pf.s("simprd", nd0)
        nd2 = pf.s("necon2bi", nd1, f"( ( NC1st ` {v} ) = 0 -> -. {v} e. dom {RG} )")
        nd3 = pf.s("syl", [tv, nd2])
        parts.append(pf.s("jca", [at, nd3]))
    i = pf.s("rtrclfunhalt", "", f"( ( ( {RG} e. _V /\\ Fun {RG} ) /\\ ( a {TG} b "
             f"/\\ -. b e. dom {RG} ) /\\ ( a {TG} d /\\ -. d e. dom {RG} ) ) -> "
             "b = d )")
    res.append(pf.s("syl3anc", [rf] + parts + [i]))
    q = pf.s("pm2.61dan", res)
    q = pf.s("ex", q)
    Q = f"( ( a {LG} b /\\ a {LG} d ) -> b = d )"
    q1 = pf.s("alrimiv", q, f"( {H} -> A. d {Q} )")
    q2 = pf.s("alrimiv", q1, f"( {H} -> A. b A. d {Q} )")
    q3 = pf.s("alrimiv", q2, f"( {H} -> A. a A. b A. d {Q} )")
    rl = pf.s("a1i", pf.s("stkwhilerel", "", f"Rel {LG}"), f"( {H} -> Rel {LG} )")
    q4 = pf.s("jca", [rl, q3])
    df = pf.s("dffun2", "", f"( Fun {LG} <-> ( Rel {LG} /\\ A. a A. b A. d {Q} ) )")
    pf.s("sylibr", [q4, df], name="qed")
    return T("stkwhilefun", "The loop ~ df-stkwhile of a function is a "
             "function:  the loop stops at the first stack with top zero.",
             f"( {H} -> Fun {LG} )", pf.steps)


stkwhilefun = add(_stkwhilefun())


def _stkwhilepm():
    pf = Pf()
    H = f"G e. ( NN0 ^pm NN0 )"
    g = pf.s("elexi", "", "") if False else None
    gv = pf.s("elex", "", f"( {H} -> G e. _V )")
    fg = pf.s("pmfun", "", f"( {H} -> Fun G )")
    fn = pf.s("stkwhilefun", "", f"( ( G e. _V /\\ Fun G ) -> Fun {LG} )")
    fn = pf.s("syl2anc", [gv, fg, fn])
    dm = pf.s("a1i", pf.s("stkwhiledmss", "", f"dom {LG} C_ NN0"),
              f"( {H} -> dom {LG} C_ NN0 )")
    ss = pf.s("stkwhiless", "", f"( G e. _V -> {LG} C_ ( NN0 X. NN0 ) )")
    ss = pf.s("syl", [gv, ss])
    rn = pf.s("rnss", "", f"( {LG} C_ ( NN0 X. NN0 ) -> ran {LG} C_ ran ( NN0 X. "
              "NN0 ) )")
    rn = pf.s("syl", [ss, rn])
    rn = pf.s("sstrdi", [rn, pf.s("rnxpss", "", "ran ( NN0 X. NN0 ) C_ NN0")])
    i = pf.s("prlempm", "", f"( ( Fun {LG} /\\ dom {LG} C_ NN0 /\\ ran {LG} C_ "
             f"NN0 ) -> {LG} e. ( NN0 ^pm NN0 ) )")
    pf.s("syl3anc", [fn, dm, rn, i], name="qed")
    return T("stkwhilepm", "The loop ~ df-stkwhile maps partial functions on "
             "` NN0 ` to partial functions on ` NN0 ` .",
             f"( {H} -> {LG} e. ( NN0 ^pm NN0 ) )", pf.steps)


stkwhilepm = add(_stkwhilepm())

stkdecf = add(mptf("stkdecf", "Subtracting one from the top entry maps "
                   "stacks to stacks.", DEC))
stkpushf = add(mptf("stkpushf", "Pushing a zero maps stacks to stacks.", PSH))
stkdupf = add(mptf("stkdupf", "Duplicating the top entry maps stacks to "
                   "stacks.", DUP))
stkswapf = add(mptf("stkswapf", "Exchanging the two top entries maps stacks "
                    "to stacks.", SWP))
stkrotf = add(mptf("stkrotf", "Moving the third entry to the top maps "
                   "stacks to stacks.", ROT))


def _stkrecpm():
    pf = Pf()
    PM = "( NN0 ^pm NN0 )"
    fs = {}
    for lab, cls in (("stkincf", INC), ("stkdecf", DEC), ("stkpushf", PSH),
                     ("stkdupf", DUP), ("stkswapf", SWP), ("stkrotf", ROT),
                     ("nc2ndf", "NC2nd")):
        a = pf.s(lab, "", f"{cls} : NN0 --> NN0")
        fs[cls] = pf.s("ax-mp", [a, pf.s("prlemfpm", "", f"( {cls} : NN0 --> NN0 -> "
                                         f"{cls} e. {PM} )")])
    c1 = pf.s("3pm3.2i", [fs[INC], fs[DEC], fs[PSH]])
    c2 = pf.s("pm3.2i", [pf.s("pm3.2i", [fs["NC2nd"], fs[DUP]]),
                         pf.s("pm3.2i", [fs[SWP], fs[ROT]])])
    co = pf.s("copm", "", f"( ( f e. {PM} /\\ g e. {PM} ) -> ( f o. g ) e. {PM} )")
    wh = pf.s("stkwhilepm", "", f"( f e. {PM} -> ( stkWhile ` f ) e. {PM} )")
    wh = pf.s("adantr", wh, f"( ( f e. {PM} /\\ g e. {PM} ) -> ( stkWhile ` f ) "
              f"e. {PM} )")
    j = pf.s("jca", [co, wh])
    r = pf.s("rgen2", j, f"A. f e. {PM} A. g e. {PM} {stq(PM)}")
    c = pf.s("3pm3.2i", [c1, c2, r])
    i = pf.s("stkrecmin", "", f"( ( {PM} e. _V /\\ {stc(PM)} ) -> StkRec C_ {PM} )")
    pf.s("mp2an", [pf.s("ovex", "", f"{PM} e. _V"), c, i], name="qed")
    return T("stkrecpm", "Every stack program is a partial function on "
             "stacks, that is on ` NN0 ` .", f"StkRec C_ ( NN0 ^pm NN0 )",
             pf.steps)


stkrecpm = add(_stkrecpm())


def _stktopeq():
    pf = Pf()
    TP = TOP("F")
    D = "{ z e. NN0 | ( NC1st ` z ) e. dom F }"
    Bx = "( ( F ` ( NC1st ` x ) ) NCPair ( NC2nd ` x ) )"
    Bn = "( ( F ` ( NC1st ` n ) ) NCPair ( NC2nd ` n ) )"
    FC = "( F o. NC1st )"
    DOM = f"( dom {FC} i^i dom NC2nd )"
    Vn = f"( ( {FC} ` n ) NCPair ( NC2nd ` n ) )"
    # TOP as a mapping.
    hz, _ = subw(pf, "z", "x", "( NC1st ` z ) e. dom F")
    a1 = pf.s("elrab", hz, f"( x e. {D} <-> ( x e. NN0 /\\ ( NC1st ` x ) e. "
              "dom F ) )")
    a2 = pf.s("anbi1i", a1, f"( ( x e. {D} /\\ y = {Bx} ) <-> ( ( x e. NN0 /\\ "
              f"( NC1st ` x ) e. dom F ) /\\ y = {Bx} ) )")
    a3 = pf.s("df-3an", "", f"( {TOPB('F')} <-> ( ( x e. NN0 /\\ ( NC1st ` x ) e. "
              f"dom F ) /\\ y = {Bx} ) )")
    a4 = pf.s("bitr4i", [a2, a3])
    a5 = pf.s("opabbii", a4, f"{{ <. x , y >. | ( x e. {D} /\\ y = {Bx} ) }} = {TP}")
    a6 = pf.s("df-mpt", "", f"( x e. {D} |-> {Bx} ) = {{ <. x , y >. | ( x e. {D} "
              f"/\\ y = {Bx} ) }}")
    a7 = pf.s("eqtri", [a6, a5])
    hc, _ = sube(pf, "x", "n", Bx)
    a8 = pf.s("cbvmptv", hc, f"( x e. {D} |-> {Bx} ) = ( n e. {D} |-> {Bn} )")
    t1 = pf.s("eqtr3i", [a7, a8])
    t1 = pf.s("a1i", t1, f"( F e. V -> {TP} = ( n e. {D} |-> {Bn} ) )")
    # prPair as a mapping.
    fx = pf.s("coexg", "", f"( ( F e. V /\\ NC1st e. _V ) -> {FC} e. _V )")
    fx = pf.s("mpan2", [pf.s("prlemnc1ex", ""), fx])
    pv = pf.s("prpairval", "", f"( ( {FC} e. _V /\\ NC2nd e. _V ) -> ( {FC} "
              f"prPair NC2nd ) = ( n e. {DOM} |-> {Vn} ) )")
    pv = pf.s("sylancl", [fx, pf.s("prlemnc2ex", ""), pv])
    # Domains.
    d1 = pf.s("fdm", "", "( NC2nd : NN0 --> NN0 -> dom NC2nd = NN0 )")
    d1 = pf.s("ax-mp", [pf.s("nc2ndf", ""), d1])
    d2 = pf.s("eleq2i", d1, "( n e. dom NC2nd <-> n e. NN0 )")
    d3 = pf.s("elin", "", f"( n e. {DOM} <-> ( n e. dom {FC} /\\ n e. dom NC2nd ) )")
    d4 = pf.s("anbi2i", d2, f"( ( n e. dom {FC} /\\ n e. dom NC2nd ) <-> "
              f"( n e. dom {FC} /\\ n e. NN0 ) )")
    d5 = pf.s("ancom", "", f"( ( n e. dom {FC} /\\ n e. NN0 ) <-> ( n e. NN0 /\\ "
              f"n e. dom {FC} ) )")
    f1 = pf.s("nc1stf", "")
    fun1 = pf.s("ax-mp", [f1, pf.s("ffun", "", "( NC1st : NN0 --> NN0 -> Fun NC1st )")])
    dm1 = pf.s("ax-mp", [f1, pf.s("fdm", "", "( NC1st : NN0 --> NN0 -> dom NC1st = "
                                  "NN0 )")])
    dm2 = pf.s("eleq2i", dm1, "( n e. dom NC1st <-> n e. NN0 )")
    dfc = pf.s("dmfco", "", f"( ( Fun NC1st /\\ n e. dom NC1st ) -> ( n e. dom {FC} "
               "<-> ( NC1st ` n ) e. dom F ) )")
    dfc = pf.s("sylan", [fun1, pf.s("biimpri", dm2), dfc]) if False else \
        pf.s("sylancr", [fun1, pf.s("biimpri", dm2), dfc])
    d6 = pf.s("pm5.32i", dfc, f"( ( n e. NN0 /\\ n e. dom {FC} ) <-> ( n e. NN0 "
              "/\\ ( NC1st ` n ) e. dom F ) )")
    hn, _ = subw(pf, "z", "n", "( NC1st ` z ) e. dom F")
    d7 = pf.s("elrab", hn, f"( n e. {D} <-> ( n e. NN0 /\\ ( NC1st ` n ) e. "
              "dom F ) )")
    d8 = pf.s("bitr4i", [pf.s("bitri", [pf.s("bitri", [pf.s("bitri", [d3, d4]), d5]),
                                        d6]), d7])
    d9 = pf.s("eqriv", d8, f"{DOM} = {D}")
    # Values.
    v1 = pf.s("elinel2", "", f"( n e. {DOM} -> n e. dom NC2nd )")
    v2 = pf.s("sylib", [v1, d2])
    v3 = pf.s("fvco3", "", f"( ( NC1st : NN0 --> NN0 /\\ n e. NN0 ) -> ( {FC} ` n ) "
              "= ( F ` ( NC1st ` n ) ) )")
    v3 = pf.s("sylancr", [f1, v2, v3]) if False else pf.s("mpan", [f1, v3])
    v4 = pf.s("syl", [v2, v3])
    v5 = pf.s("oveq1d", v4, f"( n e. {DOM} -> {Vn} = {Bn} )")
    v6 = pf.s("rgen", v5, f"A. n e. {DOM} {Vn} = {Bn}")
    me = pf.s("mpteq12", "", f"( ( {DOM} = {D} /\\ A. n e. {DOM} {Vn} = {Bn} ) -> "
              f"( n e. {DOM} |-> {Vn} ) = ( n e. {D} |-> {Bn} ) )")
    me = pf.s("mp2an", [d9, v6, me])
    me = pf.s("a1i", me, f"( F e. V -> ( n e. {DOM} |-> {Vn} ) = ( n e. {D} |-> "
              f"{Bn} ) )")
    p2 = pf.s("eqtrd", [pv, me])
    pf.s("eqtr4d", [t1, p2], name="qed")
    return T(
        "stktopeq",
        "The partial function on the top entry, see ~ stktopbr , is the "
        "pairing ~ df-prpair of ` F ` after the first unpairing function "
        "with the second unpairing function.",
        f"( F e. V -> {TP} = ( {FC} prPair NC2nd ) )", pf.steps)


stktopeq = add(_stktopeq())


ALL = THMS
