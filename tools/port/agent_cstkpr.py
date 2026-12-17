"""Stack programs compute exactly the partial recursive functions:
the loop ~ df-stkwhile of a partial recursive function is partial
recursive, so ~ df-stkrec is contained in ~ df-partrec ."""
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


NOAUTO = ("t",)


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
    # Bound variables of the statement: distinct from everything.
    bnd = sorted(v for v in sv if v.islower() and len(v) == 1
                 and v not in dummies)
    if bnd:
        if len(bnd) > 1:
            dv.append("$d " + " ".join(bnd) + " $.")
        for o in sorted(v for v in sv if v not in bnd and v not in WFFV):
            bo = [b for b in bnd if b not in NOAUTO or o == "F"]
            if bo:
                dv.append("$d " + " ".join(bo) + f" {o} $.")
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



def induct(pf, ph, n, k, phi, target, base, step):
    """Applies ~ nn0indd with the motive ` phi(v) ` ; returns a step
    ( ( ph /\\ target e. NN0 ) -> phi(target) ) ."""
    hs = []
    for v in ("0", k, f"( {k} + 1 )", target):
        h, got = subw(pf, n, v, phi(n))
        assert norm(got) == norm(phi(v)), (got, phi(v))
        hs.append(h)
    return pf.s("nn0indd", hs + [base, step])


THMS = []


def add(th):
    THMS.append(th)
    return th


# ---------------------------------------------------------------------------
# The simulation of the loop of a fuel function.  A state is
# ( x NCPair o ) with a stack x and a fuel o.

FT = "( F ` t )"
SA = f"( ( NC1st ` t ) NCPair ( ( NC2nd ` t ) + 1 ) )"
SB = f"( if ( {FT} = 0 , 0 , ( {FT} - 1 ) ) NCPair ( NC2nd ` t ) )"
SBODY = f"if ( {FT} = 0 , {SA} , {SB} )"
SM = f"( t e. NN0 |-> {SBODY} )"
HM = "( t e. NN0 |-> ( NC1st ` ( NC1st ` t ) ) )"
IM = "( t e. NN0 |-> ( t NCPair 0 ) )"
MO = ("A. p e. NN0 A. q e. NN0 A. r e. NN0 ( ( ( F ` ( p NCPair q ) ) =/= 0 "
      "/\\ q <_ r ) -> ( F ` ( p NCPair r ) ) = ( F ` ( p NCPair q ) ) )")
GF = ("{ <. d , h >. | ( ( d e. NN0 /\\ h e. NN0 ) /\\ E. o e. NN0 "
      "( F ` ( d NCPair o ) ) = ( h + 1 ) ) }")
LG = f"( stkWhile ` {GF} )"
GFX = ("{ <. d , h >. | ( ( d e. NN0 /\\ h e. NN0 ) /\\ E. o e. NN0 "
       "( F ` ( d NCPair o ) ) = ( h + 1 ) ) }")


def IT(a, n, S=SM):
    """The ` n ` -fold iterate of ` S ` at ` a ` ."""
    return (f"( seq 0 ( ( u e. _V , v e. _V |-> ( {S} ` u ) ) , "
            f"( NN0 X. {{ {a} }} ) ) ` {n} )")


def HV(a, n):
    return f"( {HM} ` {IT(a, n)} )"


def RA(k, a="A"):
    return f"A. j e. ( 0 ..^ {k} ) {HV(a, 'j')} =/= 0"


def _stkprsfv():
    pf = Pf()
    s1, got = sube(pf, "t", "x", SBODY)
    eq = pf.s("eqid", "", f"{SM} = {SM}")
    a = pf.s("ovex", "", f"{SA.replace(' t ', ' x ')} e. _V")
    b = pf.s("ovex", "", f"{SB.replace(' t ', ' x ')} e. _V")
    c = pf.s("ifex", [a, b], f"{got} e. _V")
    fx = pf.s("fvmpt", [s1, eq, c], f"( x e. NN0 -> ( {SM} ` x ) = {got} )")
    hv, gotT = subw(pf, "x", "T", f"( {SM} ` x ) = {got}")
    pf.s("vtoclga", [hv, fx], f"( T e. NN0 -> {gotT} )", name="qed")
    return T("stkprsfv", "Value of the step of the simulation of the loop of "
             "a fuel function ` F ` : at a state ` T ` , a pair of a stack and "
             "a fuel, it raises the fuel if ` F ` has no result yet, and else "
             "replaces the stack by the result.",
             f"( T e. NN0 -> {gotT} )", pf.steps)


stkprsfv = add(_stkprsfv())


def mpimp(pf, ref, h, a, b):
    """Applies a closed implication ` ( a -> b ) ` to the step ` h ` ."""
    i = pf.s(ref, "", f"( {a} -> {b} )")
    return pf.s("ax-mp", [h, i])


def tT(s):
    return s.replace(" t ", " T ")


SAT, SBT, FTT = tT(SA), tT(SB), "( F ` T )"
SBDT = tT(SBODY)


def _stkprs0():
    pf = Pf()
    C = f"( T e. NN0 /\\ {FTT} = 0 )"
    a = pf.s("stkprsfv", "", f"( T e. NN0 -> ( {SM} ` T ) = {SBDT} )")
    a = pf.s("adantr", a, f"( {C} -> ( {SM} ` T ) = {SBDT} )")
    b = pf.s("iftrue", "", f"( {FTT} = 0 -> {SBDT} = {SAT} )")
    b = pf.s("adantl", b, f"( {C} -> {SBDT} = {SAT} )")
    pf.s("eqtrd", [a, b], name="qed")
    return T("stkprs0", "The step ~ stkprsfv raises the fuel when the fuel "
             "function has no result yet.",
             f"( {C} -> ( {SM} ` T ) = {SAT} )", pf.steps,
             )


stkprs0 = add(_stkprs0())


def _stkprs1():
    pf = Pf()
    C = f"( T e. NN0 /\\ {FTT} =/= 0 )"
    W = f"( {FTT} - 1 )"
    R = f"( {W} NCPair ( NC2nd ` T ) )"
    a = pf.s("stkprsfv", "", f"( T e. NN0 -> ( {SM} ` T ) = {SBDT} )")
    a = pf.s("adantr", a, f"( {C} -> ( {SM} ` T ) = {SBDT} )")
    b = pf.s("ifnefalse", "", f"( {FTT} =/= 0 -> {SBDT} = {SBT} )")
    b = pf.s("adantl", b, f"( {C} -> {SBDT} = {SBT} )")
    c = pf.s("ifnefalse", "", f"( {FTT} =/= 0 -> if ( {FTT} = 0 , 0 , {W} ) "
             f"= {W} )")
    c = pf.s("adantl", c, f"( {C} -> if ( {FTT} = 0 , 0 , {W} ) = {W} )")
    c = pf.s("oveq1d", c, f"( {C} -> {SBT} = {R} )")
    pf.s("eqtrd", [pf.s("eqtrd", [a, b]), c], name="qed")
    return T("stkprs1", "The step ~ stkprsfv replaces the stack by the result "
             "when the fuel function has one.",
             f"( {C} -> ( {SM} ` T ) = {R} )", pf.steps,
             )


stkprs1 = add(_stkprs1())


def _stkprhv():
    pf = Pf()
    s1, got = sube(pf, "t", "x", "( NC1st ` ( NC1st ` t ) )")
    eq = pf.s("eqid", "", f"{HM} = {HM}")
    c = pf.s("fvex", "", f"{got} e. _V")
    fx = pf.s("fvmpt", [s1, eq, c], f"( x e. NN0 -> ( {HM} ` x ) = {got} )")
    hv, gotT = subw(pf, "x", "T", f"( {HM} ` x ) = {got}")
    pf.s("vtoclga", [hv, fx], f"( T e. NN0 -> {gotT} )", name="qed")
    return T("stkprhv", "The halting test of the simulation of a loop is the "
             "top of the stack of the state.",
             f"( T e. NN0 -> {gotT} )", pf.steps)


stkprhv = add(_stkprhv())


def _stkprsrec():
    pf = Pf()
    C = "F e. PrimRec"
    idm = pf.s("primrecmptid", "", "( t e. NN0 |-> t ) e. PrimRec")
    fm = pf.s("primrecmptco", "", "( ( ( t e. NN0 |-> t ) e. PrimRec /\\ "
              f"F e. PrimRec ) -> ( t e. NN0 |-> {FT} ) e. PrimRec )")
    fm = pf.s("mpan", [idm, fm])
    m1 = mpimp(pf, "primrecmpt1st", idm, "( t e. NN0 |-> t ) e. PrimRec",
               "( t e. NN0 |-> ( NC1st ` t ) ) e. PrimRec")
    m2 = mpimp(pf, "primrecmpt2nd", idm, "( t e. NN0 |-> t ) e. PrimRec",
               "( t e. NN0 |-> ( NC2nd ` t ) ) e. PrimRec")
    m3 = mpimp(pf, "primrecmptsuc", m2, "( t e. NN0 |-> ( NC2nd ` t ) ) e. "
               "PrimRec", "( t e. NN0 |-> ( ( NC2nd ` t ) + 1 ) ) e. PrimRec")
    ma = pf.s("primrecmptpair", "", "( ( ( t e. NN0 |-> ( NC1st ` t ) ) e. "
              "PrimRec /\\ ( t e. NN0 |-> ( ( NC2nd ` t ) + 1 ) ) e. PrimRec ) "
              f"-> ( t e. NN0 |-> {SA} ) e. PrimRec )")
    ma = pf.s("mp2an", [m1, m3, ma])
    ma = pf.s("a1i", ma, f"( {C} -> ( t e. NN0 |-> {SA} ) e. PrimRec )")
    P = f"if ( {FT} = 0 , 0 , ( {FT} - 1 ) )"
    hs, got = sube(pf, "n", FT, "if ( n = 0 , 0 , ( n - 1 ) )")
    assert got == P, got
    hs = pf.s("adantl", hs, f"( ( {FT} e. NN0 /\\ n = {FT} ) -> "
              f"if ( n = 0 , 0 , ( n - 1 ) ) = {P} )")
    pr = pf.s("primrecpred", "", "( n e. NN0 |-> if ( n = 0 , 0 , ( n - 1 ) ) ) "
              "e. PrimRec")
    pp = pf.s("primrecmptsb1", hs, "( ( ( n e. NN0 |-> if ( n = 0 , 0 , "
              "( n - 1 ) ) ) e. PrimRec /\\ ( t e. NN0 |-> ( F ` t ) ) e. "
              f"PrimRec ) -> ( t e. NN0 |-> {P} ) e. PrimRec )")
    pp = pf.s("mpan", [pr, pp])
    pp = pf.s("syl", [fm, pp])
    mb = pf.s("primrecmptpair", "", f"( ( ( t e. NN0 |-> {P} ) e. PrimRec /\\ "
              "( t e. NN0 |-> ( NC2nd ` t ) ) e. PrimRec ) -> "
              f"( t e. NN0 |-> {SB} ) e. PrimRec )")
    mb = pf.s("mpan2", [m2, mb])
    mb = pf.s("syl", [pp, mb])
    fi = pf.s("primrecmptif0", "", f"( ( ( t e. NN0 |-> {FT} ) e. PrimRec /\\ "
              f"( t e. NN0 |-> {SA} ) e. PrimRec /\\ ( t e. NN0 |-> {SB} ) e. "
              f"PrimRec ) -> {SM} e. PrimRec )")
    pf.s("syl3anc", [fm, ma, mb, fi], name="qed")
    return T("stkprsrec", "The step ~ stkprsfv of the simulation of the loop "
             "of a primitive recursive fuel function is primitive recursive.",
             f"( {C} -> {SM} e. PrimRec )", pf.steps,
             dv=["$d t F $.", "$d n t F $."])


stkprsrec = add(_stkprsrec())


GFB = ("( ( d e. NN0 /\\ h e. NN0 ) /\\ E. o e. NN0 ( F ` ( d NCPair o ) ) = "
       "( h + 1 ) )")


def gfr(X, Y):
    return f"E. o e. NN0 ( F ` ( {X} NCPair o ) ) = ( {Y} + 1 )"


def _stkprgfbr():
    pf = Pf()
    C = "( X e. NN0 /\\ Y e. NN0 )"
    s1, w1 = subw(pf, "d", "X", GFB)
    s2, w2 = subw(pf, "h", "Y", w1)
    eq = pf.s("eqid", "", f"{GF} = {GF}")
    ab = pf.s("brabg", [s1, s2, eq], f"( {C} -> ( X {GF} Y <-> {w2} ) )")
    i = pf.s("id", "", f"( {C} -> {C} )")
    c = pf.s("biantrurd", i, f"( {C} -> ( {gfr('X', 'Y')} <-> {w2} ) )")
    pf.s("bitr4d", [ab, c], name="qed")
    return T("stkprgfbr", "The relation given by a fuel function, see "
             "~ klnffubri , in terms of its values.",
             f"( {C} -> ( X {GF} Y <-> {gfr('X', 'Y')} ) )", pf.steps,
             dv=["$d d h o X $.", "$d d h o Y $.", "$d d h o F $."])


stkprgfbr = add(_stkprgfbr())

FF = "F : NN0 --> NN0"
T1 = "( NC1st ` T )"
T2 = "( NC2nd ` T )"
TOPNZ = f"( NC1st ` {T1} ) =/= 0"


def fval(pf, env, X):
    """Step ( ctx -> ( F ` X ) e. NN0 ) from F : NN0 --> NN0 ."""
    i = pf.s("ffvelcdm", "", f"( ( {FF} /\\ {X} e. NN0 ) -> ( F ` {X} ) e. NN0 )")
    return pf.s("syl2anc", [env.get(FF), env.nn0(X), i])


def _stkprstep():
    pf = Pf()
    C = f"( {FF} /\\ T e. NN0 /\\ {TOPNZ} )"
    X1 = f"( NC1st ` ( {SM} ` T ) )"
    # Case: no result yet.
    CA = f"( {C} /\\ {FTT} = 0 )"
    ea = Env(pf, CA)
    ea.conj(A(A3(FF, nn("T"), TOPNZ), f"{FTT} = 0"))
    a1 = pf.s("stkprs0", "", f"( ( T e. NN0 /\\ {FTT} = 0 ) -> ( {SM} ` T ) = "
              f"{SAT} )")
    a1 = pf.s("syl2anc", [ea.nn0("T"), ea.get(f"{FTT} = 0"), a1])
    a2 = pf.s("fveq2d", a1, f"( {CA} -> {X1} = ( NC1st ` {SAT} ) )")
    a3 = pf.s("nc1stpair", "", f"( ( {T1} e. NN0 /\\ ( {T2} + 1 ) e. NN0 ) -> "
              f"( NC1st ` {SAT} ) = {T1} )")
    a3 = pf.s("syl2anc", [ea.nn0(T1), ea.nn0(f"( {T2} + 1 )"), a3])
    a4 = pf.s("eqtrd", [a2, a3])
    a5 = pf.s("breq1d", a4, f"( {CA} -> ( {X1} {LG} Y <-> {T1} {LG} Y ) )")
    ca = pf.s("biimpd", a5)
    # Case: a result.
    CB = f"( {C} /\\ {FTT} =/= 0 )"
    eb = Env(pf, CB)
    eb.conj(A(A3(FF, nn("T"), TOPNZ), f"{FTT} =/= 0"))
    W = f"( {FTT} - 1 )"
    f0 = fval(pf, eb, "T")
    i = pf.s("elnnne0", "", f"( {FTT} e. NN <-> ( {FTT} e. NN0 /\\ {FTT} =/= 0 ) )")
    fn = pf.s("sylanbrc", [f0, eb.get(f"{FTT} =/= 0"), i])
    eb.add(f"{FTT} e. NN", fn)
    wn = eb.nn0(W)
    b1 = pf.s("stkprs1", "", f"( ( T e. NN0 /\\ {FTT} =/= 0 ) -> ( {SM} ` T ) = "
              f"( {W} NCPair {T2} ) )")
    b1 = pf.s("syl2anc", [eb.nn0("T"), eb.get(f"{FTT} =/= 0"), b1])
    b2 = pf.s("fveq2d", b1, f"( {CB} -> {X1} = ( NC1st ` ( {W} NCPair {T2} ) ) )")
    b3 = pf.s("nc1stpair", "", f"( ( {W} e. NN0 /\\ {T2} e. NN0 ) -> "
              f"( NC1st ` ( {W} NCPair {T2} ) ) = {W} )")
    b3 = pf.s("syl2anc", [wn, eb.nn0(T2), b3])
    b4 = pf.s("breq1d", pf.s("eqtrd", [b2, b3]),
              f"( {CB} -> ( {X1} {LG} Y <-> {W} {LG} Y ) )")
    k1 = pf.s("ncpair1st2nd", "", f"( T e. NN0 -> ( {T1} NCPair {T2} ) = T )")
    k1 = pf.s("syl", [eb.nn0("T"), k1])
    k2 = pf.s("fveq2d", k1, f"( {CB} -> ( F ` ( {T1} NCPair {T2} ) ) = {FTT} )")
    k3 = pf.s("npcand", [pf.s("nn0cnd", f0), pf.s("1cnd", "", f"( {CB} -> 1 e. CC )")],
              f"( {CB} -> ( {W} + 1 ) = {FTT} )")
    k4 = pf.s("eqtr4d", [k2, k3])
    kb = pf.s("klnffubri", "", f"( ( ( {T1} e. NN0 /\\ {W} e. NN0 ) /\\ {T2} e. NN0 "
              f"/\\ ( F ` ( {T1} NCPair {T2} ) ) = ( {W} + 1 ) ) -> {T1} {GF} {W} )")
    kb = pf.s("syl3anc", [pf.s("jca", [eb.nn0(T1), wn]), eb.nn0(T2), k4, kb])
    ws = pf.s("stkwhilestep", "", f"( ( {GF} e. _V /\\ {T1} e. NN0 /\\ {TOPNZ} ) "
              f"-> ( {T1} {LG} Y <-> E. w ( {T1} {GF} w /\\ w {LG} Y ) ) )")
    gx = pf.s("klnffuex", "", f"{GF} e. _V")
    ws = pf.s("syl3anc", [pf.s("a1i", gx, f"( {CB} -> {GF} e. _V )"), eb.nn0(T1),
                          eb.get(TOPNZ), ws])
    CB2 = f"( {CB} /\\ {X1} {LG} Y )"
    h = pf.s("simpr", "", f"( {CB2} -> {X1} {LG} Y )")
    wl = pf.s("mpbid", [h, pf.s("adantr", b4, f"( {CB2} -> ( {X1} {LG} Y <-> "
                                  f"{W} {LG} Y ) )")])
    gw = pf.s("adantr", kb, f"( {CB2} -> {T1} {GF} {W} )")
    cj_ = pf.s("jca", [gw, wl])
    hs, got = subw(pf, "w", W, f"( {T1} {GF} w /\\ w {LG} Y )")
    sp = pf.s("spcev", [pf.s("ovex", "", f"{W} e. _V"), hs],
              f"( {got} -> E. w ( {T1} {GF} w /\\ w {LG} Y ) )")
    ex = pf.s("syl", [cj_, sp])
    r = pf.s("mpbird", [ex, pf.s("adantr", ws, f"( {CB2} -> ( {T1} {LG} Y <-> "
                                    f"E. w ( {T1} {GF} w /\\ w {LG} Y ) ) )")])
    cb = pf.s("ex", r)
    pf.s("pm2.61dane", [ca, cb], name="qed")
    return T("stkprstep", "One step of the simulation ~ stkprsfv from a state "
             "whose stack has a nonzero top keeps the result of the loop "
             "~ df-stkwhile of the relation of the fuel function.",
             f"( {C} -> ( {X1} {LG} Y -> {T1} {LG} Y ) )", pf.steps,
             )


stkprstep = add(_stkprstep())


SF = f"{SM} : NN0 --> NN0"


def prfacts(env, fpr):
    """Adds ` F : NN0 --> NN0 ` and ` S : NN0 --> NN0 ` from F e. PrimRec ."""
    pf = env.pf
    a = pf.s("primrecf", "", f"( F e. PrimRec -> {FF} )")
    env.add(FF, pf.s("syl", [fpr, a]))
    b = pf.s("stkprsrec", "", f"( F e. PrimRec -> {SM} e. PrimRec )")
    c = pf.s("primrecf", "", f"( {SM} e. PrimRec -> {SF} )")
    env.add(SF, pf.s("syl", [pf.s("syl", [fpr, b]), c]))


def itnn0(env, a, n):
    """Step ( ctx -> IT(a, n) e. NN0 ) ."""
    pf = env.pf
    i = pf.s("pritercl", "", f"( ( {SF} /\\ {a} e. NN0 /\\ {n} e. NN0 ) -> "
             f"{IT(a, n)} e. NN0 )")
    return env.add(f"{IT(a, n)} e. NN0", pf.s("syl3anc", [env.get(SF),
                                                         env.nn0(a), env.nn0(n), i]))


def hval(env, X):
    """Step ( ctx -> ( HM ` X ) = ( NC1st ` ( NC1st ` X ) ) ) ."""
    pf = env.pf
    i = pf.s("stkprhv", "", f"( {X} e. NN0 -> ( {HM} ` {X} ) = "
             f"( NC1st ` ( NC1st ` {X} ) ) )")
    return pf.s("syl", [env.nn0(X), i])


def _stkprfw():
    pf = Pf()
    PH = (f"( ( F e. PrimRec /\\ A e. NN0 /\\ K e. NN0 ) /\\ ( {HV('A', 'K')} = 0 "
          f"/\\ {RA('K')} ) )")
    XK = f"( NC1st ` {IT('A', 'K')} )"
    XI = lambda i: f"( NC1st ` {IT('A', i)} )"
    body = lambda i, v: f"( ( {i} + {v} ) = K -> {XI(i)} {LG} {XK} )"
    phi = lambda v: f"A. i e. NN0 {body('i', v)}"
    env = Env(pf, PH)
    env.conj(A(A3("F e. PrimRec", nn("A"), nn("K")),
               A(f"{HV('A', 'K')} = 0", RA("K"))))
    prfacts(env, env.get("F e. PrimRec"))
    itk = itnn0(env, "A", "K")
    xk = env.nn0(XK)
    tk = pf.s("eqtr3d", [hval(env, IT("A", "K")), env.get(f"{HV('A', 'K')} = 0")],
              f"( {PH} -> ( NC1st ` {XK} ) = 0 )")
    gx = pf.s("a1i", pf.s("klnffuex", "", f"{GF} e. _V"), f"( {PH} -> {GF} e. _V )")
    w0 = pf.s("stkwhile0", "", f"( ( {GF} e. _V /\\ {XK} e. NN0 /\\ "
              f"( NC1st ` {XK} ) = 0 ) -> ( {XK} {LG} {XK} <-> {XK} = {XK} ) )")
    w0 = pf.s("syl3anc", [gx, xk, tk, w0])
    kk = pf.s("mpbird", [pf.s("eqidd", "", f"( {PH} -> {XK} = {XK} )"), w0])
    # Base.
    eb = env.ext("i e. NN0").ext("( i + 0 ) = K")
    b1 = pf.s("addrid", "", "( i e. CC -> ( i + 0 ) = i )")
    b1 = pf.s("syl", [pf.s("nn0cnd", eb.nn0("i")), b1])
    b2 = pf.s("eqtr3d", [b1, eb.get("( i + 0 ) = K")])
    b3, _ = rwe(pf, eb.ctx, b2, "i", "K", XI("i"))
    b4 = pf.s("breq1d", b3, f"( {eb.ctx} -> ( {XI('i')} {LG} {XK} <-> "
              f"{XK} {LG} {XK} ) )")
    kk2 = pf.s("adantr", kk, f"( {eb.parent.ctx} -> {XK} {LG} {XK} )")
    kk2 = pf.s("adantr", kk2, f"( {eb.ctx} -> {XK} {LG} {XK} )")
    b5 = pf.s("mpbird", [kk2, b4])
    b6 = pf.s("ex", b5)
    base = pf.s("ralrimiva", b6, f"( {PH} -> {phi('0')} )")
    # Step.
    e1 = env.ext("l e. NN0").ext(phi("l"))
    e2 = e1.ext("z e. NN0")
    e3 = e2.ext("( z + ( l + 1 ) ) = K")
    hyp = e3.get("( z + ( l + 1 ) ) = K")
    zc = pf.s("nn0cnd", e3.nn0("z"))
    lc = pf.s("nn0cnd", e3.nn0("l"))
    oc = pf.s("1cnd", "", f"( {e3.ctx} -> 1 e. CC )")
    c1 = pf.s("add32", "", "( ( z e. CC /\\ 1 e. CC /\\ l e. CC ) -> "
              "( ( z + 1 ) + l ) = ( ( z + l ) + 1 ) )")
    c1 = pf.s("syl3anc", [zc, oc, lc, c1])
    c2 = pf.s("addass", "", "( ( z e. CC /\\ l e. CC /\\ 1 e. CC ) -> "
              "( ( z + l ) + 1 ) = ( z + ( l + 1 ) ) )")
    c2 = pf.s("syl3anc", [zc, lc, oc, c2])
    c3 = pf.s("eqtrd", [pf.s("eqtrd", [c1, c2]), hyp])
    hs, got = subw(pf, "i", "( z + 1 )", body("i", "l"))
    ih = pf.s("rspcv", hs, f"( ( z + 1 ) e. NN0 -> ( {phi('l')} -> {got} ) )")
    ih = pf.s("sylc", [e3.nn0("( z + 1 )"), e3.get(phi("l")), ih])
    ih = pf.s("mpd", [c3, ih])
    v1 = pf.s("pritervalsuc", "", f"( z e. NN0 -> {IT('A', '( z + 1 )')} = "
              f"( {SM} ` {IT('A', 'z')} ) )")
    v1 = pf.s("syl", [e3.nn0("z"), v1])
    v2 = pf.s("fveq2d", v1, f"( {e3.ctx} -> {XI('( z + 1 )')} = "
              f"( NC1st ` ( {SM} ` {IT('A', 'z')} ) ) )")
    v3 = pf.s("breq1d", v2, f"( {e3.ctx} -> ( {XI('( z + 1 )')} {LG} {XK} <-> "
              f"( NC1st ` ( {SM} ` {IT('A', 'z')} ) ) {LG} {XK} ) )")
    v4 = pf.s("mpbid", [ih, v3])
    # z e. ( 0 ..^ K ) .
    l1 = pf.s("nn0p1nn", "", "( l e. NN0 -> ( l + 1 ) e. NN )")
    l1 = pf.s("syl", [e3.nn0("l"), l1])
    k1 = pf.s("nn0nnaddcl", "", "( ( z e. NN0 /\\ ( l + 1 ) e. NN ) -> "
              "( z + ( l + 1 ) ) e. NN )")
    k1 = pf.s("syl2anc", [e3.nn0("z"), l1, k1])
    k2 = pf.s("eqeltrrd", [hyp, k1], f"( {e3.ctx} -> K e. NN )")
    g1 = pf.s("nngt0", "", "( ( l + 1 ) e. NN -> 0 < ( l + 1 ) )")
    g1 = pf.s("syl", [l1, g1])
    g2 = pf.s("ltaddpos", "", "( ( ( l + 1 ) e. RR /\\ z e. RR ) -> "
              "( 0 < ( l + 1 ) <-> z < ( z + ( l + 1 ) ) ) )")
    g2 = pf.s("syl2anc", [pf.s("nn0red", e3.nn0("( l + 1 )")),
                          pf.s("nn0red", e3.nn0("z")), g2])
    g3 = pf.s("mpbid", [g1, g2])
    g4 = pf.s("breqtrd", [g3, hyp], f"( {e3.ctx} -> z < K )")
    fz = pf.s("elfzo0", "", "( z e. ( 0 ..^ K ) <-> ( z e. NN0 /\\ K e. NN /\\ "
              "z < K ) )")
    fz = pf.s("syl3anbrc", [e3.nn0("z"), k2, g4, fz])
    hs2, got2 = subw(pf, "j", "z", f"{HV('A', 'j')} =/= 0")
    rz = pf.s("rspcv", hs2, f"( z e. ( 0 ..^ K ) -> ( {RA('K')} -> {got2} ) )")
    rz = pf.s("sylc", [fz, e3.get(RA("K")), rz])
    itnn0(e3, "A", "z")
    hz = hval(e3, IT("A", "z"))
    tz = pf.s("eqnetrrd", [hz, rz], f"( {e3.ctx} -> ( NC1st ` ( NC1st ` "
              f"{IT('A', 'z')} ) ) =/= 0 )")
    st = pf.s("stkprstep", "", f"( ( {FF} /\\ {IT('A', 'z')} e. NN0 /\\ ( NC1st ` "
              f"( NC1st ` {IT('A', 'z')} ) ) =/= 0 ) -> ( ( NC1st ` ( {SM} ` "
              f"{IT('A', 'z')} ) ) {LG} {XK} -> {XI('z')} {LG} {XK} ) )")
    st = pf.s("syl3anc", [e3.get(FF), e3.nn0(IT("A", "z")), tz, st])
    st = pf.s("mpd", [v4, st])
    st = pf.s("ex", st)
    st = pf.s("ralrimiva", st, f"( {e1.ctx} -> A. z e. NN0 {body('z', '( l + 1 )')} )")
    hc, _ = subw(pf, "z", "i", body("z", "( l + 1 )"))
    cb = pf.s("cbvralvw", hc, f"( A. z e. NN0 {body('z', '( l + 1 )')} <-> "
              f"{phi('( l + 1 )')} )")
    step = pf.s("sylib", [st, cb])
    ind = induct(pf, PH, "n", "l", phi, "K", base, step)
    ind = pf.s("mpdan", [env.nn0("K"), ind])
    h0, got0 = subw(pf, "i", "0", body("i", "K"))
    r0 = pf.s("rspcv", h0, f"( 0 e. NN0 -> ( {phi('K')} -> {got0} ) )")
    r0 = pf.s("mpsyl", [pf.s("0nn0", ""), ind, r0])
    a0 = pf.s("addlid", "", "( K e. CC -> ( 0 + K ) = K )")
    a0 = pf.s("syl", [pf.s("nn0cnd", env.nn0("K")), a0])
    r1 = pf.s("mpd", [a0, r0])
    p0 = pf.s("priterval0", "", f"( A e. NN0 -> {IT('A', '0')} = A )")
    p0 = pf.s("syl", [env.nn0("A"), p0])
    p1 = pf.s("fveq2d", p0, f"( {PH} -> {XI('0')} = ( NC1st ` A ) )")
    p2 = pf.s("breq1d", p1, f"( {PH} -> ( {XI('0')} {LG} {XK} <-> ( NC1st ` A ) "
              f"{LG} {XK} ) )")
    pf.s("mpbid", [r1, p2], name="qed")
    return T("stkprfw", "If the simulation ~ stkprsfv started at a state ` A ` "
             "halts after ` K ` steps, see ~ stkprhv , then the loop "
             "~ df-stkwhile of the relation of the fuel function leads from "
             "the stack of ` A ` to the stack of the final state.",
             f"( {PH} -> ( NC1st ` A ) {LG} {XK} )", pf.steps)


stkprfw = add(_stkprfw())


def PSB(sv, l="l", w="w", a="A"):
    return f"( {IT(a, l)} = ( {sv} NCPair {w} ) /\\ {RA(l, a)} )"


def PSE(sv, a="A"):
    return f"E. l e. NN0 E. w e. NN0 {PSB(sv, a=a)}"


def PS(a="A"):
    return f"{{ s e. NN0 | {PSE('s', a)} }}"


def elps(pf, X, a="A"):
    """Step ( X e. PS <-> ( X e. NN0 /\\ PSE(X) ) ) ."""
    h, got = subw(pf, "s", X, PSE("s", a))
    return pf.s("elrab", h, f"( {X} e. {PS(a)} <-> ( {X} e. NN0 /\\ {got} ) )")


def jc(pf, steps):
    """Conjunction of two or three steps."""
    if len(steps) == 2:
        return pf.s("jca", steps)
    return pf.s("3jca", steps)


def _stkpradv():
    pf = Pf()
    C1 = "( F e. PrimRec /\\ A e. NN0 /\\ K e. NN0 )"
    C2 = "( X e. NN0 /\\ P e. NN0 /\\ ( NC1st ` X ) =/= 0 )"
    EQ = f"{IT('A', 'K')} = ( X NCPair P )"
    C = f"( {C1} /\\ {C2} /\\ ( {EQ} /\\ {RA('K')} ) )"
    env = Env(pf, C)
    env.conj(A3(A3("F e. PrimRec", nn("A"), nn("K")),
                A3(nn("X"), nn("P"), "( NC1st ` X ) =/= 0"), A(EQ, RA("K"))))
    prfacts(env, env.get("F e. PrimRec"))
    eq = env.get(EQ)
    v1 = pf.s("pritervalsuc", "", f"( K e. NN0 -> {IT('A', '( K + 1 )')} = "
              f"( {SM} ` {IT('A', 'K')} ) )")
    v1 = pf.s("syl", [env.nn0("K"), v1])
    v2 = pf.s("fveq2d", eq, f"( {C} -> ( {SM} ` {IT('A', 'K')} ) = "
              f"( {SM} ` ( X NCPair P ) ) )")
    v3 = pf.s("eqtrd", [v1, v2])
    itnn0(env, "A", "K")
    h1 = hval(env, IT("A", "K"))
    t1 = pf.s("fveq2d", eq, f"( {C} -> ( NC1st ` {IT('A', 'K')} ) = "
              "( NC1st ` ( X NCPair P ) ) )")
    t2 = pf.s("nc1stpair", "", "( ( X e. NN0 /\\ P e. NN0 ) -> "
              "( NC1st ` ( X NCPair P ) ) = X )")
    t2 = pf.s("syl2anc", [env.nn0("X"), env.nn0("P"), t2])
    t3 = pf.s("fveq2d", pf.s("eqtrd", [t1, t2]), f"( {C} -> ( NC1st ` ( NC1st ` "
              f"{IT('A', 'K')} ) ) = ( NC1st ` X ) )")
    t4 = pf.s("eqnetrd", [pf.s("eqtrd", [h1, t3]), env.get("( NC1st ` X ) =/= 0")])
    sp = pf.s("priterlemsplit", "", f"( K e. NN0 -> ( {RA('( K + 1 )')} <-> "
              f"( {RA('K')} /\\ {HV('A', 'K')} =/= 0 ) ) )")
    sp = pf.s("syl", [env.nn0("K"), sp])
    r = pf.s("mpbird", [pf.s("jca", [env.get(RA("K")), t4]), sp])
    pf.s("jca", [v3, r], name="qed")
    return T("stkpradv", "One more step of the simulation ~ stkprsfv from a "
             "state whose stack has a nonzero top, see ~ stkprhv .",
             f"( {C} -> ( {IT('A', '( K + 1 )')} = ( {SM} ` ( X NCPair P ) ) "
             f"/\\ {RA('( K + 1 )')} ) )", pf.steps)


stkpradv = add(_stkpradv())

CH = [("hp1", "( ph -> F e. PrimRec )"), ("hp2", f"( ph -> {MO} )"),
      ("hp3", "( ph -> A e. NN0 )"), ("hp4", "( ph -> X e. NN0 )"),
      ("hp5", "( ph -> Y e. NN0 )"), ("hp6", "( ph -> Q e. NN0 )"),
      ("hp7", "( ph -> ( NC1st ` X ) =/= 0 )"),
      ("hp8", "( ph -> ( F ` ( X NCPair Q ) ) = ( Y + 1 ) )")]


def chfacts(env, phstep, names=None):
    """Adds the facts of the hypotheses ` CH ` ."""
    pf = env.pf
    names = names or {n: n for n, _ in CH}
    for n, h in CH:
        w = h[len("( ph -> "):-2]
        env.add(w, pf.s("syl", [phstep, names[n]]))


def advance(env, K, P):
    """Steps for ~ stkpradv at ` K ` , ` P ` ; returns the conjunction."""
    pf = env.pf
    EQ = f"{IT('A', K)} = ( X NCPair {P} )"
    i = pf.s("stkpradv", "", f"( ( ( F e. PrimRec /\\ A e. NN0 /\\ {K} e. NN0 ) "
             f"/\\ ( X e. NN0 /\\ {P} e. NN0 /\\ ( NC1st ` X ) =/= 0 ) /\\ "
             f"( {EQ} /\\ {RA(K)} ) ) -> ( {IT('A', f'( {K} + 1 )')} = "
             f"( {SM} ` ( X NCPair {P} ) ) /\\ {RA(f'( {K} + 1 )')} ) )")
    return pf.s("syl3anc", [
        jc(pf, [env.get("F e. PrimRec"), env.nn0("A"), env.nn0(K)]),
        jc(pf, [env.nn0("X"), env.nn0(P), env.get("( NC1st ` X ) =/= 0")]),
        jc(pf, [env.get(EQ), env.get(RA(K))]), i])


def _stkprhit():
    pf = Pf()
    EQ = f"{IT('A', 'K')} = ( X NCPair P )"
    FP = "( F ` ( X NCPair P ) )"
    C = (f"( ph /\\ ( K e. NN0 /\\ P e. NN0 ) /\\ ( {EQ} /\\ {RA('K')} /\\ "
         f"{FP} =/= 0 ) )")
    env = Env(pf, C)
    env.conj(A3("ph", A(nn("K"), nn("P")), A3(EQ, RA("K"), f"{FP} =/= 0")))
    chfacts(env, env.get("ph"))
    prfacts(env, env.get("F e. PrimRec"))
    ad = advance(env, "K", "P")
    a1 = pf.s("simpld", ad)
    a2 = pf.s("simprd", ad)
    XP = "( X NCPair P )"
    s1 = pf.s("stkprs1", "", f"( ( {XP} e. NN0 /\\ {FP} =/= 0 ) -> ( {SM} ` {XP} ) "
              f"= ( ( {FP} - 1 ) NCPair ( NC2nd ` {XP} ) ) )")
    s1 = pf.s("syl2anc", [env.nn0(XP), env.get(f"{FP} =/= 0"), s1])
    W = f"( {FP} - 1 )"
    f0 = fval(pf, env, XP)
    fn = pf.s("sylanbrc", [f0, env.get(f"{FP} =/= 0"),
                           pf.s("elnnne0", "", f"( {FP} e. NN <-> ( {FP} e. NN0 "
                                f"/\\ {FP} =/= 0 ) )")])
    env.add(f"{FP} e. NN", fn)
    wn = env.nn0(W)
    k3 = pf.s("npcand", [pf.s("nn0cnd", f0), pf.s("1cnd", "", f"( {C} -> 1 e. CC )")],
              f"( {C} -> ( {W} + 1 ) = {FP} )")
    k3 = pf.s("eqcomd", k3)
    fe = pf.s("klnffuneq", "", f"( ( {MO} /\\ ( X e. NN0 /\\ P e. NN0 /\\ Q e. NN0 ) "
              f"/\\ ( {W} e. NN0 /\\ Y e. NN0 ) ) -> ( ( {FP} = ( {W} + 1 ) /\\ "
              f"( F ` ( X NCPair Q ) ) = ( Y + 1 ) ) -> {W} = Y ) )")
    fe = pf.s("syl3anc", [env.get(MO), jc(pf, [env.nn0("X"), env.nn0("P"),
                                                env.nn0("Q")]),
                          jc(pf, [wn, env.nn0("Y")]), fe])
    fe = pf.s("mp2and", [k3, env.get("( F ` ( X NCPair Q ) ) = ( Y + 1 )"), fe])
    n2 = pf.s("nc2ndpair", "", f"( ( X e. NN0 /\\ P e. NN0 ) -> ( NC2nd ` {XP} ) "
              "= P )")
    n2 = pf.s("syl2anc", [env.nn0("X"), env.nn0("P"), n2])
    o1 = pf.s("oveq12d", [fe, n2], f"( {C} -> ( {W} NCPair ( NC2nd ` {XP} ) ) = "
              "( Y NCPair P ) )")
    e1 = pf.s("eqtrd", [pf.s("eqtrd", [a1, s1]), o1])
    hl, g1 = subw(pf, "l", "( K + 1 )", PSB("Y"))
    hw, g2 = subw(pf, "w", "P", g1)
    ev = pf.s("rspc2ev", [hl, hw], f"( ( ( K + 1 ) e. NN0 /\\ P e. NN0 /\\ {g2} ) "
              f"-> {PSE('Y')} )")
    ev = pf.s("syl3anc", [env.nn0("( K + 1 )"), env.nn0("P"),
                          pf.s("jca", [e1, a2]), ev])
    el = elps(pf, "Y")
    pf.s("sylanbrc", [env.nn0("Y"), ev, el], name="qed")
    return T("stkprhit", "If the simulation ~ stkprsfv reaches a state with "
             "the stack ` X ` and a fuel for which the fuel function has a "
             "result, then it reaches the stack ` Y ` of that result.",
             f"( {C} -> Y e. {PS()} )", pf.steps, hyps=CH)


stkprhit = add(_stkprhit())


def CBODY(k, i, v):
    return (f"( ( {IT('A', k)} = ( X NCPair {i} ) /\\ {RA(k)} /\\ Q <_ ( {i} + {v} ) ) "
            f"-> Y e. {PS()} )")


def CPHI(v):
    return f"A. k e. NN0 A. i e. NN0 {CBODY('k', 'i', v)}"


def hit(env, K, P):
    """Steps for ~ stkprhit at ` K ` , ` P ` in a context with ` ph ` ."""
    pf = env.pf
    EQ = f"{IT('A', K)} = ( X NCPair {P} )"
    FP = f"( F ` ( X NCPair {P} ) )"
    i = pf.s("stkprhit", [n for n, _ in CH], f"( ( ph /\\ ( {K} e. NN0 /\\ {P} e. NN0 ) "
             f"/\\ ( {EQ} /\\ {RA(K)} /\\ {FP} =/= 0 ) ) -> Y e. {PS()} )")
    return pf.s("syl3anc", [env.get("ph"), jc(pf, [env.nn0(K), env.nn0(P)]),
                            jc(pf, [env.get(EQ), env.get(RA(K)),
                                    env.get(f"{FP} =/= 0")]), i])


def closeab(pf, ctx, st, v):
    """From ( ( ctx /\\ ( a e. NN0 /\\ b e. NN0 ) ) -> CBODY(a, b, v) ) get
    ( ctx -> CPHI(v) ) ."""
    r = pf.s("ralrimivva", st, f"( {ctx} -> A. a e. NN0 A. b e. NN0 "
             f"{CBODY('a', 'b', v)} )")
    h1, g1 = subw(pf, "a", "k", CBODY("a", "b", v))
    h2, g2 = subw(pf, "b", "i", g1)
    c = pf.s("cbvral2vw", [h1, h2], f"( A. a e. NN0 A. b e. NN0 "
             f"{CBODY('a', 'b', v)} <-> {CPHI(v)} )")
    return pf.s("sylib", [r, c])


def _stkprclimb():
    pf = Pf()
    top = Env(pf, "ph")
    top.add("ph", pf.s("id", "", "( ph -> ph )"))
    chfacts(top, top.get("ph"))
    fq = "( F ` ( X NCPair Q ) )"
    y1 = pf.s("nn0p1nn", "", "( Y e. NN0 -> ( Y + 1 ) e. NN )")
    y1 = pf.s("syl", [top.nn0("Y"), y1])
    y2 = pf.s("nnne0", "", "( ( Y + 1 ) e. NN -> ( Y + 1 ) =/= 0 )")
    y2 = pf.s("syl", [y1, y2])
    fq0 = pf.s("eqnetrd", [top.get(f"{fq} = ( Y + 1 )"), y2])
    top.add(f"{fq} =/= 0", fq0)
    # Base.
    eb = top.ext("( a e. NN0 /\\ b e. NN0 )")
    eb.conj(A(nn("a"), nn("b")), eb.get("( a e. NN0 /\\ b e. NN0 )"))
    CB0 = (f"( {IT('A', 'a')} = ( X NCPair b ) /\\ {RA('a')} /\\ "
           "Q <_ ( b + 0 ) )")
    eb2 = eb.ext(CB0)
    eb2.conj(A3(f"{IT('A', 'a')} = ( X NCPair b )", RA("a"), "Q <_ ( b + 0 )"),
             eb2.get(CB0))
    b1 = pf.s("addrid", "", "( b e. CC -> ( b + 0 ) = b )")
    b1 = pf.s("syl", [pf.s("nn0cnd", eb2.nn0("b")), b1])
    b2 = pf.s("breqtrd", [eb2.get("Q <_ ( b + 0 )"), b1], f"( {eb2.ctx} -> Q <_ b )")
    MB = f"( ( {fq} =/= 0 /\\ Q <_ b ) -> ( F ` ( X NCPair b ) ) = {fq} )"
    m1 = ("( ( ( F ` ( p NCPair q ) ) =/= 0 /\\ q <_ r ) -> ( F ` ( p NCPair r ) ) "
          "= ( F ` ( p NCPair q ) ) )")
    s1, w1 = subw(pf, "p", "X", m1)
    s2, w2 = subw(pf, "q", "Q", w1)
    s3, w3 = subw(pf, "r", "b", w2)
    assert norm(w3) == norm(MB), w3
    mo = pf.s("rspc3v", [s1, s2, s3], f"( ( X e. NN0 /\\ Q e. NN0 /\\ b e. NN0 ) "
              f"-> ( {MO} -> {MB} ) )")
    mo = pf.s("syl3anc", [eb2.nn0("X"), eb2.nn0("Q"), eb2.nn0("b"), mo])
    mo = pf.s("mpd", [eb2.get(MO), mo])
    mo = pf.s("mpd", [pf.s("jca", [eb2.get(f"{fq} =/= 0"), b2]), mo])
    eb2.add("( F ` ( X NCPair b ) ) =/= 0",
            pf.s("eqnetrd", [mo, eb2.get(f"{fq} =/= 0")]))
    hb = hit(eb2, "a", "b")
    hb = pf.s("ex", hb)
    base = closeab(pf, "ph", hb, "0")
    # Step.
    e1 = top.ext("m e. NN0").ext(CPHI("m"))
    e2 = e1.ext("( a e. NN0 /\\ b e. NN0 )")
    e2.conj(A(nn("a"), nn("b")), e2.get("( a e. NN0 /\\ b e. NN0 )"))
    CS = (f"( {IT('A', 'a')} = ( X NCPair b ) /\\ {RA('a')} /\\ "
          "Q <_ ( b + ( m + 1 ) ) )")
    e3 = e2.ext(CS)
    e3.conj(A3(f"{IT('A', 'a')} = ( X NCPair b )", RA("a"),
               "Q <_ ( b + ( m + 1 ) )"), e3.get(CS))
    FB = "( F ` ( X NCPair b ) )"
    ea = e3.ext(f"{FB} = 0")
    prfacts(ea, ea.get("F e. PrimRec"))
    ad = advance(ea, "a", "b")
    a1 = pf.s("simpld", ad)
    a2 = pf.s("simprd", ad)
    XB = "( X NCPair b )"
    s0 = pf.s("stkprs0", "", f"( ( {XB} e. NN0 /\\ {FB} = 0 ) -> ( {SM} ` {XB} ) = "
              f"( ( NC1st ` {XB} ) NCPair ( ( NC2nd ` {XB} ) + 1 ) ) )")
    s0 = pf.s("syl2anc", [ea.nn0(XB), ea.get(f"{FB} = 0"), s0])
    ss, got = ea.simp(f"( ( NC1st ` {XB} ) NCPair ( ( NC2nd ` {XB} ) + 1 ) )")
    assert norm(got) == "( X NCPair ( b + 1 ) )", got
    eq1 = pf.s("eqtrd", [pf.s("eqtrd", [a1, s0]), ss])
    bc = pf.s("nn0cnd", ea.nn0("b"))
    mc = pf.s("nn0cnd", ea.nn0("m"))
    oc = pf.s("1cnd", "", f"( {ea.ctx} -> 1 e. CC )")
    c1 = pf.s("add32", "", "( ( b e. CC /\\ 1 e. CC /\\ m e. CC ) -> "
              "( ( b + 1 ) + m ) = ( ( b + m ) + 1 ) )")
    c1 = pf.s("syl3anc", [bc, oc, mc, c1])
    c2 = pf.s("addass", "", "( ( b e. CC /\\ m e. CC /\\ 1 e. CC ) -> "
              "( ( b + m ) + 1 ) = ( b + ( m + 1 ) ) )")
    c2 = pf.s("syl3anc", [bc, mc, oc, c2])
    c3 = pf.s("eqtrd", [c1, c2])
    q1 = pf.s("breqtrrd", [ea.get("Q <_ ( b + ( m + 1 ) )"), c3],
              f"( {ea.ctx} -> Q <_ ( ( b + 1 ) + m ) )")
    hk, gk = subw(pf, "k", "( a + 1 )", CBODY("k", "i", "m"))
    hi, gi = subw(pf, "i", "( b + 1 )", gk)
    ih = pf.s("rspc2v", [hk, hi], f"( ( ( a + 1 ) e. NN0 /\\ ( b + 1 ) e. NN0 ) -> "
              f"( {CPHI('m')} -> {gi} ) )")
    ih = pf.s("syl2anc", [ea.nn0("( a + 1 )"), ea.nn0("( b + 1 )"), ih])
    ih = pf.s("mpd", [ea.get(CPHI("m")), ih])
    ca = pf.s("mpd", [jc(pf, [eq1, a2, q1]), ih])
    eb_ = e3.ext(f"{FB} =/= 0")
    cb = hit(eb_, "a", "b")
    st = pf.s("pm2.61dane", [ca, cb])
    st = pf.s("ex", st)
    step = closeab(pf, e1.ctx, st, "( m + 1 )")
    ind = induct(pf, "ph", "n", "m", CPHI, "D", base, step)
    return T("stkprclimb", "If the simulation ~ stkprsfv reaches a state with "
             "the stack ` X ` , and ` Y ` is the result of the fuel function at "
             "` X ` with the fuel ` Q ` , then the simulation reaches the stack "
             "` Y ` : it raises the fuel until there is a result.  Induction on "
             "the missing fuel ` D ` .",
             f"( ( ph /\\ D e. NN0 ) -> {CPHI('D')} )", pf.steps, hyps=CH)


stkprclimb = add(_stkprclimb())


CLP = (f"A. x e. {PS()} A. y ( ( ( NC1st ` x ) =/= 0 /\\ x {GF} y ) -> "
       f"y e. {PS()} )")


def gfbr(pf, X, Y):
    """Step ( X GF Y <-> ( ( X e. NN0 /\\ Y e. NN0 ) /\\ E. o ... ) ) for
    set variables."""
    s1, w1 = subw(pf, "d", X, GFB)
    s2, w2 = subw(pf, "h", Y, w1)
    eq = pf.s("eqid", "", f"{GF} = {GF}")
    return pf.s("brab", [pf.s("vex", "", f"{X} e. _V"),
                         pf.s("vex", "", f"{Y} e. _V"), s1, s2, eq],
                f"( {X} {GF} {Y} <-> {w2} )"), w2


def _stkprcl():
    pf = Pf()
    C0 = f"( ( F e. PrimRec /\\ {MO} ) /\\ A e. NN0 )"
    top = Env(pf, C0)
    top.conj(A(A("F e. PrimRec", MO), nn("A")))
    e1 = top.ext(f"x e. {PS()}")
    G2 = f"( ( NC1st ` x ) =/= 0 /\\ x {GF} y )"
    e2 = e1.ext(G2)
    e2.conj(A("( NC1st ` x ) =/= 0", f"x {GF} y"), e2.get(G2))
    xp = pf.s("sylib", [e2.get(f"x e. {PS()}"), elps(pf, "x")])
    e2.add(nn("x"), pf.s("simpld", xp))
    e2.add(PSE("x"), pf.s("simprd", xp))
    br, _ = gfbr(pf, "x", "y")
    g1 = pf.s("sylib", [e2.get(f"x {GF} y"), br])
    e2.add(nn("y"), pf.s("simprd", pf.s("simpld", g1)))
    e2.add(gfr("x", "y"), pf.s("simprd", g1))
    # Rename the bound variables, which also occur in the context.
    PSA = f"E. a e. NN0 E. b e. NN0 {PSB('x', 'a', 'b')}"
    h1, g1 = subw(pf, "l", "a", PSB("x"))
    h2, g2 = subw(pf, "w", "b", g1)
    cv = pf.s("cbvrex2vw", [h1, h2], f"( {PSE('x')} <-> {PSA} )")
    e2.add(PSA, pf.s("sylib", [e2.get(PSE("x")), cv]))
    GC = "E. c e. NN0 ( F ` ( x NCPair c ) ) = ( y + 1 )"
    hc, _ = subw(pf, "o", "c", "( F ` ( x NCPair o ) ) = ( y + 1 )")
    cv2 = pf.s("cbvrexvw", hc, f"( {gfr('x', 'y')} <-> {GC} )")
    e2.add(GC, pf.s("sylib", [e2.get(gfr("x", "y")), cv2]))
    e3 = e2.ext("c e. NN0").ext("( F ` ( x NCPair c ) ) = ( y + 1 )")
    C3 = e3.ctx
    names = {}
    for n, h in CH:
        w = h[len("( ph -> "):-2]
        w = w.replace("X", "x").replace("Y", "y").replace("Q", "c")
        names[n] = e3.get(w)
    body = (f"( ( {IT('A', 'k')} = ( x NCPair i ) /\\ {RA('k')} /\\ c <_ ( i + c ) ) "
            f"-> y e. {PS()} )")
    cl = pf.s("stkprclimb", [names[n] for n, _ in CH],
              f"( ( {C3} /\\ c e. NN0 ) -> A. k e. NN0 A. i e. NN0 {body} )")
    cl = pf.s("mpdan", [e3.nn0("c"), cl])
    e4 = e3.ext("( a e. NN0 /\\ b e. NN0 )")
    e4.conj(A(nn("a"), nn("b")), e4.get("( a e. NN0 /\\ b e. NN0 )"))
    e5 = e4.ext(PSB("x", "a", "b"))
    hk, gk = subw(pf, "k", "a", body)
    hi, gi = subw(pf, "i", "b", gk)
    r = pf.s("rspc2v", [hk, hi], f"( ( a e. NN0 /\\ b e. NN0 ) -> ( A. k e. NN0 "
             f"A. i e. NN0 {body} -> {gi} ) )")
    r = pf.s("sylc", [e5.get("( a e. NN0 /\\ b e. NN0 )"),
                      pf.s("adantr", pf.s("adantr", cl, f"( {e4.ctx} -> A. k e. NN0 "
                                                    f"A. i e. NN0 {body} )"),
                           f"( {e5.ctx} -> A. k e. NN0 A. i e. NN0 {body} )"), r])
    le = pf.s("nn0addge2", "", "( ( c e. RR /\\ b e. NN0 ) -> c <_ ( b + c ) )")
    le = pf.s("syl2anc", [pf.s("nn0red", e5.nn0("c")), e5.nn0("b"), le])
    pb = e5.get(PSB("x", "a", "b"))
    r = pf.s("mpd", [pf.s("3jca", [pf.s("simpld", pb), pf.s("simprd", pb), le]), r])
    r = pf.s("ex", r)
    r = pf.s("ex", r)
    r = pf.s("rexlimdvv", r, f"( {C3} -> ( {PSA} -> y e. {PS()} ) )")
    r = pf.s("mpd", [e3.get(PSA), r])
    r = pf.s("ex", r)
    r = pf.s("rexlimdva", r, f"( {e2.ctx} -> ( {GC} -> y e. {PS()} ) )")
    r = pf.s("mpd", [e2.get(GC), r])
    r = pf.s("ex", r)
    r = pf.s("alrimiv", r, f"( {e1.ctx} -> A. y ( {G2} -> y e. {PS()} ) )")
    pf.s("ralrimiva", r, f"( {C0} -> {CLP} )", name="qed")
    return T("stkprcl", "The stacks reached by the simulation ~ stkprsfv from "
             "the state ` A ` are closed under the steps of the relation of a "
             "monotone fuel function, see ~ stkprclimb .",
             f"( {C0} -> {CLP} )", pf.steps)


stkprcl = add(_stkprcl())


NA = "( N NCPair 0 )"


def BWC(k, a=NA, m="M"):
    return (f"( {HV(a, k)} = 0 /\\ {RA(k, a)} /\\ {m} = ( NC1st ` {IT(a, k)} ) )")


def ra0(pf, ctx, a):
    """Step ( ctx -> RA(0, a) ) ."""
    body = f"{HV(a, 'j')} =/= 0"
    f0 = pf.s("fzo0", "", "( 0 ..^ 0 ) = (/)")
    f1 = pf.s("raleqi", f0, f"( {RA('0', a)} <-> A. j e. (/) {body} )")
    f2 = pf.s("mpbir", [pf.s("ral0", "", f"A. j e. (/) {body}"), f1])
    return pf.s("a1i", f2, f"( {ctx} -> {RA('0', a)} )")


def _stkprbw():
    pf = Pf()
    C = f"( ( F e. PrimRec /\\ {MO} ) /\\ N e. NN0 /\\ N {LG} M )"
    env = Env(pf, C)
    env.conj(A3(A("F e. PrimRec", MO), nn("N"), f"N {LG} M"))
    prfacts(env, env.get("F e. PrimRec"))
    P = PS(NA)
    cl = pf.s("stkprcl", "", f"( ( ( F e. PrimRec /\\ {MO} ) /\\ {NA} e. NN0 ) -> "
              f"{CLP.replace(' A ', f' {NA} ')} )")
    clp = CLP.replace(" A ", f" {NA} ")
    assert PS(NA) in clp
    cl = pf.s("syl2anc", [env.get(f"( F e. PrimRec /\\ {MO} )"), env.nn0(NA), cl])
    # N is reached at the start.
    p0 = pf.s("priterval0", "", f"( {NA} e. NN0 -> {IT(NA, '0')} = {NA} )")
    p0 = pf.s("syl", [env.nn0(NA), p0])
    h1, g1 = subw(pf, "l", "0", PSB("N", a=NA))
    h2, g2 = subw(pf, "w", "0", g1)
    ev = pf.s("rspc2ev", [h1, h2], f"( ( 0 e. NN0 /\\ 0 e. NN0 /\\ {g2} ) -> "
              f"{PSE('N', NA)} )")
    z = pf.s("a1i", pf.s("0nn0", ""), f"( {C} -> 0 e. NN0 )")
    ev = pf.s("syl3anc", [z, z, pf.s("jca", [p0, ra0(pf, C, NA)]), ev])
    np_ = pf.s("sylanbrc", [env.nn0("N"), ev, elps(pf, "N", NA)])
    inv = pf.s("stkwhileinv", "", f"( ( {GF} e. _V /\\ {clp} /\\ ( N e. {P} /\\ "
               f"N {LG} M ) ) -> ( M e. {P} /\\ ( NC1st ` M ) = 0 ) )")
    gx = pf.s("a1i", pf.s("klnffuex", "", f"{GF} e. _V"), f"( {C} -> {GF} e. _V )")
    inv = pf.s("syl3anc", [gx, cl, pf.s("jca", [np_, env.get(f"N {LG} M")]), inv])
    mp = pf.s("sylib", [pf.s("simpld", inv), elps(pf, "M", NA)])
    env.add(nn("M"), pf.s("simpld", mp))
    env.add("( NC1st ` M ) = 0", pf.s("simprd", inv))
    e2 = env.ext("( l e. NN0 /\\ w e. NN0 )")
    e2.conj(A(nn("l"), nn("w")), e2.get("( l e. NN0 /\\ w e. NN0 )"))
    e3 = e2.ext(PSB("M", a=NA))
    pb = e3.get(PSB("M", a=NA))
    eq = pf.s("simpld", pb)
    ra = pf.s("simprd", pb)
    n1 = pf.s("fveq2d", eq, f"( {e3.ctx} -> ( NC1st ` {IT(NA, 'l')} ) = "
              "( NC1st ` ( M NCPair w ) ) )")
    n2 = pf.s("nc1stpair", "", "( ( M e. NN0 /\\ w e. NN0 ) -> "
              "( NC1st ` ( M NCPair w ) ) = M )")
    n2 = pf.s("syl2anc", [e3.nn0("M"), e3.nn0("w"), n2])
    n3 = pf.s("eqtrd", [n1, n2])
    itnn0(e3, NA, "l")
    hv = hval(e3, IT(NA, "l"))
    n4 = pf.s("fveq2d", n3, f"( {e3.ctx} -> ( NC1st ` ( NC1st ` {IT(NA, 'l')} ) ) "
              "= ( NC1st ` M ) )")
    hz = pf.s("eqtrd", [pf.s("eqtrd", [hv, n4]), e3.get("( NC1st ` M ) = 0")])
    cj3 = pf.s("3jca", [hz, ra, pf.s("eqcomd", n3)])
    hk, gk = subw(pf, "k", "l", BWC("k"))
    ev2 = pf.s("rspcev", hk, f"( ( l e. NN0 /\\ {gk} ) -> E. k e. NN0 {BWC('k')} )")
    ev2 = pf.s("syl2anc", [e3.nn0("l"), cj3, ev2])
    ev2 = pf.s("ex", ev2)
    ev2 = pf.s("ex", ev2)
    r = pf.s("rexlimdvv", ev2, f"( {C} -> ( {PSE('M', NA)} -> E. k e. NN0 "
             f"{BWC('k')} ) )")
    pf.s("mpd", [pf.s("simprd", mp), r], name="qed")
    return T("stkprbw", "If the loop ~ df-stkwhile of the relation of a "
             "monotone primitive recursive fuel function leads from ` N ` to "
             "` M ` , then the simulation ~ stkprsfv started at ` ( N NCPair 0 ) ` "
             "halts with the stack ` M ` .",
             f"( {C} -> E. k e. NN0 {BWC('k')} )", pf.steps)


stkprbw = add(_stkprbw())


def tok(s_, a, b):
    """Replaces the token ` a ` by ` b ` ."""
    return " ".join(b if t == a else t for t in norm(s_).split())


IN = f"( {IM} ` n )"
KLB = (f"( ( n e. NN0 /\\ m e. NN0 ) /\\ E. k e. NN0 ( {HV(IN, 'k')} = 0 /\\ "
       f"{RA('k', IN)} /\\ m = ( NC1st ` {IT(IN, 'k')} ) ) )")
KL = f"{{ <. n , m >. | {KLB} }}"
MOF = f"( F e. PrimRec /\\ {MO} )"


def _stkprwhileeq():
    pf = Pf()
    ph = MOF
    e1 = pf.s("a1i", pf.s("stkwhilerel", "", f"Rel {LG}"), f"( {ph} -> Rel {LG} )")
    e2 = pf.s("a1i", pf.s("relopab", "", f"Rel {KL}"), f"( {ph} -> Rel {KL} )")
    e3 = pf.s("a1i", pf.s("stkwhiledmss", "", f"dom {LG} C_ NN0"),
              f"( {ph} -> dom {LG} C_ NN0 )")
    k1 = pf.s("opabssxp", "", f"{KL} C_ ( NN0 X. NN0 )")
    k2 = pf.s("dmss", "", f"( {KL} C_ ( NN0 X. NN0 ) -> dom {KL} C_ "
              "dom ( NN0 X. NN0 ) )")
    k3 = pf.s("dmxpss", "", "dom ( NN0 X. NN0 ) C_ NN0")
    k4 = pf.s("sstri", [pf.s("ax-mp", [k1, k2]), k3], f"dom {KL} C_ NN0")
    e4 = pf.s("a1i", k4, f"( {ph} -> dom {KL} C_ NN0 )")
    Cx = f"( {ph} /\\ x e. NN0 )"
    env = Env(pf, Cx)
    env.conj(A(A("F e. PrimRec", MO), nn("x")))
    XA = "( x NCPair 0 )"
    # x KL y .
    s1, w1 = subw(pf, "n", "x", KLB)
    s2, w2 = subw(pf, "m", "y", w1)
    eq = pf.s("eqid", "", f"{KL} = {KL}")
    br = pf.s("brab", [pf.s("vex", "", "x e. _V"), pf.s("vex", "", "y e. _V"),
                       s1, s2, eq], f"( x {KL} y <-> {w2} )")
    i1, gi = sube(pf, "t", "x", "( t NCPair 0 )")
    ix = pf.s("fvmpt", [i1, pf.s("eqid", "", f"{IM} = {IM}"),
                        pf.s("ovex", "", f"{XA} e. _V")],
              f"( x e. NN0 -> ( {IM} ` x ) = {XA} )")
    ix = pf.s("syl", [env.nn0("x"), ix])
    EXI = w2.split(" /\\ ", 2)
    EK = f"E. k e. NN0 {BWC('k', f'( {IM} ` x )', 'y')}"
    EK2 = f"E. k e. NN0 {BWC('k', XA, 'y')}"
    assert norm(w2) == norm(f"( ( x e. NN0 /\\ y e. NN0 ) /\\ {EK} )"), w2
    r1, got = rw(pf, Cx, ix, f"( {IM} ` x )", XA, EK)
    assert norm(got) == norm(EK2), got
    # Forward.
    ef = env.ext(f"x {LG} y")
    sx = pf.s("stkwhiless", "", f"( {GF} e. _V -> {LG} C_ ( NN0 X. NN0 ) )")
    sx = pf.s("ax-mp", [pf.s("klnffuex", "", f"{GF} e. _V"), sx])
    sb_ = pf.s("ssbri", sx, f"( x {LG} y -> x ( NN0 X. NN0 ) y )")
    bx = pf.s("brxp", "", "( x ( NN0 X. NN0 ) y <-> ( x e. NN0 /\\ y e. NN0 ) )")
    xy = pf.s("sylib", [pf.s("syl", [ef.get(f"x {LG} y"), sb_]), bx])
    bw = pf.s("stkprbw", "", f"( ( {MOF} /\\ x e. NN0 /\\ x {LG} y ) -> {EK2} )")
    bw = pf.s("syl3anc", [ef.get(MOF), ef.nn0("x"), ef.get(f"x {LG} y"), bw])
    bw = pf.s("mpbird", [bw, pf.s("adantr", r1, f"( {ef.ctx} -> ( {EK} <-> "
                                  f"{EK2} ) )")])
    f1 = pf.s("sylanbrc", [xy, bw, br])
    fw = pf.s("ex", f1)
    # Backward.
    ek = env.ext("k e. NN0").ext(BWC("k", XA, "y"))
    c3 = ek.get(BWC("k", XA, "y"))
    h0 = pf.s("simp1d", c3)
    ra = pf.s("simp2d", c3)
    ye = pf.s("simp3d", c3)
    fw2 = pf.s("stkprfw", "", f"( ( ( F e. PrimRec /\\ {XA} e. NN0 /\\ k e. NN0 ) /\\ "
               f"( {HV(XA, 'k')} = 0 /\\ {RA('k', XA)} ) ) -> ( NC1st ` {XA} ) {LG} "
               f"( NC1st ` {IT(XA, 'k')} ) )")
    fw2 = pf.s("syl2anc", [jc(pf, [ek.get("F e. PrimRec"), ek.nn0(XA), ek.nn0("k")]),
                           pf.s("jca", [h0, ra]), fw2])
    n1 = pf.s("nc1stpair", "", f"( ( x e. NN0 /\\ 0 e. NN0 ) -> ( NC1st ` {XA} ) = x )")
    n1 = pf.s("syl2anc", [ek.nn0("x"), ek.nn0("0"), n1])
    b1 = pf.s("breq12d", [n1, pf.s("eqcomd", ye)],
              f"( {ek.ctx} -> ( ( NC1st ` {XA} ) {LG} ( NC1st ` {IT(XA, 'k')} ) <-> "
              f"x {LG} y ) )")
    b2 = pf.s("mpbid", [fw2, b1])
    b3 = pf.s("ex", b2)
    b4 = pf.s("rexlimdva", b3, f"( {Cx} -> ( {EK2} -> x {LG} y ) )")
    b5 = pf.s("sylbid", [r1, b4])
    b6 = pf.s("simpr", "", f"( ( ( x e. NN0 /\\ y e. NN0 ) /\\ {EK} ) -> {EK} )")
    b7 = pf.s("sylbi", [br, b6])
    b8 = pf.s("syl5", [b7, b5], f"( {Cx} -> ( x {KL} y -> x {LG} y ) )")
    e5 = pf.s("impbid", [fw, b8])
    pf.s("stkeqrel", [e1, e2, e3, e4, e5], f"( {ph} -> {LG} = {KL} )", name="qed")
    return T("stkprwhileeq", "The loop ~ df-stkwhile of the relation of a "
             "monotone primitive recursive fuel function is in Kleene normal "
             "form, see ~ klnfi : the simulation ~ stkprsfv raises the fuel "
             "until the fuel function has a result and stops when the top of "
             "the stack is zero.",
             f"( {MOF} -> {LG} = {KL} )", pf.steps)


stkprwhileeq = add(_stkprwhileeq())


def _stkprwhile():
    pf = Pf()
    eq = pf.s("stkprwhileeq", "", f"( {MOF} -> {LG} = {KL} )")
    s1 = pf.s("stkprsrec", "", f"( F e. PrimRec -> {SM} e. PrimRec )")
    s1 = pf.s("adantr", s1, f"( {MOF} -> {SM} e. PrimRec )")
    idm = pf.s("primrecmptid", "", "( t e. NN0 |-> t ) e. PrimRec")
    h1 = mpimp(pf, "primrecmpt1st", idm, "( t e. NN0 |-> t ) e. PrimRec",
               "( t e. NN0 |-> ( NC1st ` t ) ) e. PrimRec")
    h2 = mpimp(pf, "primrecmpt1st", h1, "( t e. NN0 |-> ( NC1st ` t ) ) e. PrimRec",
               f"{HM} e. PrimRec")
    c0 = pf.s("primrecmptconst", "", "( 0 e. NN0 -> ( t e. NN0 |-> 0 ) e. PrimRec )")
    c0 = pf.s("ax-mp", [pf.s("0nn0", ""), c0])
    i1 = pf.s("primrecmptpair", "", "( ( ( t e. NN0 |-> t ) e. PrimRec /\\ "
              f"( t e. NN0 |-> 0 ) e. PrimRec ) -> {IM} e. PrimRec )")
    i1 = pf.s("mp2an", [idm, c0, i1])
    hi = pf.s("jca", [s1, pf.s("a1i", h2, f"( {MOF} -> {HM} e. PrimRec )")])
    io = pf.s("a1i", pf.s("pm3.2i", [i1, pf.s("primrec1st", "")],
                          f"( {IM} e. PrimRec /\\ NC1st e. PrimRec )"),
              f"( {MOF} -> ( {IM} e. PrimRec /\\ NC1st e. PrimRec ) )")
    kl = pf.s("klnfi", "", f"( ( ( {SM} e. PrimRec /\\ {HM} e. PrimRec ) /\\ "
              f"( {IM} e. PrimRec /\\ NC1st e. PrimRec ) ) -> {KL} e. KlNF )")
    kl = pf.s("syl2anc", [hi, io, kl])
    kp = pf.s("eleqtrdi", [kl, pf.s("klnfeq", "")], f"( {MOF} -> {KL} e. PartRec )")
    pf.s("eqeltrd", [eq, kp], name="qed")
    return T("stkprwhile", "The loop ~ df-stkwhile of the relation of a "
             "monotone primitive recursive fuel function is partial recursive.",
             f"( {MOF} -> {LG} e. PartRec )", pf.steps)


stkprwhile = add(_stkprwhile())

FU = ("{ w | E. e e. PrimRec ( A. p e. NN0 A. q e. NN0 A. r e. NN0 ( ( ( e ` "
      "( p NCPair q ) ) =/= 0 /\\ q <_ r ) -> ( e ` ( p NCPair r ) ) = ( e ` "
      "( p NCPair q ) ) ) /\\ w = { <. d , h >. | ( ( d e. NN0 /\\ h e. NN0 ) "
      "/\\ E. o e. NN0 ( e ` ( d NCPair o ) ) = ( h + 1 ) ) } ) }")


def _stkprwhilepr():
    pf = Pf()
    GFe, MOe = tok(GF, "F", "e"), tok(MO, "F", "e")
    EX = f"E. e e. PrimRec ( {MOe} /\\ G = {GFe} )"
    a = pf.s("klnfpartrecfu", "", f"PartRec C_ {FU}")
    a = pf.s("sseli", a, f"( G e. PartRec -> G e. {FU} )")
    b = pf.s("klnfelfu", "", f"( G e. PartRec -> ( G e. {FU} <-> {EX} ) )")
    c = pf.s("mpbid", [a, b])
    C = "( ( G e. PartRec /\\ e e. PrimRec ) /\\ ( " + MOe + f" /\\ G = {GFe} ) )"
    w = pf.s("stkprwhile", "", f"( ( e e. PrimRec /\\ {MOe} ) -> "
             f"( stkWhile ` {GFe} ) e. PartRec )")
    e0 = pf.s("simplr", "", f"( {C} -> e e. PrimRec )")
    e1 = pf.s("simprl", "", f"( {C} -> {MOe} )")
    w = pf.s("syl2anc", [e0, e1, w])
    g = pf.s("simprr", "", f"( {C} -> G = {GFe} )")
    g = pf.s("fveq2d", g, f"( {C} -> ( stkWhile ` G ) = ( stkWhile ` {GFe} ) )")
    r = pf.s("eqeltrd", [g, w])
    r = pf.s("ex", r)
    r = pf.s("rexlimdva", r, f"( G e. PartRec -> ( {EX} -> ( stkWhile ` G ) e. "
             "PartRec ) )")
    pf.s("mpd", [c, r], name="qed")
    return T("stkprwhilepr", "The loop ~ df-stkwhile of a partial recursive "
             "function is partial recursive: it is the relation of a monotone "
             "primitive recursive fuel function by ~ klnfpartrecfu , so "
             "~ stkprwhile applies.",
             "( G e. PartRec -> ( stkWhile ` G ) e. PartRec )", pf.steps)


stkprwhilepr = add(_stkprwhilepr())


INC = "( c e. NN0 |-> ( ( ( NC1st ` c ) + 1 ) NCPair ( NC2nd ` c ) ) )"
DEC = ("( c e. NN0 |-> ( if ( ( NC1st ` c ) = 0 , 0 , ( ( NC1st ` c ) - 1 ) )"
       " NCPair ( NC2nd ` c ) ) )")
PSH = "( c e. NN0 |-> ( 0 NCPair c ) )"
DUP = "( c e. NN0 |-> ( ( NC1st ` c ) NCPair c ) )"
SWP = ("( c e. NN0 |-> ( ( NC1st ` ( NC2nd ` c ) ) NCPair ( ( NC1st ` c ) "
       "NCPair ( NC2nd ` ( NC2nd ` c ) ) ) ) )")
ROT = ("( c e. NN0 |-> ( ( NC1st ` ( NC2nd ` ( NC2nd ` c ) ) ) NCPair "
       "( ( NC1st ` c ) NCPair ( ( NC1st ` ( NC2nd ` c ) ) NCPair "
       "( NC2nd ` ( NC2nd ` ( NC2nd ` c ) ) ) ) ) ) )")


def stc(s_):
    """The closure condition of ~ df-stkrec for ` s ` ."""
    return (f"( ( {INC} e. {s_} /\\ {DEC} e. {s_} /\\ {PSH} e. {s_} ) /\\ "
            f"( ( NC2nd e. {s_} /\\ {DUP} e. {s_} ) /\\ ( {SWP} e. {s_} /\\ "
            f"{ROT} e. {s_} ) ) /\\ A. f e. {s_} A. g e. {s_} ( ( f o. g ) e. {s_} "
            f"/\\ ( stkWhile ` f ) e. {s_} ) )")


def prm(pf, n, v="c"):
    """Step ( v e. NN0 |-> E ) e. PrimRec for a term tree ` n ` ."""
    e = rend(n)
    M = lambda x: f"( {v} e. NN0 |-> {x} ) e. PrimRec"
    if n == v:
        return pf.s("primrecmptid", "", M(v))
    if isinstance(n, str):
        i = pf.s("primrecmptconst", "", f"( {n} e. NN0 -> {M(n)} )")
        return pf.s("ax-mp", [pf.s(f"{n}nn0", ""), i])
    if isinstance(n, tuple) and n[0] == "pre" and n[1] == "if":
        # if ( A = 0 , 0 , ( A - 1 ) )
        a = n[2][0]
        A_ = rend(a)
        hs, got = sube(pf, "n", A_, "if ( n = 0 , 0 , ( n - 1 ) )")
        assert norm(got) == norm(e), (got, e)
        hs = pf.s("adantl", hs, f"( ( {A_} e. NN0 /\\ n = {A_} ) -> "
                  f"if ( n = 0 , 0 , ( n - 1 ) ) = {e} )")
        pr = pf.s("primrecpred", "", "( n e. NN0 |-> if ( n = 0 , 0 , ( n - 1 ) ) ) "
                  "e. PrimRec")
        i = pf.s("primrecmptsb1", hs, f"( ( ( n e. NN0 |-> if ( n = 0 , 0 , "
                 f"( n - 1 ) ) ) e. PrimRec /\\ {M(A_)} ) -> {M(e)} )")
        return pf.s("mp2an", [pr, prm(pf, a, v), i])
    A_, op, B_ = n
    if op == "`":
        ref = {"NC1st": "primrecmpt1st", "NC2nd": "primrecmpt2nd"}[A_]
        return mpimp(pf, ref, prm(pf, B_, v), M(rend(B_)), M(e))
    if op == "+":
        assert B_ == "1"
        return mpimp(pf, "primrecmptsuc", prm(pf, A_, v), M(rend(A_)), M(e))
    assert op == "NCPair"
    i = pf.s("primrecmptpair", "", f"( ( {M(rend(A_))} /\\ {M(rend(B_))} ) -> "
             f"{M(e)} )")
    return pf.s("mp2an", [prm(pf, A_, v), prm(pf, B_, v), i])


def _stkrecsspartrec():
    pf = Pf()
    ms = []
    for op in (INC, DEC, PSH, None, DUP, SWP, ROT):
        if op is None:
            st = pf.s("primrec2nd", "")
            cls = "NC2nd"
        else:
            st = prm(pf, parse(op)[4])
            cls = op
        ms.append(mpimp(pf, "primrecpartrec", st, f"{cls} e. PrimRec",
                        f"{cls} e. PartRec"))
    a = pf.s("3pm3.2i", ms[0:3])
    b = pf.s("pm3.2i", [pf.s("pm3.2i", ms[3:5]), pf.s("pm3.2i", ms[5:7])])
    co = pf.s("partrecco", "", "( ( f e. PartRec /\\ g e. PartRec ) -> "
              "( f o. g ) e. PartRec )")
    wh = pf.s("stkprwhilepr", "", "( f e. PartRec -> ( stkWhile ` f ) e. PartRec )")
    wh = pf.s("adantr", wh, "( ( f e. PartRec /\\ g e. PartRec ) -> "
              "( stkWhile ` f ) e. PartRec )")
    c = pf.s("rgen2", pf.s("jca", [co, wh]), "A. f e. PartRec A. g e. PartRec "
             "( ( f o. g ) e. PartRec /\\ ( stkWhile ` f ) e. PartRec )")
    abc = pf.s("3pm3.2i", [a, b, c], stc("PartRec"))
    mn = pf.s("stkrecmin", "", f"( ( PartRec e. _V /\\ {stc('PartRec')} ) -> "
              "StkRec C_ PartRec )")
    pf.s("mp2an", [pf.s("partrecex", ""), abc, mn], name="qed")
    return T("stkrecsspartrec", "Every stack program ~ df-stkrec is partial "
             "recursive.  The seven operations are primitive recursive, the "
             "partial recursive functions are closed under composition "
             "~ partrecco and under the loop ~ df-stkwhile by ~ stkprwhilepr .",
             "StkRec C_ PartRec", pf.steps)


stkrecsspartrec = add(_stkrecsspartrec())


def _stkprel():
    pf = Pf()
    pf.s("sseli", pf.s("stkrecsspartrec", ""), "( G e. StkRec -> G e. PartRec )",
         name="qed")
    return T("stkprel", "A stack program is a partial recursive function, see "
             "~ stkrecsspartrec .", "( G e. StkRec -> G e. PartRec )", pf.steps)


stkprel = add(_stkprel())


TOPF = ("{ <. x , y >. | ( x e. NN0 /\\ ( NC1st ` x ) e. dom F /\\ y = ( ( F ` "
        "( NC1st ` x ) ) NCPair ( NC2nd ` x ) ) ) }")
IMN = "( n e. NN0 |-> ( n NCPair 0 ) )"


def CMP(g):
    return f"( NC1st o. ( {g} o. {IMN} ) )"


PMF = "F e. ( NN0 ^pm NN0 )"


def _stkprtopeq():
    pf = Pf()
    ph = PMF
    Q = CMP(TOPF)
    pm = pf.s("elpmi", "", f"( {PMF} -> ( F : dom F --> NN0 /\\ dom F C_ NN0 ) )")
    ff = pf.s("simpld", pm)
    e1 = pf.s("syl", [ff, pf.s("frel", "", "( F : dom F --> NN0 -> Rel F )")])
    e2 = pf.s("a1i", pf.s("relco", "", f"Rel {Q}"), f"( {ph} -> Rel {Q} )")
    e3 = pf.s("simprd", pm)
    d1 = pf.s("dmcoss", "", f"dom {Q} C_ dom ( {TOPF} o. {IMN} )")
    d2 = pf.s("dmcoss", "", f"dom ( {TOPF} o. {IMN} ) C_ dom {IMN}")
    d3 = pf.s("dmmptss", pf.s("eqid", "", f"{IMN} = {IMN}"), f"dom {IMN} C_ NN0")
    d4 = pf.s("sstri", [pf.s("sstri", [d1, d2]), d3])
    e4 = pf.s("a1i", d4, f"( {ph} -> dom {Q} C_ NN0 )")
    Ca = f"( {ph} /\\ a e. NN0 )"
    env = Env(pf, Ca)
    env.conj(A(PMF, nn("a")))
    AN = "( a NCPair 0 )"
    hs, _ = sube(pf, "n", "a", "( n NCPair 0 )")
    m1 = pf.s("stkbrmpt", [hs, pf.s("ovex", "", "( n NCPair 0 ) e. _V"),
                           pf.s("ovex", "", f"{AN} e. _V")],
              f"( a e. NN0 -> ( a {IMN} w <-> w = {AN} ) )")
    m1 = pf.s("syl", [env.nn0("a"), m1])
    m2 = pf.s("stkbrcot", [m1, env.nn0(AN), env.nn0("a"),
                           pf.s("a1i", pf.s("vex", "", "z e. _V"),
                                f"( {Ca} -> z e. _V )")],
              f"( {Ca} -> ( a ( {TOPF} o. {IMN} ) z <-> {AN} {TOPF} z ) )")
    VN = "( ( F ` a ) NCPair 0 )"
    m3 = pf.s("stktopbr", "", f"( ( a e. NN0 /\\ 0 e. NN0 ) -> ( {AN} {TOPF} z <-> "
              f"( a e. dom F /\\ z = {VN} ) ) )")
    m3 = pf.s("syl2anc", [env.nn0("a"), env.nn0("0"), m3])
    m4 = pf.s("bitrd", [m2, m3])
    m5 = pf.s("stkbrco", [m4, pf.s("a1i", pf.s("ovex", "", f"{VN} e. _V"),
                                   f"( {Ca} -> {VN} e. _V )"),
                          env.nn0("a"),
                          pf.s("a1i", pf.s("vex", "", "b e. _V"),
                               f"( {Ca} -> b e. _V )")],
              f"( {Ca} -> ( a {Q} b <-> ( a e. dom F /\\ {VN} NC1st b ) ) )")
    ed = env.ext("a e. dom F")
    vn = ed.nn0(VN)
    fa = ed.nn0("( F ` a )")
    fn = mpimp(pf, "ffn", pf.s("nc1stf", ""), "NC1st : NN0 --> NN0", "NC1st Fn NN0")
    g1 = pf.s("fnbrfvb", "", f"( ( NC1st Fn NN0 /\\ {VN} e. NN0 ) -> "
              f"( ( NC1st ` {VN} ) = b <-> {VN} NC1st b ) )")
    g1 = pf.s("sylancr", [fn, vn, g1])
    g2 = pf.s("nc1stpair", "", f"( ( ( F ` a ) e. NN0 /\\ 0 e. NN0 ) -> "
              f"( NC1st ` {VN} ) = ( F ` a ) )")
    g2 = pf.s("syl2anc", [fa, ed.nn0("0"), g2])
    g3 = pf.s("eqeq1d", g2, f"( {ed.ctx} -> ( ( NC1st ` {VN} ) = b <-> "
              "( F ` a ) = b ) )")
    g4 = pf.s("bitr3d", [g1, g3])
    g5 = pf.s("pm5.32da", g4, f"( {Ca} -> ( ( a e. dom F /\\ {VN} NC1st b ) <-> "
              "( a e. dom F /\\ ( F ` a ) = b ) ) )")
    fu = pf.s("syl", [ff, pf.s("ffun", "", "( F : dom F --> NN0 -> Fun F )")])
    f1 = pf.s("funbrfv2b", "", "( Fun F -> ( a F b <-> ( a e. dom F /\\ "
              "( F ` a ) = b ) ) )")
    f1 = pf.s("syl", [fu, f1])
    f1 = pf.s("adantr", f1, f"( {Ca} -> ( a F b <-> ( a e. dom F /\\ "
              "( F ` a ) = b ) ) )")
    e5 = pf.s("bitr4d", [f1, pf.s("bitrd", [m5, g5])])
    pf.s("stkeqrel", [e1, e2, e3, e4, e5], f"( {ph} -> F = {Q} )", name="qed")
    return T("stkprtopeq", "A partial function on ` NN0 ` is recovered from "
             "the stack program on the top of the stack, see ~ stktopbr : "
             "push the argument on the empty stack, run, and read the top.",
             f"( {PMF} -> F = {Q} )", pf.steps)


stkprtopeq = add(_stkprtopeq())


def _stkprco():
    pf = Pf()
    g = pf.s("stkprel", "", "( G e. StkRec -> G e. PartRec )")
    i0 = prm(pf, parse("( n NCPair 0 )"), "n")
    i1 = mpimp(pf, "primrecpartrec", i0, f"{IMN} e. PrimRec", f"{IMN} e. PartRec")
    c1 = pf.s("partrecco", "", f"( ( G e. PartRec /\\ {IMN} e. PartRec ) -> "
              f"( G o. {IMN} ) e. PartRec )")
    c1 = pf.s("mpan2", [i1, c1])
    c2 = pf.s("partrecco", "", f"( ( NC1st e. PartRec /\\ ( G o. {IMN} ) e. "
              f"PartRec ) -> {CMP('G')} e. PartRec )")
    c2 = pf.s("mpan", [pf.s("partrec1st", ""), c2])
    pf.s("3syl", [g, c1, c2], name="qed")
    return T("stkprco", "Running a stack program on the stack with the single "
             "entry ` n ` and reading the top gives a partial recursive "
             "function.",
             f"( G e. StkRec -> {CMP('G')} e. PartRec )", pf.steps)


stkprco = add(_stkprco())


def _stkrecpartrec():
    pf = Pf()
    fw = pf.s("partrecstk", "", f"( F e. PartRec -> {TOPF} e. StkRec )")
    fw = pf.s("a1i", fw, f"( {PMF} -> ( F e. PartRec -> {TOPF} e. StkRec ) )")
    eq = pf.s("stkprtopeq", "", f"( {PMF} -> F = {CMP(TOPF)} )")
    co = pf.s("stkprco", "", f"( {TOPF} e. StkRec -> {CMP(TOPF)} e. PartRec )")
    e1 = pf.s("eleq1d", eq, f"( {PMF} -> ( F e. PartRec <-> {CMP(TOPF)} e. "
              "PartRec ) )")
    bw = pf.s("imbitrrid", [co, e1], f"( {PMF} -> ( {TOPF} e. StkRec -> "
              "F e. PartRec ) )")
    pf.s("impbid", [fw, bw], name="qed")
    return T("stkrecpartrec", "A partial function on ` NN0 ` is partial "
             "recursive if and only if the stack program applying it to the "
             "top of the stack, see ~ stktopbr , is a stack program "
             "~ df-stkrec .  Together with ~ stkrecsspartrec : stack programs "
             "are a model of computation equivalent to the partial recursive "
             "functions.",
             f"( {PMF} -> ( F e. PartRec <-> {TOPF} e. StkRec ) )", pf.steps)


stkrecpartrec = add(_stkrecpartrec())


def _stkreceq():
    pf = Pf()
    EX = f"E. g e. StkRec F = {CMP('g')}"
    pm = pf.s("sseli", pf.s("partrecpm", ""), f"( F e. PartRec -> {PMF} )")
    eq = pf.s("stkprtopeq", "", f"( {PMF} -> F = {CMP(TOPF)} )")
    eq = pf.s("syl", [pm, eq])
    st = pf.s("partrecstk", "", f"( F e. PartRec -> {TOPF} e. StkRec )")
    hs, got = subw(pf, "g", TOPF, f"F = {CMP('g')}")
    ev = pf.s("rspcev", hs, f"( ( {TOPF} e. StkRec /\\ {got} ) -> {EX} )")
    fw = pf.s("syl2anc", [st, eq, ev])
    co = pf.s("stkprco", "", f"( g e. StkRec -> {CMP('g')} e. PartRec )")
    e1 = pf.s("eleq1", "", f"( F = {CMP('g')} -> ( F e. PartRec <-> {CMP('g')} e. "
              "PartRec ) )")
    b1 = pf.s("syl5ibrcom", [co, e1], f"( g e. StkRec -> ( F = {CMP('g')} -> "
              "F e. PartRec ) )")
    bw = pf.s("rexlimiv", b1, f"( {EX} -> F e. PartRec )")
    pf.s("impbii", [fw, bw], name="qed")
    return T("stkreceq", "Stack programs are a fourth model of computation "
             "equivalent to the partial recursive functions: a function is "
             "partial recursive if and only if it is computed by a stack "
             "program ` g ` started on the stack with the single entry "
             "` n ` , reading the top of the result.  See also "
             "~ stkrecsspartrec and ~ stkrecpartrec .",
             f"( F e. PartRec <-> {EX} )", pf.steps)


stkreceq = add(_stkreceq())


ALL = THMS
