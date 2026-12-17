"""Lambda definable functions are partial recursive:  lifting, substitution
and complete development of lambda terms are primitive recursive (by
course-of-values recursion ~ primreccov2 ), Church numerals can be coded and
decoded primitive recursively, and ~ primrecrun turns the iteration of the
complete development into a partial recursive function."""
import os
import re
import textwrap

AUTHOR = "opus"

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(os.path.dirname(HERE))
SRCFILE = os.environ.get("SRC", os.path.join(REPO, "mm", "set.mm"))

# ---------------------------------------------------------------------------
# Statements of existing labels, read from the database.
# ---------------------------------------------------------------------------
_STMTS = None
OWN = {}


def _load():
    global _STMTS
    if _STMTS is not None:
        return
    text = open(SRCFILE, encoding="utf-8").read()
    k = text.find(" primrecsslamdef $p")
    k = text.find("$}", k)
    text = re.sub(r"\$\(.*?\$\)", " ", text[:k], flags=re.S)
    _STMTS = {}
    for m in re.finditer(r"(\S+)\s+\$([pae])\s+\|-(.*?)\$[=.]", text,
                         flags=re.S):
        _STMTS[m.group(1)] = " ".join(m.group(3).split())


def stmt(label):
    if label in OWN:
        return OWN[label]
    _load()
    return _STMTS[label]


def norm(s):
    """Normalizes spacing and writes conjunctions."""
    return " ".join(s.replace("&", "/\\").split())


def inst(label, subs):
    """The statement of ` label ` with variables replaced simultaneously."""
    out = []
    for t in stmt(label).split():
        out.append(norm(subs[t]) if t in subs else t)
    return " ".join(out)


# ---------------------------------------------------------------------------
# Terms:  atoms are strings, compound terms are tuples
#   ('fv', F, A)         ( F ` A )
#   ('op', A, O, B)      ( A O B )
#   ('if', C, A, B)      if ( C , A , B )
#   ('seq', OP, A)       seq 0 ( OP , ( NN0 X. { A } ) )
# conditions ('rel', R, A, B) and ('not', C).
# ---------------------------------------------------------------------------
MAC = {}


def parse(s, wff=False):
    s = norm(s)
    for m in sorted(MAC, key=lambda m: -len(MAC[m])):
        s = s.replace(MAC[m], m)
    toks = s.split()
    pos = [0]

    def peek():
        return toks[pos[0]]

    def take(x=None):
        t = toks[pos[0]]
        if x is not None and t != x:
            raise ValueError(f"expected {x} got {t} at {pos[0]} in {s}")
        pos[0] += 1
        return t

    def group():
        """Raw tokens of a balanced parenthesized group."""
        depth = 0
        out = []
        while True:
            t = take()
            out.append(t)
            if t == "(":
                depth += 1
            elif t == ")":
                depth -= 1
                if depth == 0:
                    return " ".join(out)

    def term():
        t = peek()
        if t == "(":
            take()
            if toks[pos[0] + 1] == "e." and toks[pos[0]] not in "()":
                # a mapping, kept as raw text
                pos[0] -= 1
                return group()
            a = term()
            if peek() == "`":
                take()
                b = term()
                take(")")
                return ("fv", a, b)
            o = term() if peek() in ("(",) else take()
            b = term()
            take(")")
            return ("op", a, o, b)
        if t == "if":
            take()
            take("(")
            c = cond()
            take(",")
            a = term()
            take(",")
            b = term()
            take(")")
            return ("if", c, a, b)
        if t == "seq":
            take()
            take("0")
            take("(")
            op = group()
            take(",")
            take("(")
            take("NN0")
            take("X.")
            take("{")
            a = term()
            take("}")
            take(")")
            take(")")
            return ("seq", op, a)
        return take()

    def cond():
        if peek() == "-.":
            take()
            return ("not", cond())
        a = term()
        r = take()
        b = term()
        return ("rel", r, a, b)

    t = cond() if wff else term()
    if pos[0] != len(toks):
        raise ValueError("trailing tokens in " + s)
    return t


def R(t):
    """Renders a term or condition."""
    if isinstance(t, str):
        if " " in t:
            return " ".join(MAC.get(x, x) for x in t.split())
        return MAC.get(t, t)
    k = t[0]
    if k == "fv":
        return f"( {R(t[1])} ` {R(t[2])} )"
    if k == "op":
        return f"( {R(t[1])} {R(t[2])} {R(t[3])} )"
    if k == "if":
        return f"if ( {R(t[1])} , {R(t[2])} , {R(t[3])} )"
    if k == "seq":
        return f"seq 0 ( {R(t[1])} , ( NN0 X. {{ {R(t[2])} }} ) )"
    if k == "rel":
        return f"{R(t[2])} {t[1]} {R(t[3])}"
    if k == "not":
        return f"-. {R(t[1])}"
    raise ValueError(t)


def T_(t):
    return parse(t) if isinstance(t, str) else t


def toks(t):
    return set(R(t).split())


def sub(t, a, b):
    """Replaces the subterm ` a ` by ` b ` everywhere."""
    if t == a:
        return b
    if isinstance(t, str):
        return t
    return tuple(sub(x, a, b) if not isinstance(x, str) or x == a else x
                 for x in t)


# ---------------------------------------------------------------------------
# Splitting formulas.
# ---------------------------------------------------------------------------
def _top(s, ops):
    """Splits ` ( a op b op c ) ` at top level operators."""
    tk = s.split()
    if tk[0] != "(" or tk[-1] != ")":
        return None
    depth = 0
    parts, cur, op = [], [], None
    for t in tk[1:-1]:
        if t in "({":
            depth += 1
        elif t in ")}":
            depth -= 1
        if depth == 0 and t in ops:
            if op is not None and t != op:
                return None
            op = t
            parts.append(" ".join(cur))
            cur = []
        else:
            cur.append(t)
    if depth != 0 or op is None:
        return None
    parts.append(" ".join(cur))
    return op, parts


def split_imp(s):
    r = _top(s, ("->",))
    if not r or len(r[1]) != 2:
        raise ValueError("not an implication: " + s)
    return r[1]


def split_conj(s):
    r = _top(s, ("/\\",))
    return r[1] if r else None


def imp(c, f):
    return f"( {c} -> {f} )"


# ---------------------------------------------------------------------------
# Theorems.
# ---------------------------------------------------------------------------
ALL = []


def T(label, text, concl, steps, dv=(), hyps=()):
    """Packs one theorem, adding ` |- ` to formulas.  A step whose hypothesis
    names are not earlier steps or hypotheses gets a step of its own (a
    closed theorem)."""
    names = set(h[0] for h in hyps)
    out = []
    for st in steps:
        for r in st[2].split():
            if r not in names:
                out.append((r, r, ""))
                names.add(r)
        if len(st) > 3 and st[3]:
            out.append((st[0], st[1], st[2], "|- " + norm(st[3])))
        else:
            out.append(tuple(st[:3]))
        names.add(st[0])
    hy = []
    ren = {}
    for n, h in hyps:
        n2 = n
        for extra in [""] + list("123456789") + ["d", "df", "dfn", "def",
                                                 "hyp", "ab", "abc"]:
            n2 = n + extra
            lines = textwrap.wrap(
                f"{label}.{n2} $e |- {norm(h)} $.", 75,
                break_long_words=False, break_on_hyphens=False)
            if all(len(x) <= 73 for x in lines[1:]):
                break
        ren[n] = n2
        hy.append((n2, "|- " + norm(h)))
    out = [(st[0], st[1], " ".join(ren.get(r, r) for r in st[2].split()))
           + tuple(st[3:]) for st in out]
    th = dict(
        label=label, lean=None, text=text, hyps=hy,
        concl="|- " + norm(concl), steps=out, dvlines=list(dv),
    )
    OWN[label] = norm(concl)
    for n, h in hyps:
        OWN[f"{label}.{n}"] = norm(h)
    ALL.append(th)
    return th


# ---------------------------------------------------------------------------
# Proof builder.
# ---------------------------------------------------------------------------
DIG = {"0": "0nn0", "1": "1nn0", "2": "2nn0", "3": "3nn0"}


class Pf:
    def __init__(self, tag="s", hyps=()):
        self.steps, self.k, self.tag = [], 0, tag
        self.F, self.have, self.parent = {}, {}, {}
        self.fns = {}       # function class -> closed step "F e. PrimRec"
        self.maps = {}      # class F -> step "( ctx -> F : NN0 --> NN0 )"
        self.dep = set()    # atoms that depend on the mapping variable
        for n, h in hyps:
            self.F[n] = norm(h)
            self.have[norm(h)] = n

    # basic steps ----------------------------------------------------------
    def add(self, ref, hyps, f, name=None):
        f = norm(f)
        if name is None and f in self.have:
            return self.have[f]
        if name is None:
            self.k += 1
            name = f"{self.tag}{self.k}"
        if isinstance(hyps, str):
            hyps = hyps.split()
        self.steps.append((name, ref, " ".join(hyps), f))
        self.F[name] = f
        self.have[f] = name
        return name

    def lem(self, label, **subs):
        return self.add(label, [], inst(label, subs))

    def a1i(self, ctx, n):
        return self.add("a1i", [n], imp(ctx, self.F[n]))

    def ext(self, ctx, c):
        """The context ` ( ctx /\\ c ) ` ."""
        new = f"( {ctx} /\\ {norm(c)} )"
        self.parent[new] = ctx
        self.add("simpr", [], imp(new, c))
        return new

    def get(self, ctx, fact):
        f = imp(ctx, norm(fact))
        if f in self.have:
            return self.have[f]
        if ctx in self.parent:
            n = self.get(self.parent[ctx], fact)
            if n:
                return self.add("adantr", [n], f)
        return None

    def put(self, ctx, fact, n):
        """Registers a step proving ` ( ctx -> fact ) ` ."""
        self.have[imp(ctx, norm(fact))] = n
        return n

    def need(self, ctx, fact):
        n = self.get(ctx, fact)
        if n is None:
            raise ValueError(f"missing ( {ctx} -> {fact} )")
        return n

    def conj(self, ctx, ant, args):
        f = imp(ctx, ant)
        if args and self.F[args[0]] == f:
            return args.pop(0)
        parts = split_conj(ant)
        if parts is None:
            raise ValueError(f"cannot match {ant} with "
                             f"{self.F[args[0]] if args else None}")
        ns = [self.conj(ctx, p, args) for p in parts]
        return self.add({2: "jca", 3: "3jca"}[len(ns)], ns, f)

    def use(self, ctx, label, args=(), hyps=(), **subs):
        """From steps ` ( ctx -> a_i ) ` and the lemma ` ( A -> C ) ` ,
        the step ` ( ctx -> C ) ` ."""
        I = inst(label, subs)
        n = self.add(label, list(hyps), I)
        if not args:
            return self.a1i(ctx, n)
        ant, cons = split_imp(I)
        args = list(args)
        c = self.conj(ctx, ant, args)
        if args:
            raise ValueError(f"unused args {args} for {label}")
        return self.add("syl", [c, n], imp(ctx, cons))

    def mpd(self, a, b):
        """From ` ( ph -> ps ) ` and ` ( ph -> ( ps -> ch ) ) ` ."""
        ctx, x = split_imp(self.F[b])
        _, ch = split_imp(x)
        return self.add("mpd", [a, b], imp(ctx, ch))

    def eq(self, ref, hyps, ctx, a, b):
        return self.add(ref, hyps, imp(ctx, f"{R(a)} = {R(b)}"))

    def trans(self, ctx, names):
        """Chains equalities ` ( ctx -> a = b ) ` , ` ( ctx -> b = c ) ` ...
        given in any orientation that fits."""
        def sides(n):
            c, e = split_imp(self.F[n])
            r = _top("( " + e + " )", ("=",))
            return r[1]
        a, b = sides(names[0])
        cur = names[0]
        for n in names[1:]:
            x, y = sides(n)
            if x == b:
                cur = self.add("eqtrd", [cur, n], imp(ctx, f"{a} = {y}"))
                b = y
            elif y == b:
                cur = self.add("eqtr4d", [cur, n], imp(ctx, f"{a} = {x}"))
                b = x
            elif x == a:
                cur = self.add("eqtr3d", [cur, n], imp(ctx, f"{b} = {y}"))
                a, b = b, y
            else:
                raise ValueError(f"cannot chain {a} = {b} with {x} = {y}")
        return cur

    def comm(self, n):
        c, e = split_imp(self.F[n])
        x, y = _top("( " + e + " )", ("=",))[1]
        return self.add("eqcomd", [n], imp(c, f"{y} = {x}"))

    # closure in NN0 ---------------------------------------------------------
    def nn0(self, ctx, t):
        t = T_(t)
        e = R(t)
        n = self.get(ctx, f"{e} e. NN0")
        if n:
            return n
        if isinstance(t, str) and t in DIG:
            return self.put(ctx, f"{e} e. NN0", self.a1i(ctx, t in DIG and
                            self.add(DIG[t], [], f"{t} e. NN0")))
        if isinstance(t, str):
            raise ValueError(f"no NN0 fact for {e} in {ctx}")
        k = t[0]
        if k == "fv":
            F, A = t[1], t[2]
            one = {"NC1st": ("nc1stcl", "N"), "NC2nd": ("nc2ndcl", "N"),
                   "LCd": ("lcdcl", "A"), "LVar": ("lvarcl", "N"),
                   "LAbs": ("labscl", "A"), "LNum": ("lnumcl", "N")}
            if F in one:
                lab, v = one[F]
                return self.use(ctx, lab, [self.nn0(ctx, A)], **{v: R(A)})
            if F == "|_" and A[0] == "op" and A[2] == "/" and A[3] == "3":
                return self.use(ctx, "nn0fl3cl", [self.nn0(ctx, A[1])],
                                N=R(A[1]))
            if not isinstance(F, str) and F[0] == "fv" and F[1] == "LLift":
                return self.use(ctx, "lliftcl", [self.nn0(ctx, F[2]),
                                self.nn0(ctx, A)], T=R(F[2]), C=R(A))
            if isinstance(F, str) and F in HSFN:
                G = HSFN[F]
                return self.use(ctx, "covhistcl", [self.need(
                    ctx, f"{G} : NN0 --> NN0"), self.nn0(ctx, A)], F=G,
                    N=R(A))
            fm = self.get(ctx, f"{R(F)} : NN0 --> NN0")
            if fm:
                return self.use(ctx, "ffvelcdm", [fm, self.nn0(ctx, A)],
                                F=R(F), A="NN0", B="NN0", C=R(A))
            if not isinstance(F, str) and F[0] == "seq":
                return self.itercl(ctx, F, A)
        if k == "op":
            a, o, b = t[1], t[2], t[3]
            if o in ("+", "x."):
                ref = {"+": "nn0addcld", "x.": "nn0mulcld"}[o]
                return self.add(ref, [self.nn0(ctx, a), self.nn0(ctx, b)],
                                imp(ctx, f"{e} e. NN0"))
            if o == "NCPair":
                return self.use(ctx, "ncpaircl", [self.nn0(ctx, a),
                                self.nn0(ctx, b)], A=R(a), B=R(b))
            if o == "LApp":
                return self.use(ctx, "lappcl2", [self.nn0(ctx, a),
                                self.nn0(ctx, b)], A=R(a), B=R(b))
            if not isinstance(o, str) and o[0] == "fv" and o[1] == "LSub":
                return self.use(ctx, "lsubcl", [self.nn0(ctx, o[2]),
                                self.nn0(ctx, a), self.nn0(ctx, b)],
                                T=R(o[2]), K=R(a), U=R(b))
        if k == "if":
            return self.add("ifcld", [self.nn0(ctx, t[2]),
                            self.nn0(ctx, t[3])], imp(ctx, f"{e} e. NN0"))
        raise ValueError(f"no NN0 rule for {e}")

    def itercl(self, ctx, F, A):
        S = R(self.iterfn(F[1]))
        sm = self.get(ctx, f"{S} : NN0 --> NN0")
        if sm is None:
            sm = self.use(ctx, "primrecf", [self.fnpr(ctx, S)], F=S)
        lab = "pritercl" if F[1].startswith("( u e.") else "priterwzcl"
        return self.use(ctx, lab, [sm, self.nn0(ctx, F[2]), self.nn0(ctx, A)],
                        S=S, A=R(F[2]), K=R(A))

    # congruence -------------------------------------------------------------
    def cong(self, ctx, t, repl):
        """Returns (step, t') with step ` ( ctx -> t = t' ) ` , or
        (None, t) when nothing is replaced.  ` repl ` maps subterms to
        (step, replacement)."""
        if t in repl:
            return repl[t]
        if isinstance(t, str):
            return None, t
        k = t[0]
        if k == "fv":
            (a, F2), (b, A2) = self.cong(ctx, t[1], repl), \
                self.cong(ctx, t[2], repl)
            if a is None and b is None:
                return None, t
            new = ("fv", F2, A2)
            f = imp(ctx, f"{R(t)} = {R(new)}")
            if a is None:
                return self.add("fveq2d", [b], f), new
            if b is None:
                return self.add("fveq1d", [a], f), new
            return self.add("fveq12d", [a, b], f), new
        if k == "op":
            (a, A2), (o, O2), (b, B2) = [self.cong(ctx, x, repl)
                                         for x in t[1:]]
            if a is None and b is None and o is None:
                return None, t
            new = ("op", A2, O2, B2)
            f = imp(ctx, f"{R(t)} = {R(new)}")
            if o is not None:
                a = a or self.eq("eqidd", [], ctx, t[1], t[1])
                b = b or self.eq("eqidd", [], ctx, t[3], t[3])
                return self.add("oveq123d", [o, a, b], f), new
            if a is None:
                return self.add("oveq2d", [b], f), new
            if b is None:
                return self.add("oveq1d", [a], f), new
            return self.add("oveq12d", [a, b], f), new
        if k == "if":
            (c, C2) = self.wcong(ctx, t[1], repl)
            (a, A2), (b, B2) = self.cong(ctx, t[2], repl), \
                self.cong(ctx, t[3], repl)
            if a is None and b is None and c is None:
                return None, t
            new = ("if", C2, A2, B2)
            f = imp(ctx, f"{R(t)} = {R(new)}")
            if c is None:
                if a is None:
                    return self.add("ifeq2d", [b], f), new
                if b is None:
                    return self.add("ifeq1d", [a], f), new
                return self.add("ifeq12d", [a, b], f), new
            if a is None and b is None:
                return self.add("ifbid", [c], f), new
            a = a or self.eq("eqidd", [], ctx, t[2], t[2])
            b = b or self.eq("eqidd", [], ctx, t[3], t[3])
            return self.add("ifbieq12d", [c, a, b], f), new
        if k == "seq":
            a, A2 = self.cong(ctx, t[2], repl)
            if a is None:
                return None, t
            new = ("seq", t[1], A2)
            s1 = self.add("sneqd", [a], imp(ctx, f"{{ {R(t[2])} }} = "
                                            f"{{ {R(A2)} }}"))
            s2 = self.add("xpeq2d", [s1], imp(
                ctx, f"( NN0 X. {{ {R(t[2])} }} ) = ( NN0 X. {{ {R(A2)} }} )"))
            return self.add("seqeq3d", [s2], imp(ctx, f"{R(t)} = {R(new)}")), \
                new
        raise ValueError(t)

    def wcong(self, ctx, c, repl):
        if c[0] == "not":
            a, c2 = self.wcong(ctx, c[1], repl)
            if a is None:
                return None, c
            new = ("not", c2)
            return self.add("notbid", [a], imp(ctx, f"( {R(c)} <-> "
                                                    f"{R(new)} )")), new
        r, x, y = c[1], c[2], c[3]
        (a, X2), (b, Y2) = self.cong(ctx, x, repl), self.cong(ctx, y, repl)
        if a is None and b is None:
            return None, c
        new = ("rel", r, X2, Y2)
        f = imp(ctx, f"( {R(c)} <-> {R(new)} )")
        if r == "=":
            refs = ("eqeq1d", "eqeq2d", "eqeq12d")
        else:
            refs = ("breq1d", "breq2d", "breq12d")
        if b is None:
            return self.add(refs[0], [a], f), new
        if a is None:
            return self.add(refs[1], [b], f), new
        return self.add(refs[2], [a, b], f), new

    # primitive recursiveness -------------------------------------------------
    def mp(self, v, t):
        return f"( {v} e. NN0 |-> {R(t)} )"

    def prim(self, ctx, v, t):
        """Step ` ( ctx -> ( v e. NN0 |-> t ) e. PrimRec ) ` ."""
        t = T_(t)
        goal = f"{self.mp(v, t)} e. PrimRec"
        n = self.get(ctx, goal)
        if n:
            return n
        n = self._prim(ctx, v, t)
        return self.put(ctx, goal, n)

    def _prim(self, ctx, v, t):
        P = lambda x: self.prim(ctx, v, x)
        if t == v:
            return self.use(ctx, "primrecmptid", x=v)
        if v not in toks(t) and not (toks(t) & self.dep):
            return self.use(ctx, "primrecmptconst", [self.nn0(ctx, t)],
                            K=R(t), x=v)
        k = t[0]
        if k == "fv":
            F, A = t[1], t[2]
            if F == "NC1st":
                return self.use(ctx, "primrecmpt1st", [P(A)], x=v, A=R(A))
            if F == "NC2nd":
                return self.use(ctx, "primrecmpt2nd", [P(A)], x=v, A=R(A))
            if F == "|_" and A[0] == "op" and A[2] == "/" and A[3] == "3":
                return self.use(ctx, "primrecmptfl3", [P(A[1])], x=v,
                                A=R(A[1]))
            if not isinstance(F, str) and F[0] == "fv" and F[1] == "LLift":
                return self.use(ctx, "primrecmptllift", [P(F[2]), P(A)], x=v,
                                A=R(F[2]), C=R(A))
            if not isinstance(F, str) and F[0] == "seq":
                op = F[1]
                S = R(self.iterfn(op))
                return self.use(ctx, self.iterlemma(op),
                                [self.fnpr(ctx, S), P(F[2]), P(A)],
                                S=S, x=v, A=R(F[2]), K=R(A))
            if v not in toks(F):
                return self.use(ctx, "primrecmptco", [P(A), self.fnpr(ctx, F)],
                                x=v, A=R(A), F=R(F))
        if k == "op":
            a, o, b = t[1], t[2], t[3]
            if o == "+" and b == "1":
                return self.use(ctx, "primrecmptsuc", [P(a)], x=v, A=R(a))
            two = {"+": "primrecmptadd", "x.": "primrecmptmul",
                   "NCPair": "primrecmptpair", "LApp": "primrecmptlapp"}
            if o in two:
                return self.use(ctx, two[o], [P(a), P(b)], x=v, A=R(a),
                                B=R(b))
            if o == "mod" and b == "3":
                return self.use(ctx, "primrecmptmod3", [P(a)], x=v, A=R(a))
            if not isinstance(o, str) and o[0] == "fv" and o[1] == "LSub":
                return self.use(ctx, "primrecmptlsub", [P(o[2]), P(a), P(b)],
                                x=v, A=R(o[2]), K=R(a), U=R(b))
        if k == "if":
            c, a, b = t[1], t[2], t[3]
            if c[0] == "rel":
                r, x, y = c[1], c[2], c[3]
                n1p, n2p = ("fv", "NC1st", v), ("fv", "NC2nd", v)
                if (r == "<" and y == n1p and b == "0" and v == "p" and
                        a == ("op", n2p, "NCNth",
                              ("op", ("op", n1p, "-", "1"), "-", x))):
                    return self.use(ctx, "primreccovlook", [P(x)], J=R(x))
                if (r == "<_" and a == "0" and b == ("op", x, "-", y)):
                    return self.use(ctx, "primrecmptsub", [P(x), P(y)], x=v,
                                    A=R(x), B=R(y))
                ref = {"=": "primrecmptifeq", "<": "primrecmptiflt",
                       "<_": "primrecmptifle"}[r]
                return self.use(ctx, ref, [P(x), P(y), P(a), P(b)], x=v,
                                A=R(x), B=R(y), C=R(a), D=R(b))
        raise ValueError(f"no PrimRec rule for {R(t)}")

    def fnpr(self, ctx, F):
        F = R(F)
        n = self.get(ctx, f"{F} e. PrimRec")
        if n:
            return n
        if F in self.fns:
            return self.put(ctx, f"{F} e. PrimRec", self.a1i(ctx, self.fns[F]))
        if F in FNS:
            n = self.add(FNS[F], [], f"{F} e. PrimRec")
            return self.put(ctx, f"{F} e. PrimRec", self.a1i(ctx, n))
        raise ValueError(f"no PrimRec fact for {F}")

    def iterfn(self, op):
        m = re.fullmatch(r"\( (\w) e\. _V , (\w) e\. _V \|-> \( (.*) ` \1 \) \)",
                         op)
        if not m:
            raise ValueError("bad iteration " + op)
        return m.group(3)

    def iterlemma(self, op):
        return "primrecmptiter" if op.startswith("( u e.") else \
            "primrecmptiterwz"

    def steps_(self):
        return self.steps


HSFN = {"@HSF": "F", "@HSL": "LCd"}
# closed theorems ` F e. PrimRec ` for known functions
FNS = {"LVar": "primreclvar", "LAbs": "primreclabs", "LCd": "primreclcd",
       "LNum": "primreclnum"}


def done(pf, ctx, goal_step, concl):
    """Checks that the last step proves the conclusion."""
    if pf.F[goal_step] != norm(concl):
        raise ValueError(f"goal mismatch:\n {pf.F[goal_step]}\n {norm(concl)}")
    if pf.steps[-1][0] != goal_step:
        st = [s for s in pf.steps if s[0] == goal_step][0]
        pf.steps.append(("qed",) + tuple(st[1:]))
    return pf.steps


def PRM(v, e):
    return f"( {v} e. NN0 |-> {e} ) e. PrimRec"


# ===========================================================================
# Arithmetic helpers for primitive recursion.
# ===========================================================================
def modfl(label, text, base, f, g):
    """` ( x e. NN0 |-> f(A) ) ` is primitive recursive from the two-argument
    form ` base ` with second argument ` 2 ` ."""
    C0 = PRM("x", "A")
    pf = Pf()
    pf.dep = {"A"}
    pf.put(C0, C0, pf.add("id", [], imp(C0, C0)))
    X = "( ( A NCPair 2 ) e. NN0 /\\ n = ( A NCPair 2 ) )"
    x1 = pf.add("simpl", [], imp(X, "( A NCPair 2 ) e. NN0"))
    x2 = pf.lem("ncpairnn0b", A="A", B="2")
    x3 = pf.add("sylib", [x1, x2], imp(X, "( A e. NN0 /\\ 2 e. NN0 )"))
    x5 = pf.add("simpr", [], imp(X, "n = ( A NCPair 2 )"))
    x6 = pf.add("fveq2d", [x5], imp(X, "( NC1st ` n ) = "
                                    "( NC1st ` ( A NCPair 2 ) )"))
    x7 = pf.use(X, "nc1stpair", [x3], A="A", B="2")
    e1 = pf.trans(X, [x6, x7])
    y6 = pf.add("fveq2d", [x5], imp(X, "( NC2nd ` n ) = "
                                    "( NC2nd ` ( A NCPair 2 ) )"))
    y7 = pf.use(X, "nc2ndpair", [x3], A="A", B="2")
    e2 = pf.trans(X, [y6, y7])
    y8 = pf.add("oveq1d", [e2], imp(X, "( ( NC2nd ` n ) + 1 ) = ( 2 + 1 )"))
    y9 = pf.use(X, "2p1e3")
    e3 = pf.trans(X, [y8, y9])
    E = parse(base)
    h, E2 = pf.cong(X, E, {
        ("fv", "NC1st", "n"): (e1, "A"),
        ("op", ("fv", "NC2nd", "n"), "+", "1"): (e3, "3")})
    Cc = f("A")
    assert R(E2) == Cc, (R(E2), Cc)
    args = [pf.a1i(C0, pf.lem(g)), pf.prim(C0, "x", "( A NCPair 2 )")]
    q = pf.use(C0, "primrecmptsb1", args, hyps=[h], n="n", x="x",
               A="( A NCPair 2 )", C=Cc, E=base)
    concl = imp(C0, PRM("x", Cc))
    return T(label, text, concl, done(pf, C0, q, concl),
             dv=["$d n x $.", "$d n A $."])


primrecmptmod3 = modfl(
    "primrecmptmod3",
    "The remainder modulo 3 of a primitive recursive function given by a "
    "mapping is primitive recursive, by ~ primrecmod .",
    "( ( NC1st ` n ) mod ( ( NC2nd ` n ) + 1 ) )",
    lambda a: f"( {a} mod 3 )", "primrecmod")

primrecmptfl3 = modfl(
    "primrecmptfl3",
    "The integer third of a primitive recursive function given by a mapping "
    "is primitive recursive, by ~ primrecdiv .",
    "( |_ ` ( ( NC1st ` n ) / ( ( NC2nd ` n ) + 1 ) ) )",
    lambda a: f"( |_ ` ( {a} / 3 ) )", "primrecdiv")


def deffn(label, text, df, var, body):
    pf = Pf()
    c = "T."
    p = pf.prim(c, var, body)
    p2 = pf.add("mptru", [p], PRM(var, body))
    d = pf.lem(df)
    concl = f"{label_fn[label]} e. PrimRec"
    q = pf.add("eqeltri", [d, p2], concl)
    return T(label, text, concl, done(pf, c, q, concl))


label_fn = {"primreclvar": "LVar", "primreclabs": "LAbs"}
primreclvar = deffn(
    "primreclvar",
    "The coding ` LVar ` of variables of lambda terms is primitive "
    "recursive.", "df-lvar", "n", "( 3 x. n )")
primreclabs = deffn(
    "primreclabs",
    "The coding ` LAbs ` of abstractions of lambda terms is primitive "
    "recursive.", "df-labs", "x", "( ( 3 x. x ) + 2 )")


def _mptlapp():
    C0 = f"( {PRM('x', 'A')} /\\ {PRM('x', 'B')} )"
    pf = Pf()
    pf.dep = {"A", "B"}
    a = pf.add("simpl", [], imp(C0, PRM("x", "A")))
    b = pf.add("simpr", [], imp(C0, PRM("x", "B")))
    X = "n e. NN0"
    i1 = pf.add("id", [], imp(X, X))
    pf.put(X, X, i1)
    l1 = pf.use(X, "lappval", [pf.nn0(X, "( NC1st ` n )"),
                pf.nn0(X, "( NC2nd ` n )")], A="( NC1st ` n )",
                B="( NC2nd ` n )")
    l2 = pf.use(X, "ncpair1st2nd", [i1], N="n")
    t = parse("( ( 3 x. ( ( NC1st ` n ) NCPair ( NC2nd ` n ) ) ) + 1 )")
    l3, t2 = pf.cong(X, t, {t[1][3]: (l2, "n")})
    l4 = pf.trans(X, [l1, l3])
    M1 = "( n e. NN0 |-> ( ( NC1st ` n ) LApp ( NC2nd ` n ) ) )"
    M2 = "( n e. NN0 |-> ( ( 3 x. n ) + 1 ) )"
    l5 = pf.add("mpteq2ia", [l4], f"{M1} = {M2}")
    l6 = pf.prim(C0, "n", "( ( 3 x. n ) + 1 )")
    l7 = pf.add("eqeltrid", [l5, l6], imp(C0, f"{M1} e. PrimRec"))
    q = pf.use(C0, "primrecmptop", [l7, a, b], n="n", x="x", A="A", B="B",
               F="LApp")
    concl = imp(C0, PRM("x", "( A LApp B )"))
    return T("primrecmptlapp",
             "The application ` LApp ` of two primitive recursive functions "
             "given by mappings is primitive recursive.",
             concl, done(pf, C0, q, concl),
             dv=["$d n x $.", "$d n A $.", "$d n B $."])


primrecmptlapp = _mptlapp()


# more builder helpers ------------------------------------------------------
def _real(self, ctx, t):
    return self.add("nn0red", [self.nn0(ctx, t)], imp(ctx, f"{R(T_(t))} e. RR"))


def _cc(self, ctx, t):
    return self.add("nn0cnd", [self.nn0(ctx, t)], imp(ctx, f"{R(T_(t))} e. CC"))


def _inres(self, ctx, a, D, lt):
    """From ` ( ctx -> a < D ) ` the step ` ( ctx -> a e. ( 0 ..^ D ) ) ` ."""
    a, D = R(T_(a)), R(T_(D))
    z = self.add("nn0zd", [self.nn0(ctx, D)], imp(ctx, f"{D} e. ZZ"))
    x = self.add("3jca", [self.nn0(ctx, a), z, lt],
                 imp(ctx, f"( {a} e. NN0 /\\ {D} e. ZZ /\\ {a} < {D} )"))
    e = self.lem("elfzo0z", A=a, B=D)
    return self.add("sylibr", [x, e], imp(ctx, f"{a} e. ( 0 ..^ {D} )"))


def _fvres(self, ctx, Ff, D, a, lt):
    """` ( ctx -> ( ( Ff |` ( 0 ..^ D ) ) ` a ) = ( Ff ` a ) ) ` ."""
    m = self.inres(ctx, a, D, lt)
    return self.use(ctx, "fvres", [m], A=R(T_(a)), B=f"( 0 ..^ {R(T_(D))} )",
                    F=Ff)


def _lelt(self, ctx, a, b, c, h1, h2):
    """From ` a <_ b ` and ` b < c ` the step ` a < c ` ."""
    return self.add("lelttrd", [self.real(ctx, a), self.real(ctx, b),
                    self.real(ctx, c), h1, h2],
                    imp(ctx, f"{R(T_(a))} < {R(T_(c))}"))


Pf.real, Pf.cc, Pf.inres, Pf.fvres, Pf.lelt = _real, _cc, _inres, _fvres, \
    _lelt

Q3 = "( |_ ` ( T / 3 ) )"


def _cases(pf, C0, Tn, goal, case):
    """Case analysis by ~ nn0mod3cases ; ` case(ctx, i) ` proves the goal in
    the context with the ` i ` -th disjunct."""
    dj = pf.use(C0, "nn0mod3cases", [Tn], N="T")
    rs = []
    for i, d in enumerate([f"T = ( 3 x. {Q3} )", f"T = ( ( 3 x. {Q3} ) + 1 )",
                           f"T = ( ( 3 x. {Q3} ) + 2 )"]):
        c = pf.ext(C0, d)
        rs.append(case(c, i))
    return pf.add("mpjao3dan", rs + [dj], imp(C0, goal))


def _modis(pf, c, i):
    """In the context of the ` i ` -th case, ` ( T mod 3 ) = i ` ."""
    rhs = [f"( 3 x. {Q3} )", f"( ( 3 x. {Q3} ) + 1 )",
           f"( ( 3 x. {Q3} ) + 2 )"][i]
    m1 = pf.add("oveq1d", [pf.need(c, f"T = {rhs}")],
                imp(c, f"( T mod 3 ) = ( {rhs} mod 3 )"))
    m2 = pf.use(c, ["nn0mod3a", "nn0mod3b", "nn0mod3c"][i],
                [pf.nn0(c, Q3)], Q=Q3)
    return pf.trans(c, [m1, m2])


def _lcodefllt():
    C0 = "( T e. NN0 /\\ -. ( T mod 3 ) = 0 )"
    pf = Pf()
    Tn = pf.put(C0, "T e. NN0", pf.add("simpl", [], imp(C0, "T e. NN0")))
    pf.add("simpr", [], imp(C0, "-. ( T mod 3 ) = 0"))
    goal = f"{Q3} < T"

    def case(c, i):
        if i == 0:
            return pf.add("pm2.21dd", [_modis(pf, c, 0),
                          pf.need(c, "-. ( T mod 3 ) = 0")], imp(c, goal))
        l = pf.use(c, "lliftlemlt", [pf.nn0(c, Q3), pf.use(c, f"{i}nn")],
                   Q=Q3, R=str(i))
        return pf.add("breqtrrd", [l, pf.need(
            c, f"T = ( ( 3 x. {Q3} ) + {i} )")], imp(c, goal))

    q = _cases(pf, C0, Tn, goal, case)
    concl = imp(C0, goal)
    return T("lcodefllt",
             "The integer third of a term that is not a variable, see "
             "~ df-lvar , is smaller than the term.", concl,
             done(pf, C0, q, concl))


lcodefllt = _lcodefllt()


def _lcodemod2():
    C0 = "( T e. NN0 /\\ -. ( T mod 3 ) = 0 /\\ -. ( T mod 3 ) = 1 )"
    pf = Pf()
    Tn = pf.put(C0, "T e. NN0", pf.add("simp1", [], imp(C0, "T e. NN0")))
    pf.add("simp2", [], imp(C0, "-. ( T mod 3 ) = 0"))
    pf.add("simp3", [], imp(C0, "-. ( T mod 3 ) = 1"))
    goal = "( T mod 3 ) = 2"

    def case(c, i):
        m = _modis(pf, c, i)
        if i == 2:
            return m
        return pf.add("pm2.21dd", [m, pf.need(c, f"-. ( T mod 3 ) = {i}")],
                      imp(c, goal))

    q = _cases(pf, C0, Tn, goal, case)
    concl = imp(C0, goal)
    return T("lcodemod2",
             "A term that is neither a variable nor an application, see "
             "~ df-lvar and ~ df-lapp , has remainder 2 modulo 3.", concl,
             done(pf, C0, q, concl))


lcodemod2 = _lcodemod2()


def _lcodefllt2():
    C0 = "( T e. NN0 /\\ ( T mod 3 ) = 2 )"
    pf = Pf()
    Tn = pf.put(C0, "T e. NN0", pf.add("simpl", [], imp(C0, "T e. NN0")))
    m2 = pf.add("simpr", [], imp(C0, "( T mod 3 ) = 2"))
    a = pf.use(C0, "labsmod3", [Tn, m2], A="T")
    b = pf.use(C0, "labsval", [pf.nn0(C0, Q3)], A=Q3)
    e = pf.trans(C0, [a, b])
    X1 = f"( ( 3 x. {Q3} ) + 1 )"
    l = pf.use(C0, "lliftlemlt", [pf.nn0(C0, Q3), pf.use(C0, "1nn")], Q=Q3,
               R="1")
    lt = pf.add("ltadd1d", [pf.real(C0, Q3), pf.real(C0, X1),
                pf.real(C0, "1")], imp(C0, f"( {Q3} < {X1} <-> ( {Q3} + 1 ) "
                                       f"< ( {X1} + 1 ) )"))
    m = pf.add("mpbid", [l, lt], imp(C0, f"( {Q3} + 1 ) < ( {X1} + 1 )"))
    ar = pf.add("addassd", [pf.cc(C0, f"( 3 x. {Q3} )"), pf.cc(C0, "1"),
                pf.cc(C0, "1")], imp(C0, f"( {X1} + 1 ) = ( ( 3 x. {Q3} ) + "
                                     "( 1 + 1 ) )"))
    o = pf.add("oveq2d", [pf.use(C0, "1p1e2")], imp(
        C0, f"( ( 3 x. {Q3} ) + ( 1 + 1 ) ) = ( ( 3 x. {Q3} ) + 2 )"))
    ar2 = pf.trans(C0, [ar, o])
    m3 = pf.add("breqtrd", [m, ar2], imp(C0, f"( {Q3} + 1 ) < ( ( 3 x. {Q3} )"
                                         " + 2 )"))
    q = pf.add("breqtrrd", [m3, e], imp(C0, f"( {Q3} + 1 ) < T"))
    concl = imp(C0, f"( {Q3} + 1 ) < T")
    return T("lcodefllt2",
             "For an abstraction, see ~ df-labs , the successor of the "
             "integer third is smaller than the term.", concl,
             done(pf, C0, q, concl))


lcodefllt2 = _lcodefllt2()


def _ncpairltsuc1():
    C0 = "( ( C e. NN0 /\\ Q e. NN0 /\\ T e. NN0 ) /\\ ( Q + 1 ) < T )"
    pf = Pf()
    for i, v in enumerate("CQT"):
        pf.put(C0, f"{v} e. NN0", pf.add(f"simpl{i + 1}", [],
                                         imp(C0, f"{v} e. NN0")))
    h = pf.add("simpr", [], imp(C0, "( Q + 1 ) < T"))
    lt = pf.add("ltadd2d", [pf.real(C0, "( Q + 1 )"), pf.real(C0, "T"),
                pf.real(C0, "C")], imp(C0, "( ( Q + 1 ) < T <-> ( C + ( Q + 1 )"
                                       " ) < ( C + T ) )"))
    m = pf.add("mpbid", [h, lt], imp(C0, "( C + ( Q + 1 ) ) < ( C + T )"))
    a1 = pf.add("addassd", [pf.cc(C0, "C"), pf.cc(C0, "1"), pf.cc(C0, "Q")],
                imp(C0, "( ( C + 1 ) + Q ) = ( C + ( 1 + Q ) )"))
    a2 = pf.add("addcomd", [pf.cc(C0, "1"), pf.cc(C0, "Q")],
                imp(C0, "( 1 + Q ) = ( Q + 1 )"))
    a3 = pf.add("oveq2d", [a2], imp(C0, "( C + ( 1 + Q ) ) = "
                                    "( C + ( Q + 1 ) )"))
    a4 = pf.trans(C0, [a1, a3])
    m2 = pf.add("eqbrtrd", [a4, m], imp(C0, "( ( C + 1 ) + Q ) < ( C + T )"))
    q = pf.use(C0, "ncpairltsum", [pf.nn0(C0, "( C + 1 )"), pf.nn0(C0, "Q"),
               pf.nn0(C0, "C"), pf.nn0(C0, "T"), m2], A="( C + 1 )", B="Q",
               C="C", D="T")
    concl = imp(C0, "( ( C + 1 ) NCPair Q ) < ( C NCPair T )")
    return T("ncpairltsuc1",
             "Raising the first component by one and lowering the second by "
             "more than one gives a smaller pair, by ~ ncpairltsum .", concl,
             done(pf, C0, q, concl))


ncpairltsuc1 = _ncpairltsuc1()

HSF = ("seq 0 ( ( u e. _V , v e. _V |-> ( ( F ` ( v - 1 ) ) NCPair u ) ) , "
       "( _I |` NN0 ) )")
MAC["@HSF"] = HSF


def look(N, HH, J):
    """The guarded lookup of ~ covlook in the history ` HH ` before ` N ` ."""
    return ("if", ("rel", "<", J, N),
            ("op", HH, "NCNth", ("op", ("op", N, "-", "1"), "-", J)), "0")


def _covlookf():
    C0 = "( ( F : NN0 --> NN0 /\\ N e. NN0 /\\ J e. NN0 ) /\\ J < N )"
    pf = Pf()
    a = pf.add("simpl", [], imp(C0, "( F : NN0 --> NN0 /\\ N e. NN0 /\\ "
                                "J e. NN0 )"))
    b = pf.use(C0, "covlook", [a], F="F", N="N", J="J")
    c = pf.add("iftrued", [pf.add("simpr", [], imp(C0, "J < N"))],
               imp(C0, "if ( J < N , ( F ` J ) , 0 ) = ( F ` J )"))
    q = pf.trans(C0, [b, c])
    concl = imp(C0, f"{R(look('N', ('fv', '@HSF', 'N'), 'J'))} = ( F ` J )")
    return T("covlookf",
             "Lookup of an earlier value in the history ~ covhist0 , in the "
             "form used with ~ primreccov2 :  for ` J < N ` the guarded entry "
             "of ~ covlook is ` ( F `` J ) ` .", concl,
             done(pf, C0, q, concl), dv=["$d u v F $."])


covlookf = _covlookf()


# ===========================================================================
# Lifting.
# ===========================================================================
def body_ll(v):
    return f"( ( LLift ` ( NC2nd ` {v} ) ) ` ( NC1st ` {v} ) )"


LLF = f"( q e. NN0 |-> {body_ll('q')} )"
FHYP = ("f", f"F = {LLF}")


def fmap_thm(label, text, fdef, bodyq, dv=()):
    """` F : NN0 --> NN0 ` from ` F = ( q e. NN0 |-> body ) ` ."""
    pf = Pf(hyps=[("f", f"F = {fdef}")])
    X = "q e. NN0"
    pf.put(X, X, pf.add("id", [], imp(X, X)))
    c = pf.nn0(X, bodyq)
    r = pf.add("rgen", [c], f"A. q e. NN0 {R(T_(bodyq))} e. NN0")
    fm = pf.add("fmpt", ["f"], f"( A. q e. NN0 {R(T_(bodyq))} e. NN0 <-> "
                "F : NN0 --> NN0 )")
    q = pf.add("mpbi", [r, fm], "F : NN0 --> NN0")
    return T(label, text, "F : NN0 --> NN0", done(pf, "", q,
             "F : NN0 --> NN0"), hyps=[("f", f"F = {fdef}")], dv=dv)


llcovf = fmap_thm(
    "llcovf",
    "Lemma for ~ primrecllift :  lifting as a function of the pair of the "
    "cutoff and the term maps ` NN0 ` to ` NN0 ` .", LLF, body_ll("q"))


def _llcovval():
    pf = Pf(hyps=[FHYP])
    C0 = "( C e. NN0 /\\ A e. NN0 )"
    P = "( C NCPair A )"
    X = f"q = {P}"
    i = pf.add("id", [], imp(X, X))
    h, b2 = pf.cong(X, parse(body_ll("q")), {"q": (i, parse(P))})
    pn = pf.use(C0, "ncpaircl", [pf.add("simpl", [], imp(C0, "C e. NN0")),
                pf.add("simpr", [], imp(C0, "A e. NN0"))], A="C", B="A")
    pf.put(C0, "C e. NN0", pf.have[imp(C0, "C e. NN0")])
    pf.put(C0, "A e. NN0", pf.have[imp(C0, "A e. NN0")])
    vx = pf.a1i(C0, pf.add("fvex", [], f"{R(b2)} e. _V"))
    a = pf.add("fvmptd3", ["f", h, pn, vx], imp(C0, f"( F ` {P} ) = {R(b2)}"))
    s1 = pf.add("id", [], imp(C0, C0))
    e1 = pf.use(C0, "nc1stpair", [s1], A="C", B="A")
    e2 = pf.use(C0, "nc2ndpair", [s1], A="C", B="A")
    c, b3 = pf.cong(C0, b2, {("fv", "NC1st", parse(P)): (e1, "C"),
                             ("fv", "NC2nd", parse(P)): (e2, "A")})
    q = pf.trans(C0, [a, c])
    concl = imp(C0, f"( F ` {P} ) = ( ( LLift ` A ) ` C )")
    return T("llcovval",
             "Lemma for ~ primrecllift :  the value of lifting as a function "
             "of the pair of the cutoff and the term.", concl,
             done(pf, C0, q, concl), hyps=[FHYP],
             dv=["$d q A $.", "$d q C $."])


llcovval = _llcovval()


def ll_expr(N, HH):
    c, t = ("fv", "NC1st", N), ("fv", "NC2nd", N)
    q = ("fv", "|_", ("op", t, "/", "3"))
    L = lambda J: look(N, HH, J)
    return ("if", ("rel", "=", ("op", t, "mod", "3"), "0"),
            ("fv", "LVar", ("if", ("rel", "<", q, c), q, ("op", q, "+", "1"))),
            ("if", ("rel", "=", ("op", t, "mod", "3"), "1"),
             ("op", L(("op", c, "NCPair", ("fv", "NC1st", q))), "LApp",
              L(("op", c, "NCPair", ("fv", "NC2nd", q)))),
             ("fv", "LAbs", L(("op", ("op", c, "+", "1"), "NCPair", q)))))


FF = "F : NN0 --> NN0"
N1P, N2P = ("fv", "NC1st", "p"), ("fv", "NC2nd", "p")
HN = ("fv", "@HSF", "n")
PNH = f"p = ( n NCPair {R(HN)} )"


def cov_s(pf, ph, Bt, Ct):
    """The substitution hypothesis of ~ primreccov2 ."""
    S0 = f"( {PNH} /\\ ( {ph} /\\ n e. NN0 ) )"
    e0 = pf.add("simpl", [], imp(S0, PNH))
    pf.put(S0, ph, pf.add("simprl", [], imp(S0, ph)))
    pf.put(S0, "n e. NN0", pf.add("simprr", [], imp(S0, "n e. NN0")))
    pp = f"( n NCPair {R(HN)} )"
    ab = pf.add("jca", [pf.nn0(S0, "n"), pf.nn0(S0, HN)],
                imp(S0, f"( n e. NN0 /\\ {R(HN)} e. NN0 )"))
    a1 = pf.add("fveq2d", [e0], imp(S0, f"( NC1st ` p ) = ( NC1st ` {pp} )"))
    a2 = pf.use(S0, "nc1stpair", [ab], A="n", B=R(HN))
    b1 = pf.add("fveq2d", [e0], imp(S0, f"( NC2nd ` p ) = ( NC2nd ` {pp} )"))
    b2 = pf.use(S0, "nc2ndpair", [ab], A="n", B=R(HN))
    e1, e2 = pf.trans(S0, [a1, a2]), pf.trans(S0, [b1, b2])
    s, C2 = pf.cong(S0, Bt, {N1P: (e1, "n"), N2P: (e2, HN)})
    assert C2 == Ct, (R(C2), R(Ct))
    return s


def _llcov():
    pf = Pf(hyps=[FHYP])
    ph = FF
    fs = pf.add("llcovf", ["f"], FF)
    i = pf.add("id", [], imp(ph, ph))
    Bt, Ct = ll_expr(N1P, N2P), ll_expr("n", HN)
    g = pf.prim(ph, "p", Bt)
    s = cov_s(pf, ph, Bt, Ct)
    E0 = f"( {ph} /\\ n e. NN0 )"
    pf.put(E0, ph, pf.add("simpl", [], imp(E0, ph)))
    nn = pf.put(E0, "n e. NN0", pf.add("simpr", [], imp(E0, "n e. NN0")))
    c, t = ("fv", "NC1st", "n"), ("fv", "NC2nd", "n")
    X = "q = n"
    ix = pf.add("id", [], imp(X, X))
    h, b2 = pf.cong(X, parse(body_ll("q")), {"q": (ix, "n")})
    vx = pf.a1i(E0, pf.add("fvex", [], f"{R(b2)} e. _V"))
    v1 = pf.add("fvmptd3", ["f", h, nn, vx], imp(E0, f"( F ` n ) = {R(b2)}"))
    v2 = pf.use(E0, "lliftlemval", [pf.nn0(E0, t), pf.nn0(E0, c)], T=R(t),
                C=R(c))
    Xt = parse(split_imp(pf.F[v2])[1].split(" = ", 1)[1])
    # the cases
    q = ("fv", "|_", ("op", t, "/", "3"))
    c0, c1 = Xt[1], Xt[3][1]
    E1 = pf.ext(E0, R(("not", c0)))
    qlt = pf.use(E1, "lcodefllt", [pf.nn0(E1, t), pf.need(E1, R(("not", c0)))],
                 T=R(t))
    nct = pf.use(E0, "ncpair1st2nd", [nn], N="n")
    Lres = ("op", "LLift", "|`", ("op", "0", "..^", t))

    def lk(ctx, J, a, cut, jlt, alt):
        """` ( ( ( Lres ` a ) ` cut ) = look(J) ) ` ."""
        j1 = pf.add("breqtrd", [jlt, pf.need(ctx, split_imp(pf.F[nct])[1])],
                    imp(ctx, f"{R(J)} < n"))
        lf = pf.use(ctx, "covlookf", [pf.need(ctx, FF), pf.nn0(ctx, "n"),
                    pf.nn0(ctx, J), j1], F="F", N="n", J=R(J))
        lv = pf.use(ctx, "llcovval", [pf.nn0(ctx, cut), pf.nn0(ctx, a)],
                    hyps=["f"], C=R(cut), A=R(a))
        r = pf.fvres(ctx, "LLift", t, a, alt)
        r2 = pf.add("fveq1d", [r], imp(ctx, f"( ( {R(Lres)} ` {R(a)} ) ` "
                                       f"{R(cut)} ) = ( ( LLift ` {R(a)} ) ` "
                                       f"{R(cut)} )"))
        return pf.trans(ctx, [r2, lv, lf])

    E2 = pf.ext(E1, R(c1))
    repl = {}
    for a in [("fv", "NC1st", q), ("fv", "NC2nd", q)]:
        le = pf.use(E2, {"NC1st": "nc1stle", "NC2nd": "nc2ndle"}[a[1]],
                    [pf.nn0(E2, q)], N=R(q))
        alt = pf.lelt(E2, a, q, t, le, pf.need(E2, R(("rel", "<", q, t))))
        J = ("op", c, "NCPair", a)
        jl = pf.mpd(alt, pf.use(E2, "ncpairlt2", [pf.nn0(E2, c), pf.nn0(E2, a),
                    pf.nn0(E2, t)], A=R(c), B=R(a), C=R(t)))
        repl[("fv", ("fv", Lres, a), c)] = (lk(E2, J, a, c, jl, alt),
                                             look("n", HN, J))
    x1, y1 = pf.cong(E2, Xt[3][2], repl)
    E3 = pf.ext(E1, R(("not", c1)))
    m2 = pf.use(E3, "lcodemod2", [pf.nn0(E3, t), pf.need(E3, R(("not", c0))),
                pf.need(E3, R(("not", c1)))], T=R(t))
    q1 = pf.use(E3, "lcodefllt2", [pf.nn0(E3, t), m2], T=R(t))
    c1t = ("op", c, "+", "1")
    J = ("op", c1t, "NCPair", q)
    jl = pf.use(E3, "ncpairltsuc1", [pf.nn0(E3, c), pf.nn0(E3, q),
                pf.nn0(E3, t), q1], C=R(c), Q=R(q), T=R(t))
    rp = {("fv", ("fv", Lres, q), c1t): (
        lk(E3, J, q, c1t, jl, pf.need(E3, R(("rel", "<", q, t)))),
        look("n", HN, J))}
    x2, y2 = pf.cong(E3, Xt[3][3], rp)
    inner = pf.add("ifeq12da", [x1, x2], imp(E1, f"{R(Xt[3])} = "
                                         f"{R(('if', c1, y1, y2))}"))
    outer = pf.add("ifeq2da", [inner], imp(E0, f"{R(Xt)} = {R(Ct)}"))
    e = pf.trans(E0, [v1, v2, outer])
    r = pf.add("primreccov2", [i, g, s, e], imp(ph, "F e. PrimRec"))
    qd = pf.add("ax-mp", [fs, r], "F e. PrimRec")
    return T("llcov",
             "Lemma for ~ primrecllift :  lifting, as a function of the pair "
             "of the cutoff and the term, is primitive recursive, by "
             "course-of-values recursion ~ primreccov2 on the unfolded form "
             "~ lliftlemval .  The recursive calls are at smaller pairs, by "
             "~ ncpairlt2 and ~ ncpairltsuc1 .", "F e. PrimRec",
             done(pf, "", qd, "F e. PrimRec"), hyps=[FHYP],
             dv=["$d n p u v F $.", "$d n p q u v $."])


llcov = _llcov()


def cbvbody(pf, x, y, body_fn):
    """` ( x e. NN0 |-> body(x) ) = ( y e. NN0 |-> body(y) ) ` ."""
    X = f"{x} = {y}"
    i = pf.add("id", [], imp(X, X))
    h, _ = pf.cong(X, parse(body_fn(x)), {x: (i, y)})
    return pf.add("cbvmptv", [h], f"( {x} e. NN0 |-> {body_fn(x)} ) = "
                  f"( {y} e. NN0 |-> {body_fn(y)} )")


def _primrecllift():
    pf = Pf()
    a = pf.add("eqid", [], f"{LLF} = {LLF}")
    b = pf.add("llcov", [a], f"{LLF} e. PrimRec")
    c = cbvbody(pf, "q", "p", body_ll)
    concl = PRM("p", body_ll("p"))
    q = pf.add("eqeltrri", [c, b], concl)
    return T("primrecllift",
             "Lifting of lambda terms is primitive recursive, as a function "
             "of the pair of the cutoff and the term.", concl,
             done(pf, "", q, concl), dv=["$d p q $."])


primrecllift = _primrecllift()


def _primrecmptllift():
    C0 = f"( {PRM('x', 'A')} /\\ {PRM('x', 'C')} )"
    pf = Pf()
    pf.dep = {"A", "C"}
    pf.put(C0, PRM("x", "A"), pf.add("simpl", [], imp(C0, PRM("x", "A"))))
    pf.put(C0, PRM("x", "C"), pf.add("simpr", [], imp(C0, PRM("x", "C"))))
    a = pf.lem("primrecllift")
    c = cbvbody(pf, "p", "n", body_ll)
    em = pf.add("eqeltrri", [c, a], PRM("n", body_ll("n")))
    X = "( ( C e. NN0 /\\ A e. NN0 ) /\\ n = ( C NCPair A ) )"
    s1 = pf.add("simpl", [], imp(X, "( C e. NN0 /\\ A e. NN0 )"))
    s2 = pf.add("simpr", [], imp(X, "n = ( C NCPair A )"))
    a1 = pf.add("fveq2d", [s2], imp(X, "( NC1st ` n ) = "
                                    "( NC1st ` ( C NCPair A ) )"))
    a2 = pf.use(X, "nc1stpair", [s1], A="C", B="A")
    b1 = pf.add("fveq2d", [s2], imp(X, "( NC2nd ` n ) = "
                                    "( NC2nd ` ( C NCPair A ) )"))
    b2 = pf.use(X, "nc2ndpair", [s1], A="C", B="A")
    h, _ = pf.cong(X, parse(body_ll("n")), {
        ("fv", "NC1st", "n"): (pf.trans(X, [a1, a2]), "C"),
        ("fv", "NC2nd", "n"): (pf.trans(X, [b1, b2]), "A")})
    q = pf.use(C0, "primrecmptsb2", [pf.a1i(C0, em), pf.prim(C0, "x", "C"),
               pf.prim(C0, "x", "A")], hyps=[h], n="n", x="x", A="C", B="A",
               E=body_ll("n"), C="( ( LLift ` A ) ` C )")
    concl = imp(C0, PRM("x", "( ( LLift ` A ) ` C )"))
    return T("primrecmptllift",
             "Substitution form of ~ primrecllift :  lifting a primitive "
             "recursive term at a primitive recursive cutoff is primitive "
             "recursive.", concl, done(pf, C0, q, concl),
             dv=["$d n p $.", "$d n x $.", "$d n A $.", "$d n C $."])


primrecmptllift = _primrecmptllift()

LL0 = "( m e. NN0 |-> ( ( LLift ` m ) ` 0 ) )"


def _primrecllift0():
    pf = Pf()
    p = pf.prim("T.", "m", "( ( LLift ` m ) ` 0 )")
    q = pf.add("mptru", [p], f"{LL0} e. PrimRec")
    return T("primrecllift0",
             "Lifting at cutoff ` 0 ` is primitive recursive.",
             f"{LL0} e. PrimRec", done(pf, "", q, f"{LL0} e. PrimRec"))


primrecllift0 = _primrecllift0()


# ===========================================================================
# Iteration with other bound variables.
# ===========================================================================
def OPU(S):
    return f"( u e. _V , v e. _V |-> ( {S} ` u ) )"


def OPW(S):
    return f"( w e. _V , z e. _V |-> ( {S} ` w ) )"


def SEQ(op, A):
    return f"seq 0 ( {op} , ( NN0 X. {{ {A} }} ) )"


DUVWZ = ["$d u v w z $.", "$d u v w z S $."]


def _itercbvwz():
    pf = Pf()
    a = pf.lem("fveq2", A="w", B="u", F="S")
    b = pf.add("eqidd", [], "( z = v -> ( S ` u ) = ( S ` u ) )")
    c = pf.add("cbvmpov", [a, b], f"{OPW('S')} = {OPU('S')}")
    d = pf.lem("seqeq2", **{".+": OPW("S"), "Q": OPU("S"), "M": "0",
                            "F": "( NN0 X. { A } )"})
    concl = f"{SEQ(OPW('S'), 'A')} = {SEQ(OPU('S'), 'A')}"
    q = pf.add("ax-mp", [c, d], concl)
    return T("itercbvwz",
             "The iterates of ` S ` , see ~ priterval0 , written with other "
             "bound variables.", concl, done(pf, "", q, concl), dv=DUVWZ)


itercbvwz = _itercbvwz()


def _primrecmptiterwz():
    C0 = f"( S e. PrimRec /\\ {PRM('x', 'A')} /\\ {PRM('x', 'K')} )"
    pf = Pf()
    a = pf.add("primrecmptiter", [], imp(C0, PRM(
        "x", f"( {SEQ(OPU('S'), 'A')} ` K )")))
    b = pf.lem("itercbvwz", S="S", A="A")
    c = pf.add("fveq1i", [b], f"( {SEQ(OPW('S'), 'A')} ` K ) = "
               f"( {SEQ(OPU('S'), 'A')} ` K )")
    d = pf.add("mpteq2i", [c], f"( x e. NN0 |-> ( {SEQ(OPW('S'), 'A')} ` K ) )"
               f" = ( x e. NN0 |-> ( {SEQ(OPU('S'), 'A')} ` K ) )")
    concl = imp(C0, PRM("x", f"( {SEQ(OPW('S'), 'A')} ` K )"))
    q = pf.add("eqeltrid", [d, a], concl)
    return T("primrecmptiterwz",
             "Version of ~ primrecmptiter with other bound variables.",
             concl, done(pf, C0, q, concl),
             dv=DUVWZ + ["$d u v w x z $.", "$d n u v w x z $.",
                         "$d n S $.", "$d n A $.", "$d n K $.", "$d x S $."])


primrecmptiterwz = _primrecmptiterwz()


def _priterwz():
    out = []
    SW, SU = SEQ(OPW("S"), "A"), SEQ(OPU("S"), "A")
    pf = Pf()
    b = pf.lem("itercbvwz", S="S", A="A")
    c = pf.add("fveq1i", [b], f"( {SW} ` 0 ) = ( {SU} ` 0 )")
    a = pf.lem("priterval0", S="S", A="A", V="V")
    concl = f"( A e. V -> ( {SW} ` 0 ) = A )"
    q = pf.add("eqtrid", [c, a], concl)
    out.append(T("priterwz0", "Version of ~ priterval0 with other bound "
                 "variables.", concl, done(pf, "", q, concl), dv=DUVWZ))
    pf = Pf()
    b = pf.lem("itercbvwz", S="S", A="A")
    c1 = pf.add("fveq1i", [b], f"( {SW} ` ( K + 1 ) ) = ( {SU} ` ( K + 1 ) )")
    c0 = pf.add("fveq1i", [b], f"( {SW} ` K ) = ( {SU} ` K )")
    c2 = pf.add("fveq2i", [c0], f"( S ` ( {SW} ` K ) ) = "
                f"( S ` ( {SU} ` K ) )")
    a = pf.lem("pritervalsuc", S="S", A="A", K="K")
    concl = f"( K e. NN0 -> ( {SW} ` ( K + 1 ) ) = ( S ` ( {SW} ` K ) ) )"
    q = pf.add("3eqtr4g", [a, c1, c2], concl)
    out.append(T("priterwzsuc", "Version of ~ pritervalsuc with other bound "
                 "variables.", concl, done(pf, "", q, concl), dv=DUVWZ))
    pf = Pf()
    b = pf.lem("itercbvwz", S="S", A="A")
    c0 = pf.add("fveq1i", [b], f"( {SW} ` K ) = ( {SU} ` K )")
    a = pf.lem("pritercl", S="S", A="A", K="K")
    C0 = "( S : NN0 --> NN0 /\\ A e. NN0 /\\ K e. NN0 )"
    concl = imp(C0, f"( {SW} ` K ) e. NN0")
    q = pf.add("eqeltrid", [c0, a], concl)
    out.append(T("priterwzcl", "Version of ~ pritercl with other bound "
                 "variables.", concl, done(pf, "", q, concl), dv=DUVWZ))
    return out


priterwz = _priterwz()


def _ll0val():
    pf = Pf()
    X = "m = y"
    i = pf.add("id", [], imp(X, X))
    h0, _ = pf.cong(X, parse("( ( LLift ` m ) ` 0 )"), {"m": (i, "y")})
    LY = "( y e. NN0 |-> ( ( LLift ` y ) ` 0 ) )"
    c = pf.add("cbvmptv", [h0], f"{LL0} = {LY}")
    X = "y = A"
    i = pf.add("id", [], imp(X, X))
    h, _ = pf.cong(X, parse("( ( LLift ` y ) ` 0 )"), {"y": (i, "A")})
    v = pf.add("fvex", [], "( ( LLift ` A ) ` 0 ) e. _V")
    concl = f"( A e. NN0 -> ( {LL0} ` A ) = ( ( LLift ` A ) ` 0 ) )"
    q = pf.add("fvmpt", [h, c, v], concl)
    return T("ll0val", "Value of lifting at cutoff ` 0 ` as a mapping, see "
             "~ primrecllift0 .", concl, done(pf, "", q, concl),
             dv=["$d y A $.", "$d m y $."])


ll0val = _ll0val()
MAC["@L0"] = LL0
FNS[LL0] = "primrecllift0"


# ===========================================================================
# Substitution.
# ===========================================================================
OPL0 = "( w e. _V , z e. _V |-> ( @L0 ` w ) )"


def IT(A):
    return ("seq", OPL0, A)


def ls_body(Q):
    P, Rr = ("fv", "NC1st", Q), ("fv", "NC2nd", Q)
    return ("op", ("op", ("fv", "NC2nd", P), "+", ("fv", "NC1st", Rr)),
            ("fv", "LSub", ("fv", "NC2nd", Rr)),
            ("fv", IT(("fv", "NC1st", P)), ("fv", "NC1st", Rr)))


GDEF = f"( q e. NN0 |-> {R(ls_body('q'))} )"
MAC["@G"] = GDEF
GHYP = ("g", f"F = {GDEF}")


lscovf = fmap_thm(
    "lscovf",
    "Lemma for ~ primrecmptlsub :  the auxiliary substitution function "
    "maps ` NN0 ` to ` NN0 ` .", GDEF, ls_body("q"), dv=["$d m q w z $."])


def pairsimp(pf, ctx, t, pairs):
    """Rewrites ` ( NC1st ` ( a NCPair b ) ) ` to ` a ` and likewise for
    ` NC2nd ` , for the listed pairs (outermost first)."""
    steps = []
    for a, b in pairs:
        pr = ("op", a, "NCPair", b)
        ab = pf.add("jca", [pf.nn0(ctx, a), pf.nn0(ctx, b)],
                    imp(ctx, f"( {R(a)} e. NN0 /\\ {R(b)} e. NN0 )"))
        e1 = pf.use(ctx, "nc1stpair", [ab], A=R(a), B=R(b))
        e2 = pf.use(ctx, "nc2ndpair", [ab], A=R(a), B=R(b))
        s, t = pf.cong(ctx, t, {("fv", "NC1st", pr): (e1, a),
                                ("fv", "NC2nd", pr): (e2, b)})
        if s:
            steps.append(s)
    return steps, t


def _lscovval():
    pf = Pf(hyps=[GHYP])
    C0 = "( P e. NN0 /\\ J e. NN0 /\\ A e. NN0 )"
    for i, v in enumerate("PJA"):
        pf.put(C0, f"{v} e. NN0", pf.add(f"simp{i + 1}", [],
                                         imp(C0, f"{v} e. NN0")))
    Z = ("op", "P", "NCPair", ("op", "J", "NCPair", "A"))
    X = f"q = {R(Z)}"
    i = pf.add("id", [], imp(X, X))
    h, b2 = pf.cong(X, ls_body("q"), {"q": (i, Z)})
    vx = pf.a1i(C0, pf.add("ovex", [], f"{R(b2)} e. _V"))
    a = pf.add("fvmptd3", ["g", h, pf.nn0(C0, Z), vx],
               imp(C0, f"( F ` {R(Z)} ) = {R(b2)}"))
    st, b3 = pairsimp(pf, C0, b2, [("P", Z[3]), ("J", "A")])
    q = pf.trans(C0, [a] + st)
    concl = imp(C0, f"( F ` {R(Z)} ) = {R(b3)}")
    return T("lscovval",
             "Lemma for ~ primrecmptlsub :  the value of the auxiliary "
             "substitution function, which substitutes the ` J ` -fold lift "
             "of ` ( NC1st `` P ) ` for the index ` ( ( NC2nd `` P ) + J ) ` "
             "in ` A ` .", concl, done(pf, C0, q, concl), hyps=[GHYP],
             dv=["$d q A $.", "$d q J $.", "$d q P $.", "$d m q w z $."])


lscovval = _lscovval()


def ls_parts(N):
    P, Rr = ("fv", "NC1st", N), ("fv", "NC2nd", N)
    uu, k = ("fv", "NC1st", P), ("fv", "NC2nd", P)
    j, t = ("fv", "NC1st", Rr), ("fv", "NC2nd", Rr)
    K = ("op", k, "+", j)
    U = ("fv", IT(uu), j)
    q = ("fv", "|_", ("op", t, "/", "3"))
    return P, Rr, uu, k, j, t, K, U, q


def ls_expr(N, HH):
    P, Rr, uu, k, j, t, K, U, q = ls_parts(N)
    L = lambda J: look(N, HH, J)
    TS = ("if", ("rel", "<_", q, "1"), "0", ("op", q, "-", "1"))
    return ("if", ("rel", "=", ("op", t, "mod", "3"), "0"),
            ("if", ("rel", "<", q, K), t,
             ("if", ("rel", "=", q, K), U, ("fv", "LVar", TS))),
            ("if", ("rel", "=", ("op", t, "mod", "3"), "1"),
             ("op", L(("op", P, "NCPair", ("op", j, "NCPair",
                                            ("fv", "NC1st", q)))), "LApp",
              L(("op", P, "NCPair", ("op", j, "NCPair",
                                     ("fv", "NC2nd", q))))),
             ("fv", "LAbs", L(("op", P, "NCPair",
                               ("op", ("op", j, "+", "1"), "NCPair", q))))))


def _lscov():
    pf = Pf(hyps=[GHYP])
    ph = FF
    fs = pf.add("lscovf", ["g"], FF)
    i = pf.add("id", [], imp(ph, ph))
    Bt, Ct = ls_expr(N1P, N2P), ls_expr("n", HN)
    g = pf.prim(ph, "p", Bt)
    s = cov_s(pf, ph, Bt, Ct)
    E0 = f"( {ph} /\\ n e. NN0 )"
    pf.put(E0, ph, pf.add("simpl", [], imp(E0, ph)))
    nn = pf.put(E0, "n e. NN0", pf.add("simpr", [], imp(E0, "n e. NN0")))
    P, Rr, uu, k, j, t, K, U, q = ls_parts("n")
    X = "q = n"
    ix = pf.add("id", [], imp(X, X))
    h, b2 = pf.cong(X, ls_body("q"), {"q": (ix, "n")})
    vx = pf.a1i(E0, pf.add("ovex", [], f"{R(b2)} e. _V"))
    v1 = pf.add("fvmptd3", ["g", h, nn, vx], imp(E0, f"( F ` n ) = {R(b2)}"))
    v2 = pf.use(E0, "lsublemval", [pf.nn0(E0, t), pf.nn0(E0, K),
                pf.nn0(E0, U)], T=R(t), K=R(K), U=R(U))
    Xt = parse(split_imp(pf.F[v2])[1].split(" = ", 1)[1])
    c0, X0, Xin = Xt[1], Xt[2], Xt[3]
    c1 = Xin[1]
    # variables
    E1a = pf.ext(E0, R(c0))
    Ea = pf.ext(E1a, R(("not", ("rel", "<", q, K))))
    Eb = pf.ext(Ea, R(("not", ("rel", "=", q, K))))
    le = pf.mpd(pf.need(Eb, R(("not", ("rel", "<", q, K)))), pf.add(
        "biimprd", [pf.use(Eb, "lenlt", [pf.real(Eb, K), pf.real(Eb, q)],
                           A=R(K), B=R(q))],
        imp(Eb, f"( -. {R(q)} < {R(K)} -> {R(K)} <_ {R(q)} )")))
    ne = pf.add("neqned", [pf.need(Eb, R(("not", ("rel", "=", q, K))))],
                imp(Eb, f"{R(q)} =/= {R(K)}"))
    lt = pf.mpd(pf.add("jca", [le, ne], imp(
        Eb, f"( {R(K)} <_ {R(q)} /\\ {R(q)} =/= {R(K)} )")), pf.add(
        "biimprd", [pf.use(Eb, "ltlen", [pf.real(Eb, K), pf.real(Eb, q)],
                           A=R(K), B=R(q))],
        imp(Eb, f"( ( {R(K)} <_ {R(q)} /\\ {R(q)} =/= {R(K)} ) -> "
            f"{R(K)} < {R(q)} )")))
    z0 = pf.use(Eb, "nn0ge0", [pf.nn0(Eb, K)], N=R(K))
    zq = pf.lelt(Eb, "0", K, q, z0, lt)
    qn = pf.add("sylibr", [pf.add("jca", [pf.nn0(Eb, q), zq], imp(
        Eb, f"( {R(q)} e. NN0 /\\ 0 < {R(q)} )")), pf.lem("elnnnn0b",
                                                         N=R(q))],
        imp(Eb, f"{R(q)} e. NN"))
    o1 = pf.use(Eb, "nnge1", [qn], A=R(q))
    cs = pf.use(Eb, "covlemsub", [pf.nn0(Eb, q), pf.nn0(Eb, "1"), o1],
                A=R(q), B="1")
    TS = ("if", ("rel", "<_", q, "1"), "0", ("op", q, "-", "1"))
    fq = pf.comm(pf.add("fveq2d", [cs], imp(Eb, f"( LVar ` {R(TS)} ) = "
                                            f"( LVar ` ( {R(q)} - 1 ) )")))
    Y0 = Ct[2]
    i1 = pf.add("ifeq2da", [fq], imp(Ea, f"{R(X0[3])} = {R(Y0[3])}"))
    i2 = pf.add("ifeq2da", [i1], imp(E1a, f"{R(X0)} = {R(Y0)}"))
    # not a variable
    E1 = pf.ext(E0, R(("not", c0)))
    qlt = pf.use(E1, "lcodefllt", [pf.nn0(E1, t), pf.need(E1, R(("not", c0)))],
                 T=R(t))
    jt = ("op", j, "NCPair", t)
    r1 = pf.use(E0, "ncpair1st2nd", [pf.nn0(E0, Rr)], N=R(Rr))
    r2 = pf.add("oveq2d", [r1], imp(E0, f"( {R(P)} NCPair {R(jt)} ) = "
                                    f"( {R(P)} NCPair {R(Rr)} )"))
    r3 = pf.use(E0, "ncpair1st2nd", [nn], N="n")
    pn = pf.trans(E0, [r2, r3])
    pnf = split_imp(pf.F[pn])[1]
    Lres = ("op", "LSub", "|`", ("op", "0", "..^", t))

    def lk(ctx, ja, ia, a):
        """From ` ja : ( ia NCPair a ) < ( j NCPair t ) ` the lookup."""
        J = ("op", P, "NCPair", ("op", ia, "NCPair", a))
        jl = pf.mpd(ja, pf.use(ctx, "ncpairlt2", [pf.nn0(ctx, P),
                    pf.nn0(ctx, J[3]), pf.nn0(ctx, jt)], A=R(P), B=R(J[3]),
                    C=R(jt)))
        j1 = pf.add("breqtrd", [jl, pf.need(ctx, pnf)], imp(ctx, f"{R(J)} < n"))
        lf = pf.use(ctx, "covlookf", [pf.need(ctx, FF), pf.nn0(ctx, "n"),
                    pf.nn0(ctx, J), j1], F="F", N="n", J=R(J))
        lv = pf.use(ctx, "lscovval", [pf.nn0(ctx, P), pf.nn0(ctx, ia),
                    pf.nn0(ctx, a)], hyps=["g"], P=R(P), J=R(ia), A=R(a))
        return J, lf, lv

    E2 = pf.ext(E1, R(c1))
    repl = {}
    for a in [("fv", "NC1st", q), ("fv", "NC2nd", q)]:
        le = pf.use(E2, {"NC1st": "nc1stle", "NC2nd": "nc2ndle"}[a[1]],
                    [pf.nn0(E2, q)], N=R(q))
        alt = pf.lelt(E2, a, q, t, le, pf.need(E2, R(("rel", "<", q, t))))
        ja = pf.mpd(alt, pf.use(E2, "ncpairlt2", [pf.nn0(E2, j),
                    pf.nn0(E2, a), pf.nn0(E2, t)], A=R(j), B=R(a), C=R(t)))
        J, lf, lv = lk(E2, ja, j, a)
        fr = pf.fvres(E2, "LSub", t, a, alt)
        W = ("op", K, ("fv", Lres, a), U)
        cw, _ = pf.cong(E2, W, {("fv", Lres, a): (fr, ("fv", "LSub", a))})
        repl[W] = (pf.trans(E2, [cw, lv, lf]), look("n", HN, J))
    x1, y1 = pf.cong(E2, Xin[2], repl)
    E3 = pf.ext(E1, R(("not", c1)))
    m2 = pf.use(E3, "lcodemod2", [pf.nn0(E3, t), pf.need(E3, R(("not", c0))),
                pf.need(E3, R(("not", c1)))], T=R(t))
    q1 = pf.use(E3, "lcodefllt2", [pf.nn0(E3, t), m2], T=R(t))
    j1t = ("op", j, "+", "1")
    ja = pf.use(E3, "ncpairltsuc1", [pf.nn0(E3, j), pf.nn0(E3, q),
                pf.nn0(E3, t), q1], C=R(j), Q=R(q), T=R(t))
    J, lf, lv = lk(E3, ja, j1t, q)
    ad = pf.add("addassd", [pf.cc(E3, k), pf.cc(E3, j), pf.cc(E3, "1")],
                imp(E3, f"( {R(K)} + 1 ) = ( {R(k)} + {R(j1t)} )"))
    fr = pf.fvres(E3, "LSub", t, q, pf.need(E3, R(("rel", "<", q, t))))
    it = pf.use(E3, "priterwzsuc", [pf.nn0(E3, j)], S=LL0, A=R(uu), K=R(j))
    l0 = pf.use(E3, "ll0val", [pf.nn0(E3, U)], A=R(U))
    itq = pf.comm(pf.trans(E3, [it, l0]))
    LU = ("fv", ("fv", "LLift", U), "0")
    W = ("op", ("op", K, "+", "1"), ("fv", Lres, q), LU)
    cw, _ = pf.cong(E3, W, {
        ("op", K, "+", "1"): (ad, ("op", k, "+", j1t)),
        ("fv", Lres, q): (fr, ("fv", "LSub", q)),
        LU: (itq, ("fv", IT(uu), j1t))})
    x2, y2 = pf.cong(E3, Xin[3], {W: (pf.trans(E3, [cw, lv, lf]),
                                      look("n", HN, J))})
    inner = pf.add("ifeq12da", [x1, x2], imp(E1, f"{R(Xin)} = "
                                         f"{R(('if', c1, y1, y2))}"))
    outer = pf.add("ifeq12da", [i2, inner], imp(E0, f"{R(Xt)} = {R(Ct)}"))
    e = pf.trans(E0, [v1, v2, outer])
    r = pf.add("primreccov2", [i, g, s, e], imp(ph, "F e. PrimRec"))
    qd = pf.add("ax-mp", [fs, r], "F e. PrimRec")
    return T("lscov",
             "Lemma for ~ primrecmptlsub :  the auxiliary substitution "
             "function of ~ lscovval is primitive recursive, by "
             "course-of-values recursion ~ primreccov2 on the unfolded form "
             "~ lsublemval .  Under an abstraction the number of lifts grows "
             "by one, see ~ priterwzsuc .", "F e. PrimRec",
             done(pf, "", qd, "F e. PrimRec"), hyps=[GHYP],
             dv=["$d n p u v F $.", "$d m n p q u v w z $."])


lscov = _lscov()


def mptnn0(pf, C0, i, n, Atxt, x="x"):
    """From the ` i ` -th of ` n ` conjuncts ` ( x e. NN0 |-> A ) e. PrimRec `
    of ` C0 ` , the step ` ( ( C0 /\\ x e. NN0 ) -> A e. NN0 ) ` ."""
    M = f"( {x} e. NN0 |-> {Atxt} )"
    ref = f"simp{i + 1}" if n == 3 else ("simpl" if i == 0 else "simpr")
    h1 = pf.add(ref, [], imp(C0, f"{M} e. PrimRec")) if n > 1 else \
        pf.add("id", [], imp(C0, C0))
    h2 = pf.use(C0, "primrecf", [h1], F=M)
    h3 = pf.add("fmpt", [pf.add("eqid", [], f"{M} = {M}")],
                f"( A. {x} e. NN0 {Atxt} e. NN0 <-> {M} : NN0 --> NN0 )")
    h4 = pf.add("sylibr", [h2, h3], imp(C0, f"A. {x} e. NN0 {Atxt} e. NN0"))
    return pf.add("r19.21bi", [h4], imp(f"( {C0} /\\ {x} e. NN0 )",
                                        f"{Atxt} e. NN0"))


def nfctx(pf, x, maps):
    """` F/ x ` of the conjunction of ` ( x e. NN0 |-> A ) e. PrimRec ` ."""
    ns = []
    for A in maps:
        M = f"( {x} e. NN0 |-> {A} )"
        a = pf.add("nfmpt1", [], f"F/_ {x} {M}")
        ns.append(pf.add("nfel1", [a], f"F/ {x} {M} e. PrimRec"))
    if len(ns) == 1:
        return ns[0]
    body = f" /\\ ".join(f"( {x} e. NN0 |-> {A} ) e. PrimRec" for A in maps)
    return pf.add({2: "nfan", 3: "nf3an"}[len(ns)], ns, f"F/ {x} ( {body} )")


def _primrecmptlsub():
    maps = ["A", "K", "U"]
    C0 = "( " + " /\\ ".join(PRM("x", a) for a in maps) + " )"
    pf = Pf()
    pf.dep = set(maps)
    for i, a in enumerate(maps):
        pf.put(C0, PRM("x", a), pf.add(f"simp{i + 1}", [],
                                       imp(C0, PRM("x", a))))
    ge = pf.add("eqid", [], f"{GDEF} = {GDEF}")
    gp = pf.add("lscov", [ge], f"{GDEF} e. PrimRec")
    pf.fns[GDEF] = gp
    code = ("op", ("op", "U", "NCPair", "K"), "NCPair", ("op", "0", "NCPair",
                                                         "A"))
    pr = pf.prim(C0, "x", ("fv", "@G", code))
    C1 = f"( {C0} /\\ x e. NN0 )"
    pf.parent[C1] = C0
    for i, a in enumerate(maps):
        pf.put(C1, f"{a} e. NN0", mptnn0(pf, C0, i, 3, a))
    v = pf.use(C1, "lscovval", [pf.nn0(C1, code[1]), pf.nn0(C1, "0"),
               pf.nn0(C1, "A")], hyps=[ge], F=GDEF, P=R(code[1]), J="0",
               A="A")
    b2 = parse(split_imp(pf.F[v])[1].split(" = ", 1)[1])
    st, b3 = pairsimp(pf, C1, b2, [("U", "K")])
    z1 = pf.use(C1, "addrid", [pf.cc(C1, "K")], A="K")
    z2 = pf.use(C1, "priterwz0", [pf.nn0(C1, "U")], S=LL0, A="U", V="NN0")
    c, b4 = pf.cong(C1, b3, {("op", "K", "+", "0"): (z1, "K"),
                             ("fv", IT("U"), "0"): (z2, "U")})
    eqs = pf.trans(C1, [v] + st + [c])
    nf = nfctx(pf, "x", maps)
    mq = pf.add("mpteq2da", [nf, eqs], imp(C0, f"( x e. NN0 |-> "
                                           f"{R(('fv', '@G', code))} ) = "
                                           f"( x e. NN0 |-> {R(b4)} )"))
    concl = imp(C0, PRM("x", "( K ( LSub ` A ) U )"))
    q = pf.add("eqeltrrd", [mq, pr], concl)
    return T("primrecmptlsub",
             "Substitution of lambda terms is primitive recursive:  for "
             "primitive recursive ` A ` , ` K ` and ` U ` given by mappings, "
             "substituting ` U ` for the index ` K ` in ` A ` is primitive "
             "recursive.  It is the auxiliary function of ~ lscov at zero "
             "lifts.", concl, done(pf, C0, q, concl),
             dv=["$d m q w x z $.", "$d q A $.", "$d q K $.", "$d q U $."])


primrecmptlsub = _primrecmptlsub()


def _primreclsub():
    pf = Pf()
    e = "( ( NC1st ` ( NC2nd ` n ) ) ( LSub ` ( NC1st ` n ) ) " \
        "( NC2nd ` ( NC2nd ` n ) ) )"
    p = pf.prim("T.", "n", e)
    q = pf.add("mptru", [p], PRM("n", e))
    return T("primreclsub",
             "Substitution of lambda terms is primitive recursive as a "
             "function of the code of the term, the index and the "
             "substituted term, see ~ primrecmptlsub .", PRM("n", e),
             done(pf, "", q, PRM("n", e)))


primreclsub = _primreclsub()


# ===========================================================================
# Complete development.
# ===========================================================================
def _fl3le():
    C0 = "A e. NN0"
    pf = Pf()
    a = pf.put(C0, C0, pf.add("id", [], imp(C0, C0)))
    Q = "( |_ ` ( A / 3 ) )"
    n3 = pf.use(C0, "3nn")
    f1 = pf.use(C0, "fldivnn0le", [a, n3], K="A", L="3")
    f2 = pf.use(C0, "nn0ledivnn", [a, n3], A="A", B="3")
    d = pf.use(C0, "nndivre", [pf.real(C0, "A"), n3], A="A", N="3")
    q = pf.add("letrd", [pf.real(C0, Q), d, pf.real(C0, "A"), f1, f2],
               imp(C0, f"{Q} <_ A"))
    concl = imp(C0, f"{Q} <_ A")
    return T("fl3le", "The integer third of a nonnegative integer is at most "
             "the integer.", concl, done(pf, C0, q, concl))


fl3le = _fl3le()

HSL = ("seq 0 ( ( u e. _V , v e. _V |-> ( ( LCd ` ( v - 1 ) ) NCPair u ) ) , "
       "( _I |` NN0 ) )")
MAC["@HSL"] = HSL
HNL = ("fv", "@HSL", "n")


def replres(t, Lr, f):
    """Replaces every ` ( Lr ` J ) ` by ` f(J) ` ."""
    if isinstance(t, str):
        return t
    if t[0] == "fv" and t[1] == Lr:
        return f(t[2])
    return tuple(replres(x, Lr, f) if not isinstance(x, str) else x
                 for x in t)


def subtrees(t, Lr, out):
    if isinstance(t, str):
        return out
    if t[0] == "fv" and t[1] == Lr:
        out.append(t[2])
    for x in t[1:]:
        subtrees(x, Lr, out)
    return out


def _primreclcd():
    pf = Pf()
    ph = "LCd : NN0 --> NN0"
    fs = pf.add("lcdf", [], ph)
    i = pf.add("id", [], imp(ph, ph))
    E0 = f"( {ph} /\\ n e. NN0 )"
    pf.put(E0, ph, pf.add("simpl", [], imp(E0, ph)))
    nn = pf.put(E0, "n e. NN0", pf.add("simpr", [], imp(E0, "n e. NN0")))
    v = pf.use(E0, "lcdeval", [nn], T="n")
    Xt = parse(split_imp(pf.F[v])[1].split(" = ", 1)[1])
    Lr = ("op", "LCd", "|`", ("op", "0", "..^", "n"))
    Ct = replres(Xt, Lr, lambda J: look("n", HNL, J))
    Bt = sub(sub(Ct, HNL, N2P), "n", N1P)
    g = pf.prim(ph, "p", Bt)
    # the substitution hypothesis, as in cov_s with the history of LCd
    S0 = f"( p = ( n NCPair {R(HNL)} ) /\\ ( {ph} /\\ n e. NN0 ) )"
    e0 = pf.add("simpl", [], imp(S0, f"p = ( n NCPair {R(HNL)} )"))
    pf.put(S0, ph, pf.add("simprl", [], imp(S0, ph)))
    pf.put(S0, "n e. NN0", pf.add("simprr", [], imp(S0, "n e. NN0")))
    pp = f"( n NCPair {R(HNL)} )"
    ab = pf.add("jca", [pf.nn0(S0, "n"), pf.nn0(S0, HNL)],
                imp(S0, f"( n e. NN0 /\\ {R(HNL)} e. NN0 )"))
    a1 = pf.add("fveq2d", [e0], imp(S0, f"( NC1st ` p ) = ( NC1st ` {pp} )"))
    a2 = pf.use(S0, "nc1stpair", [ab], A="n", B=R(HNL))
    b1 = pf.add("fveq2d", [e0], imp(S0, f"( NC2nd ` p ) = ( NC2nd ` {pp} )"))
    b2 = pf.use(S0, "nc2ndpair", [ab], A="n", B=R(HNL))
    s, C2 = pf.cong(S0, Bt, {N1P: (pf.trans(S0, [a1, a2]), "n"),
                             N2P: (pf.trans(S0, [b1, b2]), HNL)})
    assert C2 == Ct
    # the value
    c0, Xin = Xt[1], Xt[3]
    E1 = pf.ext(E0, R(("not", c0)))
    q = ("fv", "|_", ("op", "n", "/", "3"))
    qlt = pf.use(E1, "lcodefllt", [pf.nn0(E1, "n"),
                 pf.need(E1, R(("not", c0)))], T="n")
    lts = {R(q): qlt}

    def lt(J):
        if R(J) in lts:
            return lts[R(J)]
        if J[0] == "fv" and J[1] in ("NC1st", "NC2nd"):
            le = pf.use(E1, {"NC1st": "nc1stle", "NC2nd": "nc2ndle"}[J[1]],
                        [pf.nn0(E1, J[2])], N=R(J[2]))
            b = J[2]
        else:
            b = J[2][1]
            le = pf.use(E1, "fl3le", [pf.nn0(E1, b)], A=R(b))
        r = pf.lelt(E1, J, b, "n", le, lt(b))
        lts[R(J)] = r
        return r

    repl = {}
    for J in subtrees(Xin, Lr, []):
        fr = pf.fvres(E1, "LCd", "n", J, lt(J))
        lf = pf.use(E1, "covlookf", [pf.need(E1, ph), pf.nn0(E1, "n"),
                    pf.nn0(E1, J), lt(J)], F="LCd", N="n", J=R(J))
        repl[("fv", Lr, J)] = (pf.trans(E1, [fr, lf]), look("n", HNL, J))
    x, y = pf.cong(E1, Xin, repl)
    assert y == Ct[3]
    outer = pf.add("ifeq2da", [x], imp(E0, f"{R(Xt)} = {R(Ct)}"))
    e = pf.trans(E0, [v, outer])
    r = pf.add("primreccov2", [i, g, s, e], imp(ph, "LCd e. PrimRec"))
    qd = pf.add("ax-mp", [fs, r], "LCd e. PrimRec")
    return T("primreclcd",
             "The complete development ` LCd ` of lambda terms is primitive "
             "recursive, by course-of-values recursion ~ primreccov2 on the "
             "unfolded form ~ lcdeval , with substitution "
             "~ primrecmptlsub in the case of a redex.", "LCd e. PrimRec",
             done(pf, "", qd, "LCd e. PrimRec"),
             dv=["$d n p u v $."])


primreclcd = _primreclcd()


# ===========================================================================
# Church numerals.
# ===========================================================================
def induct(pf, ph, P, A, base, step, a="a", b="b"):
    """Induction ~ nn0indd on ` a ` :  ` P(v) ` is a formula in ` v ` ;
    ` base ` proves ` ( ph -> P(0) ) ` , ` step(ctx) ` proves ` P(b + 1) `
    in ` ctx = ( ( ph /\\ b e. NN0 ) /\\ P(b) ) ` .  Returns the step
    ` ( ( ph /\\ A e. NN0 ) -> P(A) ) ` ."""
    hs = []
    for v in ["0", b, f"( {b} + 1 )", A]:
        X = f"{a} = {v}"
        i = pf.add("id", [], imp(X, X))
        h, _ = pf.wcong(X, parse(P(a), wff=True), {a: (i, parse(v))})
        hs.append(h)
    C1 = f"( {ph} /\\ {b} e. NN0 )"
    pf.parent[C1] = ph
    pf.put(C1, f"{b} e. NN0", pf.add("simpr", [], imp(C1, f"{b} e. NN0")))
    Cs = pf.ext(C1, P(b))
    st = step(Cs)
    return pf.add("nn0indd", hs + [base, st],
                  imp(f"( {ph} /\\ {A} e. NN0 )", P(A)))


SB = ("seq 0 ( ( x e. _V , y e. _V |-> ( ( LVar ` 1 ) LApp x ) ) , "
      "( NN0 X. { ( LVar ` 0 ) } ) )")
WM = "( m e. NN0 |-> ( ( LVar ` 1 ) LApp m ) )"
ITW = SEQ(OPU(WM), "( LVar ` 0 )")
MAC["@SB"] = SB


def fvcbv(pf, ctx, Mx, x, body, r, arg):
    """` ( ctx -> ( Mx ` arg ) = body(arg) ) ` for ` Mx = ( x e. NN0 |->
    body(x) ) ` , through the bound variable ` r ` ."""
    X = f"{x} = {r}"
    i = pf.add("id", [], imp(X, X))
    h0, _ = pf.cong(X, parse(body(x)), {x: (i, r)})
    Mr = f"( {r} e. NN0 |-> {body(r)} )"
    c = pf.add("cbvmptv", [h0], f"{Mx} = {Mr}")
    X = f"{r} = {R(T_(arg))}"
    i = pf.add("id", [], imp(X, X))
    h, _ = pf.cong(X, parse(body(r)), {r: (i, T_(arg))})
    top = parse(body(r))
    v = pf.a1i(ctx, pf.add("ovex" if top[0] == "op" else "fvex", [],
                           f"{body(R(T_(arg)))} e. _V"))
    return pf.add("fvmptd3", [c, h, pf.nn0(ctx, arg), v],
                  imp(ctx, f"( {Mx} ` {R(T_(arg))} ) = {body(R(T_(arg)))}"))


def _lnumbodyit():
    pf = Pf()
    ph = "T."
    hs = pf.add("eqid", [], f"{SB} = {SB}")
    P = lambda v: f"( {SB} ` {v} ) = ( {ITW} ` {v} )"
    b1 = pf.add("lnumbody0", [hs], f"( {SB} ` 0 ) = ( LVar ` 0 )")
    b2a = pf.lem("priterval0", S=WM, A="( LVar ` 0 )", V="_V")
    b2 = pf.add("ax-mp", [pf.add("fvex", [], "( LVar ` 0 ) e. _V"), b2a],
                f"( {ITW} ` 0 ) = ( LVar ` 0 )")
    base = pf.a1i(ph, pf.add("eqtr4i", [b1, b2], P("0")))
    wp = pf.add("mptru", [pf.prim("T.", "m", "( ( LVar ` 1 ) LApp m )")],
                f"{WM} e. PrimRec")
    pf.fns[WM] = wp

    def step(Cs):
        bn = pf.need(Cs, "b e. NN0")
        s1 = pf.use(Cs, "lnumbodysuc", [bn], hyps=[hs], S=SB, N="b")
        s2 = pf.use(Cs, "pritervalsuc", [bn], S=WM, A="( LVar ` 0 )", K="b")
        X = ("fv", parse(SEQ(OPU(WM), "( LVar ` 0 )")), "b")
        s3 = fvcbv(pf, Cs, WM, "m", lambda v: f"( ( LVar ` 1 ) LApp {v} )",
                   "r", X)
        ih = pf.need(Cs, P("b"))
        s4 = pf.add("oveq2d", [ih], imp(Cs, f"( ( LVar ` 1 ) LApp ( {SB} ` b )"
                                        f" ) = ( ( LVar ` 1 ) LApp ( {ITW} ` "
                                        "b ) )"))
        return pf.trans(Cs, [s1, s4, pf.comm(s3), pf.comm(s2)])

    r = induct(pf, ph, P, "N", base, step)
    concl = f"( N e. NN0 -> {P('N')} )"
    q = pf.add("mpan", [pf.add("tru", [], "T."), r], concl)
    return T("lnumbodyit",
             "The body of a Church numeral, see ~ df-lnum , is an iterate of "
             "a function on ` NN0 ` in the form of ~ primrecmptiter .", concl,
             done(pf, "", q, concl),
             dv=["$d a b m r $.", "$d a b x y $.", "$d a b u v $.",
                 "$d a b N $.", "$d m r u v $."])


lnumbodyit = _lnumbodyit()


def _primreclnum():
    pf = Pf()
    wp = pf.add("mptru", [pf.prim("T.", "m", "( ( LVar ` 1 ) LApp m )")],
                f"{WM} e. PrimRec")
    pf.fns[WM] = wp
    body = f"( LAbs ` ( LAbs ` ( {ITW} ` n ) ) )"
    p = pf.add("mptru", [pf.prim("T.", "n", body)], PRM("n", body))
    a = pf.add("ax-mp", [pf.add("lnumf", [], "LNum : NN0 --> NN0"),
                         pf.lem("ffn", F="LNum", A="NN0", B="NN0")],
               "LNum Fn NN0")
    b = pf.add("mpbi", [a, pf.lem("dffn5", F="LNum", A="NN0", x="n")],
               "LNum = ( n e. NN0 |-> ( LNum ` n ) )")
    X = "n e. NN0"
    i = pf.put(X, X, pf.add("id", [], imp(X, X)))
    c1 = pf.use(X, "lnumval", [i], N="n")
    c2 = pf.use(X, "lnumbodyit", [i], N="n")
    c3, _ = pf.cong(X, parse(f"( LAbs ` ( LAbs ` ( {SB} ` n ) ) )"),
                    {parse(f"( {SB} ` n )"): (c2, parse(f"( {ITW} ` n )"))})
    c = pf.add("mpteq2ia", [pf.trans(X, [c1, c3])],
               f"( n e. NN0 |-> ( LNum ` n ) ) = ( n e. NN0 |-> {body} )")
    d = pf.add("eqtri", [b, c], f"LNum = ( n e. NN0 |-> {body} )")
    q = pf.add("eqeltri", [d, p], "LNum e. PrimRec")
    return T("primreclnum",
             "The Church numerals ` LNum ` are primitive recursive, as an "
             "iterate ~ lnumbodyit of a primitive recursive function.",
             "LNum e. PrimRec", done(pf, "", q, "LNum e. PrimRec"),
             dv=["$d m n u v $.", "$d x y $."])


primreclnum = _primreclnum()


def _sbcl(pf, ctx, hs, v):
    """` ( ctx -> ( SB ` v ) e. NN0 ) ` ."""
    f = f"( {SB} ` {R(T_(v))} ) e. NN0"
    n = pf.get(ctx, f)
    if n:
        return n
    return pf.put(ctx, f, pf.use(ctx, "lnumbodycl", [pf.nn0(ctx, v)],
                                 hyps=[hs], S=SB, N=R(T_(v))))


def _lnumgt():
    pf = Pf()
    ph = "T."
    hs = pf.add("eqid", [], f"{SB} = {SB}")
    P = lambda v: f"{v} <_ ( {SB} ` {v} )"
    c0 = _sbcl(pf, ph, hs, "0")
    base = pf.use(ph, "nn0ge0", [c0], N=f"( {SB} ` 0 )")

    def step(Cs):
        bn = pf.need(Cs, "b e. NN0")
        sb, sb1 = f"( {SB} ` b )", f"( {SB} ` ( b + 1 ) )"
        _sbcl(pf, Cs, hs, "b")
        _sbcl(pf, Cs, hs, "( b + 1 )")
        s1 = pf.use(Cs, "lnumbodysuc", [bn], hyps=[hs], S=SB, N="b")
        l = pf.use(Cs, "lapplt2", [pf.nn0(Cs, "( LVar ` 1 )"),
                   pf.nn0(Cs, sb)], A="( LVar ` 1 )", B=sb)
        l2 = pf.add("breqtrrd", [l, s1], imp(Cs, f"{sb} < {sb1}"))
        m = pf.lelt(Cs, "b", sb, sb1, pf.need(Cs, P("b")), l2)
        e = pf.use(Cs, "nn0ltp1le", [bn, pf.nn0(Cs, sb1)], M="b", N=sb1)
        return pf.add("mpbid", [m, e], imp(Cs, P("( b + 1 )")))

    r = induct(pf, ph, P, "M", base, step)
    C0 = "M e. NN0"
    i = pf.put(C0, C0, pf.add("id", [], imp(C0, C0)))
    a = pf.add("mpan", [pf.add("tru", [], "T."), r], imp(C0, P("M")))
    sm = f"( {SB} ` M )"
    _sbcl(pf, C0, hs, "M")
    g1 = pf.use(C0, "labsgt", [pf.nn0(C0, sm)], A=sm)
    g2 = pf.use(C0, "labsgt", [pf.nn0(C0, f"( LAbs ` {sm} )")],
                A=f"( LAbs ` {sm} )")
    t1 = pf.lelt(C0, "M", sm, f"( LAbs ` {sm} )", a, g1)
    t2 = pf.add("lttrd", [pf.real(C0, "M"), pf.real(C0, f"( LAbs ` {sm} )"),
                pf.real(C0, f"( LAbs ` ( LAbs ` {sm} ) )"), t1, g2],
                imp(C0, f"M < ( LAbs ` ( LAbs ` {sm} ) )"))
    v = pf.use(C0, "lnumval", [i], N="M")
    q = pf.add("breqtrrd", [t2, v], imp(C0, "M < ( LNum ` M )"))
    concl = imp(C0, "M < ( LNum ` M )")
    return T("lnumgt", "A nonnegative integer is smaller than the code of "
             "its Church numeral.", concl, done(pf, C0, q, concl),
             dv=["$d a b x y $.", "$d a b M $."])


lnumgt = _lnumgt()

F0 = "( z e. NN0 |-> if ( ( LNum ` ( NC2nd ` z ) ) = ( NC1st ` z ) , 0 , 1 ) )"
MAC["@F0"] = F0


def bminbody(c):
    return (f"inf ( ( {{ i e. ( 0 ..^ ( NC2nd ` {c} ) ) | ( {F0} ` ( ( NC1st ` "
            f"{c} ) NCPair i ) ) = 0 }} u. {{ ( NC2nd ` {c} ) }} ) , RR , < )")


BMN = f"( n e. NN0 |-> {bminbody('n')} )"
BMC = f"( c e. NN0 |-> {bminbody('c')} )"
DEC = f"( b e. NN0 |-> ( {BMC} ` ( b NCPair b ) ) )"
MAC["@BMC"] = BMC
MAC["@DEC"] = DEC


def _f0val():
    pf = Pf()
    C0 = "( A e. NN0 /\\ I e. NN0 )"
    pf.put(C0, "A e. NN0", pf.add("simpl", [], imp(C0, "A e. NN0")))
    pf.put(C0, "I e. NN0", pf.add("simpr", [], imp(C0, "I e. NN0")))
    Z = parse("( A NCPair I )")
    body = parse("if ( ( LNum ` ( NC2nd ` z ) ) = ( NC1st ` z ) , 0 , 1 )")
    X = f"z = {R(Z)}"
    i = pf.add("id", [], imp(X, X))
    h, b2 = pf.cong(X, body, {"z": (i, Z)})
    vx = pf.a1i(C0, pf.add("ifex", [pf.add("c0ex", [], "0 e. _V"),
                                    pf.add("1ex", [], "1 e. _V")],
                           f"{R(b2)} e. _V"))
    a = pf.add("fvmptd3", [pf.add("eqid", [], f"{F0} = {F0}"), h,
                           pf.nn0(C0, Z), vx],
               imp(C0, f"( {F0} ` {R(Z)} ) = {R(b2)}"))
    st, b3 = pairsimp(pf, C0, b2, [("A", "I")])
    q = pf.trans(C0, [a] + st)
    concl = imp(C0, f"( {F0} ` {R(Z)} ) = {R(b3)}")
    return T("lnumdeclem1", "Lemma for ~ lnumdec :  the test whether the "
             "Church numeral of the second component is the first "
             "component.", concl, done(pf, C0, q, concl),
             dv=["$d z A $.", "$d z I $."])


lnumdeclem1 = _f0val()


def _bmcbv():
    pf = Pf()
    X = "n = c"
    e1 = pf.add("fveq2", [], "( n = c -> ( NC2nd ` n ) = ( NC2nd ` c ) )")
    e2 = pf.add("oveq2d", [e1], imp(X, "( 0 ..^ ( NC2nd ` n ) ) = "
                                    "( 0 ..^ ( NC2nd ` c ) )"))
    f1 = pf.add("fveq2", [], "( n = c -> ( NC1st ` n ) = ( NC1st ` c ) )")
    f2 = pf.add("oveq1d", [f1], imp(X, "( ( NC1st ` n ) NCPair i ) = "
                                    "( ( NC1st ` c ) NCPair i )"))
    f3 = pf.add("fveq2d", [f2], imp(X, f"( {F0} ` ( ( NC1st ` n ) NCPair i ) )"
                                    f" = ( {F0} ` ( ( NC1st ` c ) NCPair i ) )"))
    f4 = pf.add("eqeq1d", [f3], imp(X, f"( ( {F0} ` ( ( NC1st ` n ) NCPair i "
                                    f") ) = 0 <-> ( {F0} ` ( ( NC1st ` c ) "
                                    "NCPair i ) ) = 0 )"))
    rb = lambda c: (f"{{ i e. ( 0 ..^ ( NC2nd ` {c} ) ) | ( {F0} ` ( ( NC1st "
                    f"` {c} ) NCPair i ) ) = 0 }}")
    g = pf.add("rabeqbidv", [e2, f4], imp(X, f"{rb('n')} = {rb('c')}"))
    s = pf.add("sneqd", [e1], imp(X, "{ ( NC2nd ` n ) } = { ( NC2nd ` c ) }"))
    u = pf.add("uneq12d", [g, s], imp(X, f"( {rb('n')} u. {{ ( NC2nd ` n ) }} "
                                      f") = ( {rb('c')} u. {{ ( NC2nd ` c ) }}"
                                      " )"))
    v = pf.add("infeq1d", [u], imp(X, f"{bminbody('n')} = {bminbody('c')}"))
    concl = f"{BMN} = {BMC}"
    q = pf.add("cbvmptv", [v], concl)
    return T("lnumdeclem2", "Lemma for ~ lnumdec :  the bounded minimization "
             "of ~ primrecbmin with another bound variable.", concl,
             done(pf, "", q, concl), dv=["$d c i n $.", "$d c n z $."])


lnumdeclem2 = _bmcbv()


def _primrecdec():
    pf = Pf()
    f0 = pf.add("mptru", [pf.prim("T.", "z", "if ( ( LNum ` ( NC2nd ` z ) ) "
                                  "= ( NC1st ` z ) , 0 , 1 )")],
                f"{F0} e. PrimRec")
    bm = pf.add("ax-mp", [f0, pf.lem("primrecbmin", F=F0)],
                f"{BMN} e. PrimRec")
    bc = pf.add("eqeltrri", [pf.lem("lnumdeclem2"), bm], f"{BMC} e. PrimRec")
    pf.fns[BMC] = bc
    p = pf.prim("T.", "b", "( @BMC ` ( b NCPair b ) )")
    q = pf.add("mptru", [p], f"{DEC} e. PrimRec")
    return T("primrecdec",
             "The decoding of Church numerals, the least ` i ` below ` x ` "
             "whose numeral is ` x ` (or ` x ` if there is none), is "
             "primitive recursive, by bounded minimization ~ primrecbmin .",
             f"{DEC} e. PrimRec", done(pf, "", q, f"{DEC} e. PrimRec"),
             dv=["$d b c i n z $."])


primrecdec = _primrecdec()


def INF(X):
    return (f"inf ( ( {{ i e. ( 0 ..^ {X} ) | ( {F0} ` ( {X} NCPair i ) ) = 0 "
            f"}} u. {{ {X} }} ) , RR , < )")


def _lnumdec():
    pf = Pf()
    C0 = "M e. NN0"
    mn = pf.put(C0, C0, pf.add("id", [], imp(C0, C0)))
    X = "( LNum ` M )"
    P = f"( {X} NCPair {X} )"
    xn = pf.nn0(C0, X)
    Xb = "b = ( LNum ` M )"
    i = pf.add("id", [], imp(Xb, Xb))
    h, b2 = pf.cong(Xb, parse("( @BMC ` ( b NCPair b ) )"),
                    {"b": (i, parse(X))})
    d1 = pf.add("fvmptd3", [pf.add("eqid", [], f"{DEC} = {DEC}"), h, xn,
                pf.a1i(C0, pf.add("fvex", [], f"{R(b2)} e. _V"))],
                imp(C0, f"( {DEC} ` {X} ) = ( {BMC} ` {P} )"))
    d2 = pf.a1i(C0, pf.add("fveq1i", [pf.lem("lnumdeclem2")],
                           f"( {BMN} ` {P} ) = ( {BMC} ` {P} )"))
    d3 = pf.use(C0, "prlembminval", [xn, xn], A=X, K=X, F=F0)
    lt = pf.use(C0, "lnumgt", [mn], M="M")
    q3 = pf.add("ltled", [pf.real(C0, "M"), pf.real(C0, X), lt],
                imp(C0, f"M <_ {X}"))
    f1 = pf.use(C0, "lnumdeclem1", [xn, mn], A=X, I="M")
    f2 = pf.add("iftrued", [pf.add("eqidd", [], imp(C0, f"{X} = {X}"))],
                imp(C0, f"if ( {X} = {X} , 0 , 1 ) = 0"))
    q4 = pf.add("a1d", [pf.trans(C0, [f1, f2])],
                imp(C0, f"( M < {X} -> ( {F0} ` ( {X} NCPair M ) ) = 0 )"))
    Cj = pf.ext(C0, "j e. ( 0 ..^ M )")
    jf = pf.need(Cj, "j e. ( 0 ..^ M )")
    jn = pf.put(Cj, "j e. NN0", pf.use(Cj, "elfzonn0", [jf], K="j", N="M"))
    jl = pf.use(Cj, "elfzolt2", [jf], K="j", M="0", N="M")
    ne = pf.add("neneqd", [pf.add("ltned", [pf.real(Cj, "j"), jl],
                                  imp(Cj, "j =/= M"))], imp(Cj, "-. j = M"))
    g1 = pf.use(Cj, "lnumdeclem1", [pf.nn0(Cj, X), jn], A=X, I="j")
    FJ = f"( {F0} ` ( {X} NCPair j ) )"
    b1 = pf.add("eqeq1d", [g1], imp(Cj, f"( {FJ} = 0 <-> if ( ( LNum ` j ) = "
                                    f"{X} , 0 , 1 ) = 0 )"))
    b2_ = pf.use(Cj, "prlemifz01", **{"ph": f"( LNum ` j ) = {X}"})
    b3 = pf.use(Cj, "lnum11", [jn, pf.need(Cj, C0)], M="j", N="M")
    bb = pf.add("bitrd", [pf.add("bitrd", [b1, b2_], imp(
        Cj, f"( {FJ} = 0 <-> ( LNum ` j ) = {X} )")), b3],
        imp(Cj, f"( {FJ} = 0 <-> j = M )"))
    q5 = pf.add("mtod", [ne, pf.add("biimpd", [bb], imp(
        Cj, f"( {FJ} = 0 -> j = M )"))], imp(Cj, f"-. {FJ} = 0"))
    d4 = pf.add("prlembmineq", [xn, mn, q3, q4, q5],
                imp(C0, f"{INF(X)} = M"))
    q = pf.trans(C0, [d1, d2, d3, d4])
    concl = imp(C0, f"( {DEC} ` {X} ) = M")
    return T("lnumdec",
             "The decoding ~ primrecdec of the Church numeral of ` M ` is "
             "` M ` , by ~ lnum11 and ~ lnumgt .", concl,
             done(pf, C0, q, concl), dv=["$d b c i j n z $.", "$d b i j n z M $."])


lnumdec = _lnumdec()

ISN = "( a e. NN0 |-> if ( ( LNum ` ( @DEC ` a ) ) = a , 0 , 1 ) )"
ISN = R(parse(ISN))
MAC["@ISN"] = ISN


def _primrecisn():
    pf = Pf()
    pf.fns[DEC] = pf.lem("primrecdec")
    body = "if ( ( LNum ` ( @DEC ` a ) ) = a , 0 , 1 )"
    q = pf.add("mptru", [pf.prim("T.", "a", body)], f"{ISN} e. PrimRec")
    return T("primrecisn",
             "The test whether a nonnegative integer is the code of a Church "
             "numeral, with value ` 0 ` for yes, is primitive recursive.",
             f"{ISN} e. PrimRec", done(pf, "", q, f"{ISN} e. PrimRec"),
             dv=["$d a b c i n z $."])


primrecisn = _primrecisn()


def _lnumisn():
    pf = Pf()
    C0 = "X e. NN0"
    xn = pf.put(C0, C0, pf.add("id", [], imp(C0, C0)))
    dp = pf.lem("primrecdec")
    pf.put(C0, f"{DEC} : NN0 --> NN0", pf.a1i(C0, pf.add(
        "ax-mp", [dp, pf.lem("primrecf", F=DEC)], f"{DEC} : NN0 --> NN0")))
    body = parse("if ( ( LNum ` ( @DEC ` a ) ) = a , 0 , 1 )")
    Xa = "a = X"
    i = pf.add("id", [], imp(Xa, Xa))
    h, b2 = pf.cong(Xa, body, {"a": (i, "X")})
    i1 = pf.add("fvmptd3", [pf.add("eqid", [], f"{ISN} = {ISN}"), h, xn,
                pf.a1i(C0, pf.add("ifex", [pf.add("c0ex", [], "0 e. _V"),
                                           pf.add("1ex", [], "1 e. _V")],
                                  f"{R(b2)} e. _V"))],
                imp(C0, f"( {ISN} ` X ) = {R(b2)}"))
    i2 = pf.add("eqeq1d", [i1], imp(C0, f"( ( {ISN} ` X ) = 0 <-> {R(b2)} "
                                    "= 0 )"))
    L = f"( LNum ` ( {DEC} ` X ) ) = X"
    i3 = pf.use(C0, "prlemifz01", ph=L)
    EX = "E. y e. NN0 X = ( LNum ` y )"
    C1 = pf.ext(C0, L)
    dn = pf.nn0(C1, f"( {DEC} ` X )")
    eq = pf.comm(pf.need(C1, L))
    Xy = f"y = ( {DEC} ` X )"
    iy = pf.add("id", [], imp(Xy, Xy))
    hy, _ = pf.wcong(Xy, parse("X = ( LNum ` y )", wff=True),
                     {"y": (iy, parse(f"( {DEC} ` X )"))})
    r1 = pf.use(C1, "rspcev", [dn, eq], hyps=[hy], x="y", A=f"( {DEC} ` X )",
                B="NN0", ph="X = ( LNum ` y )",
                ps=f"X = ( LNum ` ( {DEC} ` X ) )")
    fw = pf.add("ex", [r1], imp(C0, f"( {L} -> {EX} )"))
    Cy0 = pf.ext(C0, "y e. NN0")
    Cy = pf.ext(Cy0, "X = ( LNum ` y )")
    a = pf.add("fveq2d", [pf.need(Cy, "X = ( LNum ` y )")],
               imp(Cy, f"( {DEC} ` X ) = ( {DEC} ` ( LNum ` y ) )"))
    b = pf.use(Cy, "lnumdec", [pf.need(Cy, "y e. NN0")], M="y")
    c = pf.add("fveq2d", [pf.trans(Cy, [a, b])],
               imp(Cy, f"( LNum ` ( {DEC} ` X ) ) = ( LNum ` y )"))
    d = pf.add("eqtr4d", [c, pf.need(Cy, "X = ( LNum ` y )")], imp(Cy, L))
    bw = pf.add("rexlimdva", [pf.add("ex", [d], imp(Cy0, f"( X = ( LNum ` y )"
                                                       f" -> {L} )"))],
                imp(C0, f"( {EX} -> {L} )"))
    i4 = pf.add("impbid", [fw, bw], imp(C0, f"( {L} <-> {EX} )"))
    q = pf.add("bitrd", [pf.add("bitrd", [i2, i3], imp(
        C0, f"( ( {ISN} ` X ) = 0 <-> {L} )")), i4],
        imp(C0, f"( ( {ISN} ` X ) = 0 <-> {EX} )"))
    concl = imp(C0, f"( ( {ISN} ` X ) = 0 <-> {EX} )")
    return T("lnumisn",
             "The test ~ primrecisn is zero exactly at the codes of Church "
             "numerals.", concl, done(pf, C0, q, concl),
             dv=["$d a b c i y z $.", "$d a y X $."])


lnumisn = _lnumisn()


# ===========================================================================
# Runs of the complete development.
# ===========================================================================
OPCD = "( u e. _V , v e. _V |-> ( LCd ` u ) )"


def CDs(v, A="A"):
    return f"( {SEQ(OPCD, A)} ` {v} )"


def HZ(v, A="A", H="H"):
    return f"( {H} ` {CDs(v, A)} ) = 0"


def TRI(v, A="A", M="M", H="H", O="O"):
    return (f"( {HZ(v, A, H)} /\\ A. j e. ( 0 ..^ {v} ) ( {H} ` {CDs('j', A)} "
            f") =/= 0 /\\ {M} = ( {O} ` {CDs(v, A)} ) )")


H1 = "( x e. NN0 -> ( ( H ` x ) = 0 <-> E. y e. NN0 x = ( LNum ` y ) ) )"
H2 = "( y e. NN0 -> ( O ` ( LNum ` y ) ) = y )"
SP = f"{{ k e. NN0 | {HZ('k')} }}"


def _lamrunlem():
    pf = Pf(hyps=[("h1", H1), ("h2", H2)])
    P1 = lambda X: (f"( ( H ` {X} ) = 0 <-> E. y e. NN0 {X} = "
                    "( LNum ` y ) )")
    r1 = pf.add("rgen", ["h1"], f"A. x e. NN0 {P1('x')}")
    r2 = pf.add("rgen", ["h2"], "A. y e. NN0 ( O ` ( LNum ` y ) ) = y")

    def h1at(ctx, X):
        Xx = f"x = {X}"
        t1 = pf.add("fveq2", [], imp(Xx, f"( H ` x ) = ( H ` {X} )"))
        t1b = pf.add("eqeq1d", [t1], imp(Xx, f"( ( H ` x ) = 0 <-> "
                                         f"( H ` {X} ) = 0 )"))
        t2 = pf.lem("eqeq1", A="x", B=X, C="( LNum ` y )")
        t2b = pf.add("rexbidv", [t2], imp(Xx, f"( E. y e. NN0 x = ( LNum ` y )"
                                          f" <-> E. y e. NN0 {X} = "
                                          "( LNum ` y ) )"))
        t3 = pf.add("bibi12d", [t1b, t2b], imp(Xx, f"( {P1('x')} <-> "
                                               f"{P1(X)} )"))
        rs = pf.add("rspcv", [t3], imp(f"{X} e. NN0", imp(
            f"A. x e. NN0 {P1('x')}", P1(X))))
        m = pf.add("mpi", [r1, rs], imp(f"{X} e. NN0", P1(X)))
        return pf.add("syl", [pf.nn0(ctx, X), m], imp(ctx, P1(X)))

    def h2at(ctx, Y):
        Xy = f"y = {Y}"
        i = pf.add("id", [], imp(Xy, Xy))
        t, _ = pf.wcong(Xy, parse("( O ` ( LNum ` y ) ) = y", wff=True),
                        {"y": (i, parse(Y))})
        rs = pf.add("rspcv", [t], imp(f"{Y} e. NN0", imp(
            "A. y e. NN0 ( O ` ( LNum ` y ) ) = y",
            f"( O ` ( LNum ` {Y} ) ) = {Y}")))
        m = pf.add("mpi", [r2, rs], imp(f"{Y} e. NN0",
                                        f"( O ` ( LNum ` {Y} ) ) = {Y}"))
        return pf.add("syl", [pf.nn0(ctx, Y), m],
                      imp(ctx, f"( O ` ( LNum ` {Y} ) ) = {Y}"))

    C0 = "( A e. NN0 /\\ M e. NN0 )"
    pf.put(C0, "A e. NN0", pf.add("simpl", [], imp(C0, "A e. NN0")))
    pf.put(C0, "M e. NN0", pf.add("simpr", [], imp(C0, "M e. NN0")))
    LHS = "A ( t* ` LBeta ) ( LNum ` M )"
    RHS = f"E. k e. NN0 {TRI('k')}"
    # from a run to the reduction
    Ck0 = pf.ext(C0, "k e. NN0")
    Ck = pf.ext(Ck0, TRI("k"))
    tr = pf.need(Ck, TRI("k"))
    t1 = pf.add("simp1d", [tr], imp(Ck, HZ("k")))
    t3 = pf.add("simp3d", [tr], imp(Ck, f"M = ( O ` {CDs('k')} )"))
    ex1 = pf.add("mpbid", [t1, h1at(Ck, CDs("k"))],
                 imp(Ck, f"E. y e. NN0 {CDs('k')} = ( LNum ` y )"))
    Cy0 = pf.ext(Ck, "y e. NN0")
    Cy = pf.ext(Cy0, f"{CDs('k')} = ( LNum ` y )")
    o1 = pf.add("fveq2d", [pf.need(Cy, f"{CDs('k')} = ( LNum ` y )")],
                imp(Cy, f"( O ` {CDs('k')} ) = ( O ` ( LNum ` y ) )"))
    my = pf.trans(Cy, [pf.need(Cy, f"M = ( O ` {CDs('k')} )"), o1,
                       h2at(Cy, "y")])
    l1 = pf.add("fveq2d", [my], imp(Cy, "( LNum ` M ) = ( LNum ` y )"))
    cdm = pf.add("eqtr4d", [pf.need(Cy, f"{CDs('k')} = ( LNum ` y )"), l1],
                 imp(Cy, f"{CDs('k')} = ( LNum ` M )"))
    bs = pf.use(Cy, "lbetascditer", [pf.nn0(Cy, "A"), pf.nn0(Cy, "k")],
                A="A", K="k")
    g = pf.add("breqtrd", [bs, cdm], imp(Cy, LHS))
    e2 = pf.add("rexlimdva", [pf.add("ex", [g], imp(Cy0, imp(
        f"{CDs('k')} = ( LNum ` y )", LHS)))], imp(Ck, imp(
            f"E. y e. NN0 {CDs('k')} = ( LNum ` y )", LHS)))
    e3 = pf.mpd(ex1, e2)
    bw = pf.add("rexlimdva", [pf.add("ex", [e3], imp(Ck0, imp(TRI("k"),
                                                              LHS)))],
                imp(C0, imp(RHS, LHS)))
    # from the reduction to a run
    G0 = pf.ext(C0, LHS)
    nf = pf.use(C0, "lnumnf", [pf.need(C0, "M e. NN0")], N="M")
    e1a = pf.use(C0, "lbetanfcdb", [pf.need(C0, "A e. NN0"), nf], A="A",
                 B="( LNum ` M )", k="l")
    EL = f"E. l e. NN0 {CDs('l')} = ( LNum ` M )"
    e1 = pf.add("mpbid", [pf.need(G0, LHS), pf.need(G0, split_imp(
        pf.F[e1a])[1])], imp(G0, EL))
    Gl0 = pf.ext(G0, "l e. NN0")
    G1 = pf.ext(Gl0, f"{CDs('l')} = ( LNum ` M )")
    Xy = "y = M"
    iy = pf.add("id", [], imp(Xy, Xy))
    hy, _ = pf.wcong(Xy, parse(f"{CDs('l')} = ( LNum ` y )", wff=True),
                     {"y": (iy, "M")})
    ry = pf.use(G1, "rspcev", [pf.nn0(G1, "M"), pf.need(
        G1, f"{CDs('l')} = ( LNum ` M )")], hyps=[hy], x="y", A="M",
        B="NN0", ph=f"{CDs('l')} = ( LNum ` y )",
        ps=f"{CDs('l')} = ( LNum ` M )")
    hz = pf.add("mpbird", [ry, h1at(G1, CDs("l"))], imp(G1, HZ("l")))

    def elsp(ctx, w):
        Xk = f"k = {w}"
        i = pf.add("id", [], imp(Xk, Xk))
        h, _ = pf.wcong(Xk, parse(HZ("k"), wff=True), {"k": (i, w)})
        return pf.add("elrab", [h], f"( {w} e. {SP} <-> ( {w} e. NN0 /\\ "
                      f"{HZ(w)} ) )")

    lS = pf.add("mpbir2and", [pf.nn0(G1, "l"), hz, pf.a1i(G1, elsp(G1, "l"))],
                imp(G1, f"l e. {SP}"))
    ne = pf.use(G1, "ne0i", [lS], B="l", A=SP)
    ss = pf.add("sseqtri", [pf.lem("ssrab2", x="k", A="NN0", ph=HZ("k")),
                            pf.lem("nn0uz")], f"{SP} C_ ( ZZ>= ` 0 )")
    WO = f"E. p e. {SP} A. q e. {SP} p <_ q"
    wo = pf.use(G1, "uzwo", [pf.a1i(G1, ss), ne], S=SP, M="0", j="p", k="q")
    Gp0 = pf.ext(G1, f"p e. {SP}")
    AQ = f"A. q e. {SP} p <_ q"
    Gp = pf.ext(Gp0, AQ)
    pp = pf.add("sylib", [pf.need(Gp, f"p e. {SP}"), elsp(Gp, "p")],
                imp(Gp, f"( p e. NN0 /\\ {HZ('p')} )"))
    pN = pf.put(Gp, "p e. NN0", pf.add("simpld", [pp], imp(Gp, "p e. NN0")))
    T1 = pf.add("simprd", [pp], imp(Gp, HZ("p")))

    def minle(ctx, w, wS):
        """` ( ctx -> p <_ w ) ` from ` w e. SP ` ."""
        Xq = f"q = {w}"
        h = pf.lem("breq2", A="q", B=w, C="p", R="<_")
        rs = pf.use(ctx, "rspcv", [wS], hyps=[h], x="q", A=w, B=SP,
                    ph="p <_ q", ps=f"p <_ {w}")
        return pf.mpd(pf.need(ctx, AQ), rs)

    Gj = pf.ext(Gp, "j e. ( 0 ..^ p )")
    jf = pf.need(Gj, "j e. ( 0 ..^ p )")
    jn = pf.put(Gj, "j e. NN0", pf.use(Gj, "elfzonn0", [jf], K="j", N="p"))
    jl = pf.use(Gj, "elfzolt2", [jf], K="j", M="0", N="p")
    Gh = pf.ext(Gj, HZ("j"))
    jS = pf.add("mpbir2and", [pf.nn0(Gh, "j"), pf.need(Gh, HZ("j")),
                              pf.a1i(Gh, elsp(Gh, "j"))], imp(Gh, f"j e. {SP}"))
    pj = minle(Gh, "j", jS)
    pje = pf.add("ex", [pj], imp(Gj, imp(HZ("j"), "p <_ j")))
    nl = pf.add("mpbid", [jl, pf.add("ltnled", [pf.real(Gj, "j"),
                                                pf.real(Gj, "p")],
                                     imp(Gj, "( j < p <-> -. p <_ j )"))],
                imp(Gj, "-. p <_ j"))
    mt = pf.add("mtod", [nl, pje], imp(Gj, f"-. {HZ('j')}"))
    nq = pf.add("neqned", [mt], imp(Gj, f"( H ` {CDs('j')} ) =/= 0"))
    T2 = pf.add("ralrimiva", [nq], imp(Gp, f"A. j e. ( 0 ..^ p ) ( H ` "
                                       f"{CDs('j')} ) =/= 0"))
    ex2 = pf.add("mpbid", [T1, h1at(Gp, CDs("p"))],
                 imp(Gp, f"E. y e. NN0 {CDs('p')} = ( LNum ` y )"))
    Gy0 = pf.ext(Gp, "y e. NN0")
    Gy = pf.ext(Gy0, f"{CDs('p')} = ( LNum ` y )")
    pl = minle(Gy, "l", pf.need(Gy, f"l e. {SP}"))
    lz = pf.add("sylibr", [pf.add("3jca", [pf.add("nn0zd", [pf.nn0(Gy, "p")],
                                                  imp(Gy, "p e. ZZ")),
                                           pf.add("nn0zd", [pf.nn0(Gy, "l")],
                                                  imp(Gy, "l e. ZZ")), pl],
                                  imp(Gy, "( p e. ZZ /\\ l e. ZZ /\\ "
                                      "p <_ l )")),
                           pf.lem("eluz2", N="l", M="p")],
                imp(Gy, "l e. ( ZZ>= ` p )"))
    it = pf.use(Gy, "lcditernf", [pf.nn0(Gy, "A"), pf.nn0(Gy, "p"), lz,
                pf.need(Gy, f"{CDs('p')} = ( LNum ` y )"),
                pf.use(Gy, "lnumnf", [pf.need(Gy, "y e. NN0")], N="y")],
                A="A", K="p", J="l", B="( LNum ` y )")
    mm = pf.add("eqtr3d", [pf.need(Gy, f"{CDs('l')} = ( LNum ` M )"), it],
                imp(Gy, "( LNum ` M ) = ( LNum ` y )"))
    my = pf.add("mpbid", [mm, pf.use(Gy, "lnum11", [pf.nn0(Gy, "M"),
                                                   pf.need(Gy, "y e. NN0")],
                                     M="M", N="y")], imp(Gy, "M = y"))
    o1 = pf.add("fveq2d", [pf.need(Gy, f"{CDs('p')} = ( LNum ` y )")],
                imp(Gy, f"( O ` {CDs('p')} ) = ( O ` ( LNum ` y ) )"))
    oy = pf.trans(Gy, [o1, h2at(Gy, "y")])
    res = pf.add("eqtr4d", [my, oy], imp(Gy, f"M = ( O ` {CDs('p')} )"))
    T3 = pf.mpd(ex2, pf.add("rexlimdva", [pf.add("ex", [res], imp(
        Gy0, imp(f"{CDs('p')} = ( LNum ` y )", f"M = ( O ` {CDs('p')} )")))],
        imp(Gp, imp(f"E. y e. NN0 {CDs('p')} = ( LNum ` y )",
                    f"M = ( O ` {CDs('p')} )"))))
    tri = pf.add("3jca", [T1, T2, T3], imp(Gp, TRI("p")))
    # congruence of the run condition from k to p
    Xk = "k = p"
    a = pf.add("fveq2", [], imp(Xk, f"{CDs('k')} = {CDs('p')}"))
    b = pf.add("fveq2d", [a], imp(Xk, f"( H ` {CDs('k')} ) = "
                                  f"( H ` {CDs('p')} )"))
    c = pf.add("eqeq1d", [b], imp(Xk, f"( {HZ('k')} <-> {HZ('p')} )"))
    d = pf.add("oveq2", [], imp(Xk, "( 0 ..^ k ) = ( 0 ..^ p )"))
    e = pf.add("raleqdv", [d], imp(Xk, f"( A. j e. ( 0 ..^ k ) ( H ` "
                                   f"{CDs('j')} ) =/= 0 <-> A. j e. ( 0 ..^ "
                                   f"p ) ( H ` {CDs('j')} ) =/= 0 )"))
    f = pf.add("fveq2d", [a], imp(Xk, f"( O ` {CDs('k')} ) = "
                                  f"( O ` {CDs('p')} )"))
    g2 = pf.add("eqeq2d", [f], imp(Xk, f"( M = ( O ` {CDs('k')} ) <-> M = "
                                   f"( O ` {CDs('p')} ) )"))
    ct = pf.add("3anbi123d", [c, e, g2], imp(Xk, f"( {TRI('k')} <-> "
                                             f"{TRI('p')} )"))
    rp = pf.use(Gp, "rspcev", [pN, tri], hyps=[ct], x="k", A="p", B="NN0",
                ph=TRI("k"), ps=TRI("p"))
    w1 = pf.add("rexlimdva", [pf.add("ex", [rp], imp(Gp0, imp(AQ, RHS)))],
                imp(G1, imp(WO, RHS)))
    w2 = pf.mpd(wo, w1)
    w3 = pf.add("rexlimdva", [pf.add("ex", [w2], imp(Gl0, imp(
        f"{CDs('l')} = ( LNum ` M )", RHS)))], imp(G0, imp(EL, RHS)))
    w4 = pf.mpd(e1, w3)
    fw = pf.add("ex", [w4], imp(C0, imp(LHS, RHS)))
    concl = imp(C0, f"( {LHS} <-> {RHS} )")
    q = pf.add("impbid", [fw, bw], concl)
    return T("lamrunlem",
             "A term ` A ` reduces to the Church numeral of ` M ` exactly "
             "when the iterates of the complete development ~ df-lcd from "
             "` A ` reach a term at which ` H ` is zero, and ` O ` decodes "
             "` M ` from the first such iterate, provided that ` H ` is zero "
             "exactly at the numerals and ` O ` decodes them.  By "
             "~ lbetanfcdb and ~ lcditernf .", concl, done(pf, C0, q, concl),
             hyps=[("h1", H1), ("h2", H2)],
             dv=["$d j k l p q u v x y $.", "$d j k l p q u v x y A $.",
                 "$d j k l p q u v x y H $.", "$d j k l p q u v x y M $.",
                 "$d j k l p q u v x y O $."])


lamrunlem = _lamrunlem()


IMAP = "( r e. NN0 |-> ( T LApp ( LNum ` r ) ) )"
IN = f"( {IMAP} ` n )"
RUN = (f"{{ <. n , m >. | ( ( n e. NN0 /\\ m e. NN0 ) /\\ E. k e. NN0 "
       f"{TRI('k', IN, 'm', ISN, DEC)} ) }}")
DVALL = ["$d a b c i j k l m n p q r u v x y z $.",
         "$d j k l m n p q r u v x y T $."]


def _lamfnrun():
    pf = Pf()
    C0 = "T e. NN0"
    tn = pf.put(C0, C0, pf.add("id", [], imp(C0, C0)))
    a = pf.use(C0, "lamfnval", [tn], T="T")
    C1 = f"( {C0} /\\ ( n e. NN0 /\\ m e. NN0 ) )"
    pf.parent[C1] = C0
    pf.put(C1, "n e. NN0", pf.add("simprl", [], imp(C1, "n e. NN0")))
    pf.put(C1, "m e. NN0", pf.add("simprr", [], imp(C1, "m e. NN0")))
    Xr = "r = n"
    i = pf.add("id", [], imp(Xr, Xr))
    h, b2 = pf.cong(Xr, parse("( T LApp ( LNum ` r ) )"), {"r": (i, "n")})
    iv = pf.add("fvmptd3", [pf.add("eqid", [], f"{IMAP} = {IMAP}"), h,
                            pf.nn0(C1, "n"), pf.a1i(C1, pf.add(
                                "ovex", [], f"{R(b2)} e. _V"))],
                imp(C1, f"{IN} = {R(b2)}"))
    in0 = pf.add("eqeltrd", [iv, pf.nn0(C1, b2)], imp(C1, f"{IN} e. NN0"))
    h1 = pf.lem("lnumisn", X="x")
    h2 = pf.lem("lnumdec", M="y")
    lr = pf.use(C1, "lamrunlem", [in0, pf.nn0(C1, "m")], hyps=[h1, h2],
                A=IN, M="m", H=ISN, O=DEC)
    br = pf.add("breq1d", [iv], imp(C1, f"( {IN} ( t* ` LBeta ) ( LNum ` m ) "
                                    f"<-> {R(b2)} ( t* ` LBeta ) ( LNum ` m ) "
                                    ")"))
    EXK = f"E. k e. NN0 {TRI('k', IN, 'm', ISN, DEC)}"
    bb = pf.add("bitr3d", [br, lr], imp(C1, f"( {R(b2)} ( t* ` LBeta ) "
                                        f"( LNum ` m ) <-> {EXK} )"))
    NM = "( n e. NN0 /\\ m e. NN0 )"
    p = pf.add("pm5.32da", [bb], imp(C0, f"( ( {NM} /\\ {R(b2)} ( t* ` LBeta "
                                     f") ( LNum ` m ) ) <-> ( {NM} /\\ {EXK} "
                                     ") )"))
    o = pf.add("opabbidv", [p], imp(C0, f"{{ <. n , m >. | ( {NM} /\\ "
                                    f"{R(b2)} ( t* ` LBeta ) ( LNum ` m ) ) }}"
                                    f" = {RUN}"))
    concl = imp(C0, f"( LamFn ` T ) = {RUN}")
    q = pf.add("eqtrd", [a, o], concl)
    return T("lamfnrun",
             "The function defined by a lambda term ` T ` is the partial "
             "function that runs the complete development ~ df-lcd on "
             "` ( T LApp ( LNum `` n ) ) ` until a Church numeral appears, "
             "tested with ~ primrecisn , and decodes it with ~ primrecdec .",
             concl, done(pf, C0, q, concl), dv=DVALL)


lamfnrun = _lamfnrun()


def _lamfnpartrec():
    pf = Pf()
    C0 = "T e. NN0"
    pf.put(C0, C0, pf.add("id", [], imp(C0, C0)))
    a = pf.use(C0, "lamfnrun", [pf.need(C0, C0)], T="T")
    ip = pf.prim(C0, "r", "( T LApp ( LNum ` r ) )")
    pr = pf.use(C0, "primrecrun", [pf.fnpr(C0, "LCd"),
                                   pf.a1i(C0, pf.lem("primrecisn")), ip,
                                   pf.a1i(C0, pf.lem("primrecdec"))],
                S="LCd", H=ISN, I=IMAP, O=DEC)
    concl = imp(C0, "( LamFn ` T ) e. PartRec")
    q = pf.add("eqeltrd", [a, pr], concl)
    return T("lamfnpartrec",
             "The function defined by a lambda term is partial recursive, by "
             "~ lamfnrun and ~ primrecrun .", concl, done(pf, C0, q, concl),
             dv=DVALL)


lamfnpartrec = _lamfnpartrec()


def _lamdefsspartrec():
    pf = Pf()
    a = pf.lem("lamfnpartrec", T="t")
    b = pf.lem("eleq1", A="f", B="( LamFn ` t )", C="PartRec")
    c = pf.add("syl5ibrcom", [a, b], "( t e. NN0 -> ( f = ( LamFn ` t ) -> "
               "f e. PartRec ) )")
    d = pf.add("rexlimiv", [c], "( E. t e. NN0 f = ( LamFn ` t ) -> "
               "f e. PartRec )")
    e = pf.lem("ellamdef", F="f")
    g = pf.add("sylbi", [e, d], "( f e. LamDef -> f e. PartRec )")
    concl = "LamDef C_ PartRec"
    q = pf.add("ssriv", [g], concl)
    return T("lamdefsspartrec",
             "Every lambda definable function is partial recursive.  This is "
             "one half of the equivalence of lambda definability and partial "
             "recursiveness; the other half is ~ primrecsslamdef for the "
             "primitive recursive functions.", concl, done(pf, "", q, concl),
             dv=["$d f t $."])


lamdefsspartrec = _lamdefsspartrec()
