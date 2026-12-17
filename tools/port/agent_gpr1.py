"""Coded syntax is primitive recursive:  pairing and unpairing of codes,
the term constructors, the semiterm test and the operations ` TBSh ` ,
` TSh ` and ` TSubst ` on terms are given by primitive recursive functions.
The proof engine (parse, Pf, cong, prim) is copied from agent_clampr.py and
extended with rules for the codes of terms."""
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
    k = text.find("  Coded syntax is primitive recursive\n")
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
# Bound variables of the decoders ~ prsynunp and ~ prsyncdec :  every
# theorem using them needs them distinct from each other and from every
# other variable.
INNER = ["i", "x", "y"]
GREEK = {"ph", "ps", "ch", "th", "ta", "et", "ze", "si", "rh", "mu", "la",
         "ka"}


def auto_dv(fs):
    ts = set()
    for f in fs:
        ts |= set(norm(MACX(f)).split())
    if "inf" not in ts:
        return []
    vs = {t for t in ts if (len(t) == 1 and t.isalpha()) or t in GREEK}
    inner = [v for v in INNER if v in vs]
    if len(inner) == 0:
        return []
    out = [f"$d {' '.join(inner)} $."] if len(inner) > 1 else []
    for v in sorted(vs - set(inner)):
        out.append(f"$d {' '.join(inner)} {v} $.")
    return out


def MACX(f):
    """Expands macros."""
    return " ".join(MAC.get(t, t) for t in f.split())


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
                                                 "hyp", "ab", "abc"] + [
                "uardedsubstitution"] + [
                "x" * k for k in range(4, 30)]:
            n2 = n + extra
            if extra == "uardedsubstitution":
                n2 = "guardedsubstitution"
            lines = textwrap.wrap(
                f"{label}.{n2} $e |- {norm(h)} $.", 75,
                break_long_words=False, break_on_hyphens=False)
            if all(len(x) <= 73 for x in lines[1:]):
                break
        ren[n] = n2
        hy.append((n2, "|- " + norm(h)))
    out = [(st[0], st[1], " ".join(ren.get(r, r) for r in st[2].split()))
           + tuple(st[3:]) for st in out]
    dv = list(dv) + auto_dv([concl] + [h for _, h in hyps] +
                            [st[3] for st in out if len(st) > 3])
    th = dict(
        label=label, lean=None, text=text, hyps=hy,
        concl="|- " + norm(concl), steps=out, dvlines=dv,
    )
    OWN[label] = norm(concl)
    for n, h in hyps:
        OWN[f"{label}.{n}"] = norm(h)
    ALL.append(th)
    return th


# ---------------------------------------------------------------------------
# Proof builder.
# ---------------------------------------------------------------------------
DIG = {"0": "0nn0", "1": "1nn0", "2": "2nn0", "3": "3nn0", "4": "4nn0",
       "5": "5nn0", "0n": "tczeronn0", "1n": "tconenn0"}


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
                   "BVar": ("tcbvarcl", "A"), "FVar": ("tcfvarcl", "A")}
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
            if R(F) in self.fns or R(F) in FNS:
                return self.use(ctx, "primrecfvcl", [self.fnpr(ctx, F),
                                self.nn0(ctx, A)], F=R(F), N=R(A))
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
            two = {"NPair": "npaircl", "+n": "tcplncl", ".n": "tcmuncl",
                   "NCNth": "ncnthcl"}
            if o in two:
                v = ("N", "I") if o == "NCNth" else ("A", "B")
                return self.use(ctx, two[o], [self.nn0(ctx, a),
                                self.nn0(ctx, b)], **{v[0]: R(a), v[1]: R(b)})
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
        elif r == "e.":
            refs = ("eleq1d", "eleq2d", "eleq12d")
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
                   "NCPair": "primrecmptpair", "NPair": "prsynmptnpair",
                   "+n": "prsynmptpln", ".n": "prsynmptmun",
                   "NCNth": "primrecmptncnth"}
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
FNS = {}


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

HSF = ("seq 0 ( ( u e. _V , v e. _V |-> ( ( F ` ( v - 1 ) ) NCPair u ) ) , "
       "( _I |` NN0 ) )")
MAC["@HSF"] = HSF

def look(N, HH, J):
    """The guarded lookup of ~ covlook in the history ` HH ` before ` N ` ."""
    return ("if", ("rel", "<", J, N),
            ("op", HH, "NCNth", ("op", ("op", N, "-", "1"), "-", J)), "0")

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



# ===========================================================================
# Pairing and the term constructors.
# ===========================================================================
def mptop_thm(label, text, op, val, expr):
    """` ( x e. NN0 |-> ( A op B ) ) ` is primitive recursive for mappings
    ` A ` and ` B ` , from the value lemma ` val ` giving ` expr ` ."""
    C0 = f"( {PRM('x', 'A')} /\\ {PRM('x', 'B')} )"
    pf = Pf()
    pf.dep = {"A", "B"}
    a = pf.add("simpl", [], imp(C0, PRM("x", "A")))
    b = pf.add("simpr", [], imp(C0, PRM("x", "B")))
    X = "n e. NN0"
    pf.put(X, X, pf.add("id", [], imp(X, X)))
    n1, n2 = "( NC1st ` n )", "( NC2nd ` n )"
    l1 = pf.use(X, val, [pf.nn0(X, n1), pf.nn0(X, n2)], A=n1, B=n2)
    body = expr(n1, n2)
    M1 = f"( n e. NN0 |-> ( {n1} {op} {n2} ) )"
    M2 = f"( n e. NN0 |-> {body} )"
    l5 = pf.add("mpteq2ia", [l1], f"{M1} = {M2}")
    l6 = pf.prim(C0, "n", body)
    l7 = pf.add("eqeltrid", [l5, l6], imp(C0, f"{M1} e. PrimRec"))
    q = pf.use(C0, "primrecmptop", [l7, a, b], n="n", x="x", A="A", B="B",
               F=op)
    concl = imp(C0, PRM("x", f"( A {op} B )"))
    return T(label, text, concl, done(pf, C0, q, concl),
             dv=["$d n x $.", "$d n A $.", "$d n B $."])


prsynmptnpair = mptop_thm(
    "prsynmptnpair",
    "The pairing ` NPair ` of two primitive recursive functions given by "
    "mappings is primitive recursive:  it is the polynomial ~ npairval .",
    "NPair", "npairval",
    lambda a, b: f"( ( ( {a} + {b} ) x. ( {a} + {b} ) ) + {b} )")


def closed_prim(label, text, v, body, dv=()):
    """` ( v e. NN0 |-> body ) e. PrimRec ` by the engine."""
    pf = Pf()
    p = pf.prim("T.", v, body)
    concl = PRM(v, R(T_(body)))
    q = pf.add("mptru", [p], concl)
    return T(label, text, concl, done(pf, "", q, concl), dv=dv)


prsynnpairpr = closed_prim(
    "prsynnpairpr",
    "The pairing ` NPair ` of the two components of the Cantor pairing is "
    "primitive recursive, so ` NPair ` is a primitive recursive function of "
    "two arguments.", "x", "( ( NC1st ` x ) NPair ( NC2nd ` x ) )")


def df_prim(label, text, df, F, v, body):
    """` F e. PrimRec ` from a definition ` F = ( v e. NN0 |-> body ) ` ."""
    pf = Pf()
    p = pf.prim("T.", v, body)
    p2 = pf.add("mptru", [p], PRM(v, body))
    d = pf.lem(df)
    concl = f"{F} e. PrimRec"
    q = pf.add("eqeltri", [d, p2], concl)
    FNS[F] = label
    return T(label, text, concl, done(pf, "", q, concl))


prsynbvarpr = df_prim(
    "prsynbvarpr", "The constructor ` BVar ` of bound variables of terms is "
    "a primitive recursive function.", "df-bvar", "BVar", "x",
    "( ( 0 NPair x ) + 1 )")
prsynfvarpr = df_prim(
    "prsynfvarpr", "The constructor ` FVar ` of free variables of terms is "
    "a primitive recursive function.", "df-fvar", "FVar", "x",
    "( ( 1 NPair x ) + 1 )")

prsynmptpln = mptop_thm(
    "prsynmptpln",
    "The sum ` +n ` of two primitive recursive functions given by mappings "
    "is primitive recursive, by ~ tcplnval and ~ prsynmptnpair .",
    "+n", "tcplnval", lambda a, b: f"( ( 4 NPair ( {a} NPair {b} ) ) + 1 )")
prsynmptmun = mptop_thm(
    "prsynmptmun",
    "The product ` .n ` of two primitive recursive functions given by "
    "mappings is primitive recursive, by ~ tcmunval and ~ prsynmptnpair .",
    ".n", "tcmunval", lambda a, b: f"( ( 5 NPair ( {a} NPair {b} ) ) + 1 )")

prsynbvarmpt = closed_prim(
    "prsynbvarmpt", "The constructor ` BVar ` in mapping form is primitive "
    "recursive.", "x", "( BVar ` x )")
prsynfvarmpt = closed_prim(
    "prsynfvarmpt", "The constructor ` FVar ` in mapping form is primitive "
    "recursive.", "x", "( FVar ` x )")
prsynplnpr = closed_prim(
    "prsynplnpr", "The constructor ` +n ` of sums of terms, as a function of "
    "the Cantor pair of its two arguments, is primitive recursive.", "x",
    "( ( NC1st ` x ) +n ( NC2nd ` x ) )")
prsynmunpr = closed_prim(
    "prsynmunpr", "The constructor ` .n ` of products of terms, as a "
    "function of the Cantor pair of its two arguments, is primitive "
    "recursive.", "x", "( ( NC1st ` x ) .n ( NC2nd ` x ) )")


def pairsimp(pf, ctx, t, pairs):
    """Rewrites ` ( NC1st ` ( a NCPair b ) ) ` to ` a ` and likewise for
    ` NC2nd ` , for the listed pairs (outermost first).  From
    agent_clampr.py."""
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


def vex(pf, t):
    """A closed step ` t e. _V ` ."""
    f = f"{R(t)} e. _V"
    if t in ("0", "1"):
        return pf.add({"0": "c0ex", "1": "1ex"}[t], [], f)
    if isinstance(t, tuple) and t[0] == "if":
        return pf.add("ifex", [vex(pf, t[2]), vex(pf, t[3])], f)
    if isinstance(t, tuple) and t[0] == "fv":
        return pf.add("fvex", [], f)
    if isinstance(t, tuple) and t[0] == "op":
        return pf.add("ovex", [], f)
    raise ValueError(f"no set fact for {R(t)}")


def fvmap(pf, ctx, M, v, body, arg, Fn=None, hyp=None):
    """` ( ctx -> ( M ` arg ) = body(arg) ) ` for ` M = ( v e. NN0 |-> body ) `
    by ~ fvmptd3 ; returns (step, value)."""
    X = f"{v} = {R(T_(arg))}"
    i = pf.add("id", [], imp(X, X))
    h, b2 = pf.cong(X, T_(body), {v: (i, T_(arg))})
    if isinstance(b2, tuple) and b2[0] == "if":
        vx = pf.a1i(ctx, vex(pf, b2))
    elif isinstance(b2, tuple) and b2[0] == "fv":
        vx = pf.a1i(ctx, pf.add("fvex", [], f"{R(b2)} e. _V"))
    elif isinstance(b2, tuple) and b2[0] == "op":
        vx = pf.a1i(ctx, pf.add("ovex", [], f"{R(b2)} e. _V"))
    else:
        vx = pf.add("elexd", [pf.nn0(ctx, b2)], imp(ctx, f"{R(b2)} e. _V"))
    s = pf.add("fvmptd3", [hyp or pf.add("eqid", [], f"{M} = {M}"), h,
                           pf.nn0(ctx, arg), vx],
               imp(ctx, f"( {Fn or M} ` {R(T_(arg))} ) = {R(b2)}"))
    return s, b2


# ===========================================================================
# Unpairing by bounded search.
# ===========================================================================
def BMN(F0):
    return (f"( n e. NN0 |-> inf ( ( {{ i e. ( 0 ..^ ( NC2nd ` n ) ) | ( {F0} "
            f"` ( ( NC1st ` n ) NCPair i ) ) = 0 }} u. {{ ( NC2nd ` n ) }} ) , "
            "RR , < ) )")


class Search:
    """The least ` i ` below the bound ` K(v) ` with ` v = rhs(i) ` , or the
    bound if there is none."""

    def __init__(self, name, v, K, rhs):
        self.name, self.v, self.K, self.rhs = name, v, K, rhs
        self.F0b = f"if ( ( NC1st ` z ) = {rhs('( NC2nd ` z )')} , 0 , 1 )"
        self.F0 = f"( z e. NN0 |-> {self.F0b} )"
        self.BM = BMN(self.F0)
        self.M = (f"( {v} e. NN0 |-> inf ( ( {{ i e. ( 0 ..^ {K(v)} ) | {v} = "
                  f"{rhs('i')} }} u. {{ {K(v)} }} ) , RR , < ) )")
        self.MB = f"( {v} e. NN0 |-> ( {self.BM} ` ( {v} NCPair {K(v)} ) ) )"
        MAC["@" + name] = norm(self.M)
        MAC["@" + name + "F0"] = norm(self.F0)
        MAC["@" + name + "BM"] = norm(self.BM)

    def inf(self, Y, F=True):
        K = self.K(Y)
        if F:
            return (f"inf ( ( {{ i e. ( 0 ..^ {K} ) | ( {self.F0} ` ( {Y} "
                    f"NCPair i ) ) = 0 }} u. {{ {K} }} ) , RR , < )")
        return (f"inf ( ( {{ i e. ( 0 ..^ {K} ) | {Y} = {self.rhs('i')} }} u. "
                f"{{ {K} }} ) , RR , < )")

    def f0val(self, label, text):
        pf = Pf()
        C0 = "( A e. NN0 /\\ I e. NN0 )"
        pf.put(C0, "A e. NN0", pf.add("simpl", [], imp(C0, "A e. NN0")))
        pf.put(C0, "I e. NN0", pf.add("simpr", [], imp(C0, "I e. NN0")))
        a, b2 = fvmap(pf, C0, self.F0, "z", self.F0b, "( A NCPair I )")
        st, b3 = pairsimp(pf, C0, b2, [("A", "I")])
        e = pf.trans(C0, [a] + st)
        FV = f"( {self.F0} ` ( A NCPair I ) )"
        e2 = pf.add("eqeq1d", [e], imp(C0, f"( {FV} = 0 <-> {R(b3)} = 0 )"))
        e3 = pf.use(C0, "prlemifz01", ph=R(b3[1]))
        q = pf.add("bitrd", [e2, e3], imp(C0, f"( {FV} = 0 <-> {R(b3[1])} )"))
        concl = imp(C0, f"( {FV} = 0 <-> A = {self.rhs('I')} )")
        self.L1 = label
        return T(label, text, concl, done(pf, C0, q, concl),
                 dv=["$d z A $.", "$d z I $."])

    def eqmpt(self, label, text):
        pf = Pf()
        v = self.v
        X = f"{v} e. NN0"
        pf.put(X, X, pf.add("id", [], imp(X, X)))
        K = self.K(v)
        a = pf.use(X, "prlembminval", [pf.nn0(X, v), pf.nn0(X, K)], A=v,
                   K=K, F=self.F0)
        Xi = pf.ext(X, f"i e. ( 0 ..^ {K} )")
        ni = pf.put(Xi, "i e. NN0", pf.use(Xi, "elfzonn0", [pf.need(
            Xi, f"i e. ( 0 ..^ {K} )")], K="i", N=K))
        b = pf.use(Xi, self.L1, [pf.nn0(Xi, v), ni], A=v, I="i")
        rb = lambda c: f"{{ i e. ( 0 ..^ {K} ) | {c} }}"
        FC = f"( {self.F0} ` ( {v} NCPair i ) ) = 0"
        c = pf.add("rabbidva", [b], imp(X, f"{rb(FC)} = {rb(v + ' = ' + self.rhs('i'))}"))
        d = pf.add("uneq1d", [c], imp(X, f"( {rb(FC)} u. {{ {K} }} ) = ( "
                                      f"{rb(v + ' = ' + self.rhs('i'))} u. "
                                      f"{{ {K} }} )"))
        e = pf.add("infeq1d", [d], imp(X, f"{self.inf(v)} = "
                                       f"{self.inf(v, False)}"))
        f = pf.comm(pf.trans(X, [a, e]))
        concl = f"{self.M} = {self.MB}"
        q = pf.add("mpteq2ia", [f], concl)
        self.L2 = label
        return T(label, text, concl, done(pf, "", q, concl),
                 dv=[f"$d i n z {v} $."])

    def primrec(self, label, text):
        pf = Pf()
        f0 = pf.add("mptru", [pf.prim("T.", "z", self.F0b)],
                    f"{self.F0} e. PrimRec")
        bm = pf.add("ax-mp", [f0, pf.lem("primrecbmin", F=self.F0)],
                    f"{self.BM} e. PrimRec")
        pf.fns[norm(self.BM)] = bm
        v = self.v
        p = pf.add("mptru", [pf.prim("T.", v, f"( @{self.name}BM ` ( {v} "
                                     f"NCPair {self.K(v)} ) )")],
                   f"{self.MB} e. PrimRec")
        concl = f"{self.M} e. PrimRec"
        q = pf.add("eqeltri", [pf.lem(self.L2), p], concl)
        FNS[norm(self.M)] = label
        return T(label, text, concl, done(pf, "", q, concl),
                 dv=[f"$d i n z {v} $."])

    def value(self, label, text, va, vb, Y, bound, inj):
        """` ( ( va e. NN0 /\\ vb e. NN0 ) -> ( M ` Y ) = ( va NCPair vb ) ) `
        where ` bound(pf, C0) ` proves ` C < K(Y) ` and ` inj(pf, ctx, j) `
        proves ` ( ctx -> ( Y = rhs(j) -> ( va = .. /\\ vb = .. ) ) ) ` ."""
        pf = Pf()
        C0 = f"( {va} e. NN0 /\\ {vb} e. NN0 )"
        pf.put(C0, f"{va} e. NN0", pf.add("simpl", [], imp(C0, f"{va} e. NN0")))
        pf.put(C0, f"{vb} e. NN0", pf.add("simpr", [], imp(C0, f"{vb} e. NN0")))
        C = f"( {va} NCPair {vb} )"
        KY = self.K(Y)
        d1 = pf.a1i(C0, pf.add("fveq1i", [pf.lem(self.L2)],
                               f"( {self.M} ` {Y} ) = ( {self.MB} ` {Y} )"))
        d2, _ = fvmap(pf, C0, self.MB, self.v,
                      f"( {self.BM} ` ( {self.v} NCPair {self.K(self.v)} ) )",
                      Y)
        d3 = pf.use(C0, "prlembminval", [pf.nn0(C0, Y), pf.nn0(C0, KY)], A=Y,
                    K=KY, F=self.F0)
        lt = bound(pf, C0)
        q3 = pf.add("ltled", [pf.real(C0, C), pf.real(C0, KY), lt],
                    imp(C0, f"{C} <_ {KY}"))
        f1 = pf.use(C0, self.L1, [pf.nn0(C0, Y), pf.nn0(C0, C)], A=Y, I=C)
        st, r2 = pairsimp(pf, C0, T_(self.rhs(C)), [(va, vb)])
        assert R(r2) == norm(Y), (R(r2), Y)
        yr = pf.comm(pf.trans(C0, st))
        f2 = pf.add("mpbird", [yr, f1], imp(
            C0, f"( {self.F0} ` ( {Y} NCPair {C} ) ) = 0"))
        q4 = pf.add("a1d", [f2], imp(C0, f"( {C} < {KY} -> ( {self.F0} ` ( {Y} "
                                         f"NCPair {C} ) ) = 0 )"))
        Cj = pf.ext(C0, f"j e. ( 0 ..^ {C} )")
        jf = pf.need(Cj, f"j e. ( 0 ..^ {C} )")
        jn = pf.put(Cj, "j e. NN0", pf.use(Cj, "elfzonn0", [jf], K="j", N=C))
        jl = pf.use(Cj, "elfzolt2", [jf], K="j", M="0", N=C)
        ne = pf.add("neneqd", [pf.add("ltned", [pf.real(Cj, "j"), jl],
                                      imp(Cj, f"j =/= {C}"))],
                    imp(Cj, f"-. j = {C}"))
        g1 = pf.use(Cj, self.L1, [pf.nn0(Cj, Y), jn], A=Y, I="j")
        h1 = inj(pf, Cj, "j")
        cj = split_imp(split_imp(pf.F[h1])[1])[1]
        Cj2 = pf.ext(Cj, cj)
        c = pf.need(Cj2, cj)
        p1, p2 = split_conj(cj)
        k1 = pf.add("simpld", [c], imp(Cj2, p1))
        k2 = pf.add("simprd", [c], imp(Cj2, p2))
        k3 = pf.add("oveq12d", [k1, k2], imp(
            Cj2, f"{C} = ( ( NC1st ` j ) NCPair ( NC2nd ` j ) )"))
        k4 = pf.use(Cj2, "ncpair1st2nd", [pf.nn0(Cj2, "j")], N="j")
        k5 = pf.comm(pf.trans(Cj2, [k3, k4]))
        k6 = pf.add("ex", [k5], imp(Cj, f"( {cj} -> j = {C} )"))
        k7 = pf.add("syld", [h1, k6], imp(Cj, f"( {Y} = {self.rhs('j')} -> "
                                          f"j = {C} )"))
        FJ = f"( {self.F0} ` ( {Y} NCPair j ) ) = 0"
        k8 = pf.add("sylbid", [g1, k7], imp(Cj, f"( {FJ} -> j = {C} )"))
        q5 = pf.add("mtod", [ne, k8], imp(Cj, f"-. {FJ}"))
        d4 = pf.add("prlembmineq", [pf.nn0(C0, KY), pf.nn0(C0, C), q3, q4, q5],
                    imp(C0, f"{self.inf(Y)} = {C}"))
        q = pf.trans(C0, [d1, d2, d3, d4])
        concl = imp(C0, f"( {self.M} ` {Y} ) = {C}")
        return T(label, text, concl, done(pf, C0, q, concl),
                 dv=[f"$d i j n z {self.v} {va} $.",
                     f"$d i j n z {self.v} {vb} $."])


def npair_bound(Y, a, b, gt_a, gt_b, K1):
    """` ( a NCPair b ) < ( K1 NCPair K1 ) ` from ` a < K1 ` , ` b < K1 ` ."""
    def f(pf, C0):
        la, lb = gt_a(pf, C0), gt_b(pf, C0)
        l1 = pf.mpd(la, pf.use(C0, "ncpairlt1", [pf.nn0(C0, a), pf.nn0(C0, b),
                    pf.nn0(C0, K1)], A=a, B=b, C=K1))
        l2 = pf.mpd(lb, pf.use(C0, "ncpairlt2", [pf.nn0(C0, K1),
                    pf.nn0(C0, b), pf.nn0(C0, K1)], A=K1, B=b, C=K1))
        return pf.add("lttrd", [pf.real(C0, f"( {a} NCPair {b} )"),
                                pf.real(C0, f"( {K1} NCPair {b} )"),
                                pf.real(C0, f"( {K1} NCPair {K1} )"), l1, l2],
                      imp(C0, f"( {a} NCPair {b} ) < ( {K1} NCPair {K1} )"))
    return f


UNP = Search("UNP", "y", lambda v: f"( ( {v} + 1 ) NCPair ( {v} + 1 ) )",
             lambda i: f"( ( NC1st ` {i} ) NPair ( NC2nd ` {i} ) )")
CDEC = Search("CDEC", "x", lambda v: f"( {v} NCPair {v} )",
              lambda i: f"( ( ( NC1st ` {i} ) NPair ( NC2nd ` {i} ) ) + 1 )")

UNP.f0val("prsynunplem1", "Lemma for ~ prsynunp :  the test used in the "
          "bounded search for the inverse of ` NPair ` .")
UNP.eqmpt("prsynunplem2", "Lemma for ~ prsynunp :  the inverse search of "
          "` NPair ` as an instance of the bounded minimization "
          "~ primrecbmin .")
UNP.primrec("prsynunp", "Unpairing of ` NPair ` by bounded search:  the "
            "least ` i ` below ` ( ( y + 1 ) NCPair ( y + 1 ) ) ` whose "
            "components have ` y ` as their ` NPair ` pair, or the bound if "
            "there is none, is primitive recursive.  Its value at a pair is "
            "given by ~ prsynunpval .")


def _lt1(pf, C0, a, b, which):
    Y = f"( {a} NPair {b} )"
    le = pf.use(C0, "npairge1" if which == 1 else "npairge2",
                [pf.nn0(C0, a), pf.nn0(C0, b)], A=a, B=b)
    x = a if which == 1 else b
    bi = pf.use(C0, "nn0leltp1", [pf.nn0(C0, x), pf.nn0(C0, Y)], M=x, N=Y)
    return pf.add("mpbid", [le, bi], imp(C0, f"{x} < ( {Y} + 1 )"))


def _inj_np(pf, ctx, j):
    Y = "( A NPair B )"
    b = pf.use(ctx, "npairopth", [pf.nn0(ctx, "A"), pf.nn0(ctx, "B"),
               pf.nn0(ctx, f"( NC1st ` {j} )"), pf.nn0(ctx, f"( NC2nd ` {j} )")],
               A="A", B="B", C=f"( NC1st ` {j} )", D=f"( NC2nd ` {j} )")
    return pf.add("biimpd", [b], imp(ctx, f"( {Y} = {UNP.rhs(j)} -> ( A = ( "
                                     f"NC1st ` {j} ) /\\ B = ( NC2nd ` {j} ) )"
                                     " )"))


UNP.value("prsynunpval", "The unpairing ~ prsynunp at the pair "
          "` ( A NPair B ) ` is the Cantor pair of ` A ` and ` B ` .",
          "A", "B", "( A NPair B )",
          npair_bound("( A NPair B )", "A", "B",
                      lambda pf, c: _lt1(pf, c, "A", "B", 1),
                      lambda pf, c: _lt1(pf, c, "A", "B", 2),
                      "( ( A NPair B ) + 1 )"), _inj_np)


def _inj_code(pf, ctx, j):
    Y = "( ( T NPair A ) + 1 )"
    c1, c2 = f"( NC1st ` {j} )", f"( NC2nd ` {j} )"
    b = pf.use(ctx, "npaircodeeq", [pf.nn0(ctx, "T"), pf.nn0(ctx, "A"),
               pf.nn0(ctx, c1), pf.nn0(ctx, c2)], T="T", A="A", U=c1, C=c2)
    return pf.add("biimpd", [b], imp(ctx, f"( {Y} = {CDEC.rhs(j)} -> ( T = "
                                     f"{c1} /\\ A = {c2} ) )"))


CDEC.f0val("prsyncdeclem1", "Lemma for ~ prsyncdec :  the test used in the "
           "bounded search for the inverse of the coding of tagged codes.")
CDEC.eqmpt("prsyncdeclem2", "Lemma for ~ prsyncdec :  the decoding search "
           "as an instance of the bounded minimization ~ primrecbmin .")
CDEC.primrec("prsyncdec", "Decoding of tagged codes by bounded search:  the "
             "least ` i ` below ` ( x NCPair x ) ` whose components ` t ` "
             "and ` a ` give ` x = ( ( t NPair a ) + 1 ) ` , or the bound "
             "if there is none, is primitive recursive.  At a code it is the "
             "Cantor pair of the tag and the argument, ~ prsyncdecval .")
CDEC.value("prsyncdecval", "The decoding ~ prsyncdec at the code "
           "` ( ( T NPair A ) + 1 ) ` is the Cantor pair of the tag ` T ` "
           "and the argument ` A ` .",
           "T", "A", "( ( T NPair A ) + 1 )",
           npair_bound("( ( T NPair A ) + 1 )", "T", "A",
                       lambda pf, c: pf.use(c, "npaircodegt1", [
                           pf.nn0(c, "T"), pf.nn0(c, "A")], T="T", A="A"),
                       lambda pf, c: pf.use(c, "npaircodegt", [
                           pf.nn0(c, "T"), pf.nn0(c, "A")], T="T", A="A"),
                       "( ( T NPair A ) + 1 )"), _inj_code)

CONVAL = {"BVar": ("tcbvarval", 1, "0"), "FVar": ("tcfvarval", 1, "1"),
          "+n": ("tcplnval", 2, "4"), ".n": ("tcmunval", 2, "5")}


def simp(pf, ctx, t):
    """Bottom-up rewriting of decoders at codes:  returns (steps, t') with
    the steps chaining ` t = t' ` ."""
    if isinstance(t, str):
        return [], t
    steps, repl = [], {}
    subs = []
    for k in range(1, len(t)):
        if isinstance(t[k], tuple) and t[k][0] == "rel":
            subs += [t[k][2], t[k][3]]
        elif isinstance(t[k], tuple) and t[k][0] in ("fv", "op", "if"):
            subs.append(t[k])
    for x in subs:
        if isinstance(x, tuple):
            st, new = simp(pf, ctx, x)
            if st:
                repl[x] = (pf.trans(ctx, st), new)
    if repl:
        s, t = pf.cong(ctx, t, repl)
        steps.append(s)
    st, t = simp_top(pf, ctx, t)
    return steps + st, t


def simp_top(pf, ctx, t):
    if t[0] != "fv":
        return [], t
    F, X = t[1], t[2]
    if F == "@CDEC":
        st = []
        if X in ("0n", "1n"):
            X2 = ("op", ("op", {"0n": "2", "1n": "3"}[X], "NPair", "0"), "+",
                  "1")
            d = pf.a1i(ctx, pf.lem({"0n": "df-zeron", "1n": "df-onen"}[X]))
            st.append(pf.add("fveq2d", [d], imp(ctx, f"{R(t)} = "
                                                f"{R(('fv', '@CDEC', X2))}")))
            X = X2
        elif isinstance(X, tuple) and (X[0] == "fv" and X[1] in CONVAL or
                                       X[0] == "op" and X[2] in CONVAL):
            op = X[1] if X[0] == "fv" else X[2]
            lab, n, tag = CONVAL[op]
            if n == 1:
                d = pf.use(ctx, lab, [pf.nn0(ctx, X[2])], A=R(X[2]))
                X2 = ("op", ("op", tag, "NPair", X[2]), "+", "1")
            else:
                d = pf.use(ctx, lab, [pf.nn0(ctx, X[1]), pf.nn0(ctx, X[3])],
                           A=R(X[1]), B=R(X[3]))
                X2 = ("op", ("op", tag, "NPair", ("op", X[1], "NPair", X[3])),
                      "+", "1")
            st.append(pf.add("fveq2d", [d], imp(ctx, f"{R(t)} = "
                                                f"{R(('fv', '@CDEC', X2))}")))
            X = X2
        if (isinstance(X, tuple) and X[0] == "op" and X[2] == "+" and
                X[3] == "1" and isinstance(X[1], tuple) and
                X[1][0] == "op" and X[1][2] == "NPair"):
            a, b = X[1][1], X[1][3]
            st.append(pf.use(ctx, "prsyncdecval", [pf.nn0(ctx, a),
                                                    pf.nn0(ctx, b)],
                             T=R(a), A=R(b)))
            return st, ("op", a, "NCPair", b)
        return [], t
    if F == "@UNP" and isinstance(X, tuple) and X[0] == "op" and \
            X[2] == "NPair":
        a, b = X[1], X[3]
        return [pf.use(ctx, "prsynunpval", [pf.nn0(ctx, a), pf.nn0(ctx, b)],
                       A=R(a), B=R(b))], ("op", a, "NCPair", b)
    if F in ("NC1st", "NC2nd") and isinstance(X, tuple) and X[0] == "op" \
            and X[2] == "NCPair":
        a, b = X[1], X[3]
        lab = "nc1stpair" if F == "NC1st" else "nc2ndpair"
        return [pf.use(ctx, lab, [pf.nn0(ctx, a), pf.nn0(ctx, b)], A=R(a),
                       B=R(b))], a if F == "NC1st" else b
    return [], t


def ctx_vars(pf, vs):
    """The context ` ( v1 e. NN0 /\\ ... ) ` with its members registered."""
    C0 = "( " + " /\\ ".join(f"{v} e. NN0" for v in vs) + " )"
    if len(vs) == 1:
        C0 = f"{vs[0]} e. NN0"
        pf.put(C0, C0, pf.add("id", [], imp(C0, C0)))
        return C0
    refs = ["simpl", "simpr"] if len(vs) == 2 else ["simp1", "simp2", "simp3"]
    for v, r in zip(vs, refs):
        pf.put(C0, f"{v} e. NN0", pf.add(r, [], imp(C0, f"{v} e. NN0")))
    return C0


def eval_thm(label, text, vs, lhs, rhs=None, dv=()):
    """` ( ctx -> lhs = rhs ) ` by ~ simp ."""
    pf = Pf()
    C0 = ctx_vars(pf, vs)
    st, t2 = simp(pf, C0, T_(lhs))
    if rhs is not None:
        assert R(t2) == norm(R(T_(rhs))), (R(t2), rhs)
    q = pf.trans(C0, st)
    concl = imp(C0, f"{R(T_(lhs))} = {R(t2)}")
    return T(label, text, concl, done(pf, C0, q, concl), dv=dv)


CODE2 = "( ( T NPair A ) + 1 )"
CODE3 = "( ( T NPair ( A NPair B ) ) + 1 )"
TAGX = lambda c: f"( NC1st ` ( @CDEC ` {c} ) )"
ARGX = lambda c: f"( NC2nd ` ( @CDEC ` {c} ) )"
FSTX = lambda c: f"( NC1st ` ( @UNP ` ( NC2nd ` ( @CDEC ` {c} ) ) ) )"
SNDX = lambda c: f"( NC2nd ` ( @UNP ` ( NC2nd ` ( @CDEC ` {c} ) ) ) )"

eval_thm("prsyntagcode", "The tag of a code, computed from the decoding "
         "~ prsyncdec .", ["T", "A"], TAGX(CODE2), "T")
eval_thm("prsynargcode", "The argument of a code, computed from the "
         "decoding ~ prsyncdec .", ["T", "A"], ARGX(CODE2), "A")
eval_thm("prsynfstcode", "The first component of a pair argument of a code, "
         "computed from the decodings ~ prsyncdec and ~ prsynunp .",
         ["T", "A", "B"], FSTX(CODE3), "A")
eval_thm("prsynsndcode", "The second component of a pair argument of a "
         "code, computed from the decodings ~ prsyncdec and ~ prsynunp .",
         ["T", "A", "B"], SNDX(CODE3), "B")

for _l, _f, _w in [("prsyntagpr", TAGX, "tag"), ("prsynargpr", ARGX,
                   "argument"), ("prsynfstpr", FSTX, "first component of "
                   "the pair argument"), ("prsynsndpr", SNDX,
                   "second component of the pair argument")]:
    closed_prim(_l, f"The {_w} of a code is given by a primitive recursive "
                "function, see ~ prsyntagcode , ~ prsynargcode , "
                "~ prsynfstcode and ~ prsynsndcode .", "c", _f("c"))


def quant_ctx(pf, C0, vs):
    """Extends ` C0 ` by ` ( v1 e. NN0 /\\ ... ) ` , registering members."""
    conj = "( " + " /\\ ".join(f"{v} e. NN0" for v in vs) + " )"
    C2 = pf.ext(C0, conj)
    c = pf.need(C2, conj)
    refs = (["simpld", "simprd"] if len(vs) == 2 else
            ["simp1d", "simp2d", "simp3d"])
    for v, r in zip(vs, refs):
        pf.put(C2, f"{v} e. NN0", pf.add(r, [c], imp(C2, f"{v} e. NN0")))
    return C2, conj


def ralbids(pf, X, vs, s):
    """Wraps ` ( X -> ( ps <-> ch ) ) ` in ` A. v e. NN0 ` for ` vs ` ."""
    for v in reversed(vs):
        a, b = split_imp(pf.F[s])[1][2:-2].split(" <-> ")
        s = pf.add("ralbidv", [s], imp(X, f"( A. {v} e. NN0 {a} <-> "
                                          f"A. {v} e. NN0 {b} )"))
    return s


def exists_thm(label, text, prlabel, body, vs, code, rhs):
    """` E. f e. PrimRec A. vs ( f ` code ) = rhs ` with the witness
    ` ( c e. NN0 |-> body ) ` ."""
    pf = Pf()
    M = R(T_(f"( c e. NN0 |-> {body('c')} )"))
    C0 = ctx_vars(pf, vs)
    v1, b2 = fvmap(pf, C0, M, "c", T_(body("c")), code)
    st, t2 = simp(pf, C0, b2)
    assert R(t2) == rhs, (R(t2), rhs)
    e = pf.trans(C0, [v1] + st)
    Q = "A. " + " A. ".join(f"{v} e. NN0" for v in vs)
    rg = pf.add({2: "rgen2", 3: "rgen3"}[len(vs)], [e],
                f"{Q} ( {M} ` {R(T_(code))} ) = {rhs}")
    X = f"f = {M}"
    s1 = pf.add("fveq1", [], imp(X, f"( f ` {R(T_(code))} ) = ( {M} ` "
                                    f"{R(T_(code))} )"))
    s2 = pf.add("eqeq1d", [s1], imp(X, f"( ( f ` {R(T_(code))} ) = {rhs} <-> "
                                        f"( {M} ` {R(T_(code))} ) = {rhs} )"))
    s3 = ralbids(pf, X, vs, s2)
    ph = f"{Q} ( f ` {R(T_(code))} ) = {rhs}"
    r = pf.add("rspcev", [s3], f"( ( {M} e. PrimRec /\\ {pf.F[rg]} ) -> "
                               f"E. f e. PrimRec {ph} )")
    concl = f"E. f e. PrimRec {ph}"
    q = pf.add("mp2an", [pf.lem(prlabel), rg, r], concl)
    return T(label, text, concl, done(pf, "", q, concl),
             dv=["$d " + " ".join(sorted(set("abcfitxy") | set(vs))) + " $."])


exists_thm("prsyntagex", "There is a primitive recursive function giving the "
           "tag of every code, namely ~ prsyntagpr .", "prsyntagpr", TAGX,
           ["t", "a"], "( ( t NPair a ) + 1 )", "t")
exists_thm("prsynargex", "There is a primitive recursive function giving the "
           "argument of every code, namely ~ prsynargpr .", "prsynargpr",
           ARGX, ["t", "a"], "( ( t NPair a ) + 1 )", "a")
exists_thm("prsynfstex", "There is a primitive recursive function giving the "
           "first component of the pair argument of every code, namely "
           "~ prsynfstpr .", "prsynfstpr", FSTX, ["t", "a", "b"],
           "( ( t NPair ( a NPair b ) ) + 1 )", "a")
exists_thm("prsynsndex", "There is a primitive recursive function giving the "
           "second component of the pair argument of every code, namely "
           "~ prsynsndpr .", "prsynsndpr", SNDX, ["t", "a", "b"],
           "( ( t NPair ( a NPair b ) ) + 1 )", "b")


def test_thm(prlabel, label, text, ptext, body, vs, code, ran=None):
    """The test ` ( c e. NN0 |-> if ( c = body(c) , 1 , 0 ) ) ` is
    primitive recursive and is the characteristic function of the codes
    ` code(vs) ` ."""
    tb = lambda c: f"if ( {c} = {body(c)} , 1 , 0 )"
    closed_prim(prlabel, ptext, "c", tb("c"))
    M = R(T_(f"( c e. NN0 |-> {tb('c')} )"))
    pf = Pf()
    C0 = ctx_vars(pf, ["X"])
    v1, b2 = fvmap(pf, C0, M, "c", T_(tb("c")), "X")
    EXX = R(T_(body("X")))
    cx = code(vs)
    Q = "E. " + " E. ".join(f"{v} e. NN0" for v in vs)
    EX = f"{Q} X = {cx}"
    # forward:  the decoded parts are witnesses
    C1 = pf.ext(C0, f"X = {EXX}")
    wit = T_(body("X"))[1]          # ( TAG NPair .. )
    if len(vs) == 2:
        ws = [wit[1], wit[3]]
    else:
        ws = [wit[1], wit[3][1], wit[3][3]]
    hyps, cur = [], parse(f"X = {cx}", wff=True)
    for v, w in zip(vs, ws):
        Xv = f"{v} = {R(w)}"
        i = pf.add("id", [], imp(Xv, Xv))
        h, cur = pf.wcong(Xv, cur, {v: (i, w)})
        hyps.append(h)
    assert R(cur) == f"X = {EXX}", (R(cur), EXX)
    sub_ = {"x": vs[0], "y": vs[1], "A": "NN0", "B": "NN0",
            "C": "NN0", "D": "NN0", "ph": f"X = {cx}", "ps": f"X = {EXX}"}
    if len(vs) == 2:
        sub_.update(A=R(ws[0]), B=R(ws[1]))
        f1 = pf.use(C1, "rspc2ev", [pf.nn0(C1, ws[0]), pf.nn0(C1, ws[1]),
                    pf.need(C1, f"X = {EXX}")], hyps=hyps, **sub_)
    else:
        sub_ = {"x": vs[0], "y": vs[1], "z": vs[2], "A": R(ws[0]),
                "B": R(ws[1]), "C": R(ws[2]), "R": "NN0", "S": "NN0",
                "T": "NN0", "ph": f"X = {cx}", "ps": f"X = {EXX}"}
        sub_["ch"] = R(parse(f"X = {code([R(ws[0]), vs[1], vs[2]])}",
                             wff=True))
        sub_["th"] = R(parse(f"X = {code([R(ws[0]), R(ws[1]), vs[2]])}",
                             wff=True))
        f1 = pf.use(C1, "rspc3ev", [pf.nn0(C1, ws[0]), pf.nn0(C1, ws[1]),
                    pf.nn0(C1, ws[2]), pf.need(C1, f"X = {EXX}")],
                    hyps=hyps, **sub_)
    fw = pf.add("ex", [f1], imp(C0, f"( X = {EXX} -> {EX} )"))
    # backward:  decoding a code
    C2, conj = quant_ctx(pf, C0, vs)
    C3 = pf.ext(C2, f"X = {cx}")
    xc = pf.need(C3, f"X = {cx}")
    s, ec = pf.cong(C3, T_(body("X")), {"X": (xc, T_(cx))})
    st, t2 = simp(pf, C3, ec)
    assert R(t2) == norm(cx), (R(t2), cx)
    ex_ = pf.trans(C3, [s] + st)
    xe = pf.trans(C3, [xc, ex_])
    bw0 = pf.add("ex", [xe], imp(C2, f"( X = {cx} -> X = {EXX} )"))
    bw = pf.add({2: "rexlimdvva", 3: "rexlimdvvva"}[len(vs)], [bw0],
                imp(C0, f"( {EX} -> X = {EXX} )"))
    bi = pf.add("impbid", [fw, bw], imp(C0, f"( X = {EXX} <-> {EX} )"))
    cond = EX
    if ran:
        e1 = pf.add("elrnmpo", [pf.add("eqid", [], f"{ran} = {ran}"),
                                pf.add("ovex", [], f"{code(vs)} e. _V")],
                    f"( X e. ran {ran} <-> {EX} )")
        bi = pf.add("bitr4d", [bi, pf.a1i(C0, e1)],
                    imp(C0, f"( X = {EXX} <-> X e. ran {ran} )"))
        cond = f"X e. ran {ran}"
    ib = pf.add("ifbid", [bi], imp(C0, f"if ( X = {EXX} , 1 , 0 ) = "
                                       f"if ( {cond} , 1 , 0 )"))
    q = pf.trans(C0, [v1, ib])
    concl = imp(C0, f"( {M} ` X ) = if ( {cond} , 1 , 0 )")
    return T(label, text, concl, done(pf, C0, q, concl),
             dv=["$d a b c i t x y X $."])


test_thm("prsyniscpr", "prsyniscode",
         "The test ~ prsyniscpr is the characteristic function of the set of "
         "codes, the range of ` ( ( t NPair a ) + 1 ) ` .",
         "The test whether a number is a code ` ( ( t NPair a ) + 1 ) ` is "
         "primitive recursive, see ~ prsyniscode .",
         lambda c: f"( ( {TAGX(c)} NPair {ARGX(c)} ) + 1 )", ["t", "a"],
         lambda v: f"( ( {v[0]} NPair {v[1]} ) + 1 )",
         ran="( t e. NN0 , a e. NN0 |-> ( ( t NPair a ) + 1 ) )")
test_thm("prsynisppr", "prsynispcode",
         "The test ~ prsynisppr is the characteristic function of the set of "
         "codes whose argument is a pair.",
         "The test whether a number is a code ` ( ( t NPair ( a NPair b ) ) "
         "+ 1 ) ` whose argument is a pair is primitive recursive, see "
         "~ prsynispcode .",
         lambda c: f"( ( {TAGX(c)} NPair ( {FSTX(c)} NPair {SNDX(c)} ) ) + 1 )",
         ["t", "a", "b"],
         lambda v: f"( ( {v[0]} NPair ( {v[1]} NPair {v[2]} ) ) + 1 )")


# ===========================================================================
# The semiterm test.
# ===========================================================================
def _if01mul():
    pf = Pf()
    I1, I2 = "if ( ph , 1 , 0 )", "if ( ps , 1 , 0 )"
    IC = "if ( ( ph /\\ ps ) , 1 , 0 )"
    i2c = pf.add("ifcli", [pf.lem("ax-1cn"), pf.lem("0cn")], f"{I2} e. CC")
    a1 = pf.add("iftrue", [], f"( ph -> {I1} = 1 )")
    a2 = pf.add("oveq1d", [a1], f"( ph -> ( {I1} x. {I2} ) = ( 1 x. {I2} ) )")
    a3 = pf.a1i("ph", pf.add("ax-mp", [i2c, pf.lem("mullid", A=I2)], f"( 1 x. {I2} ) = {I2}"))
    a4 = pf.add("ifbid", [pf.lem("ibar", ph="ph", ps="ps")],
                f"( ph -> {I2} = {IC} )")
    a = pf.trans("ph", [a2, a3, a4])
    b1 = pf.add("iffalse", [], f"( -. ph -> {I1} = 0 )")
    b2 = pf.add("oveq1d", [b1], f"( -. ph -> ( {I1} x. {I2} ) = ( 0 x. {I2} "
                                ") )")
    b3 = pf.a1i("-. ph", pf.add("ax-mp", [i2c, pf.lem("mul02", A=I2)], f"( 0 x. {I2} ) = 0"))
    b4 = pf.add("iffalsed", [pf.add("intnanrd", [pf.add(
        "id", [], "( -. ph -> -. ph )")], "( -. ph -> -. ( ph /\\ ps ) )")],
        f"( -. ph -> {IC} = 0 )")
    b = pf.trans("-. ph", [b2, b3, b4])
    concl = f"( {I1} x. {I2} ) = {IC}"
    q = pf.add("pm2.61i", [a, b], concl)
    return T("prsynif01mul", "The product of two characteristic values is "
             "the characteristic value of the conjunction.", concl,
             done(pf, "", q, concl))


_if01mul()

STB = "if ( ( NC2nd ` c ) e. ( STerm ` ( NC1st ` c ) ) , 1 , 0 )"
STF = f"( c e. NN0 |-> {STB} )"
STH = ("f", f"F = {STF}")
FF = "F : NN0 --> NN0"


def fmap_thm(label, text, fdef, body, v="c", dv=()):
    """` F : NN0 --> NN0 ` from ` F = ( v e. NN0 |-> body ) ` .  From
    agent_clampr.py."""
    pf = Pf(hyps=[("f", f"F = {fdef}")])
    X = f"{v} e. NN0"
    pf.put(X, X, pf.add("id", [], imp(X, X)))
    c = pf.nn0(X, body)
    r = pf.add("rgen", [c], f"A. {v} e. NN0 {R(T_(body))} e. NN0")
    fm = pf.add("fmpt", ["f"], f"( A. {v} e. NN0 {R(T_(body))} e. NN0 <-> "
                "F : NN0 --> NN0 )")
    q = pf.add("mpbi", [r, fm], "F : NN0 --> NN0")
    return T(label, text, "F : NN0 --> NN0", done(pf, "", q,
             "F : NN0 --> NN0"), hyps=[("f", f"F = {fdef}")], dv=dv)


fmap_thm("prsynstf", "Lemma for ~ prsynstermpr :  the semiterm test maps "
         "` NN0 ` to ` NN0 ` .", STF, STB)


def pairval_thm(label, text, hyp, fdef, body, rhs, dv=()):
    """` ( ( A e. NN0 /\\ B e. NN0 ) -> ( F ` ( A NCPair B ) ) = rhs ) ` ."""
    pf = Pf(hyps=[hyp])
    C0 = ctx_vars(pf, ["A", "B"])
    v1, b2 = fvmap(pf, C0, fdef, "c", body, "( A NCPair B )", Fn="F", hyp="f")
    st, t2 = simp(pf, C0, b2)
    assert R(t2) == norm(rhs), (R(t2), rhs)
    q = pf.trans(C0, [v1] + st)
    concl = imp(C0, f"( F ` ( A NCPair B ) ) = {rhs}")
    return T(label, text, concl, done(pf, C0, q, concl), hyps=[hyp],
             dv=["$d c A $.", "$d c B $."] + list(dv))


pairval_thm("prsynstval", "Lemma for ~ prsynstermpr :  the value of the "
            "semiterm test at a pair.", STH, STF, STB,
            "if ( B e. ( STerm ` A ) , 1 , 0 )")


def lookx(N, HH, J):
    return f"if ( {J} < {N} , ( {HH} NCNth ( ( {N} - 1 ) - {J} ) ) , 0 )"


def st_expr(N, HH):
    m, t = f"( NC1st ` {N} )", f"( NC2nd ` {N} )"
    ag, fs, sn = ARGX(t), FSTX(t), SNDX(t)
    L = lambda a: lookx(N, HH, f"( {m} NCPair {a} )")
    P = f"( {L(fs)} x. {L(sn)} )"
    return parse(
        f"if ( {t} = ( BVar ` {ag} ) , if ( {ag} < {m} , 1 , 0 ) , "
        f"if ( {t} = ( FVar ` {ag} ) , 1 , if ( {t} = 0n , 1 , "
        f"if ( {t} = 1n , 1 , if ( {t} = ( {fs} +n {sn} ) , {P} , "
        f"if ( {t} = ( {fs} .n {sn} ) , {P} , 0 ) ) ) ) ) )")


N1P, N2P = ("fv", "NC1st", "p"), ("fv", "NC2nd", "p")
HN = ("fv", "@HSF", "n")
PNH = f"p = ( n NCPair {R(HN)} )"


def ifchain(t):
    """The conditions and values of a chain ` if ( c1 , A1 , if ( ... ) ) ` ."""
    cs, vs = [], []
    while isinstance(t, tuple) and t[0] == "if":
        cs.append(t[1])
        vs.append(t[2])
        t = t[3]
    return cs, vs, t


def chain_eq(pf, ctx, t, goal, cases, last):
    """` ( ctx -> t = goal ) ` for the chain ` t ` of ifs by ~ ifeqda ;
    ` cases[k](ctx) ` proves the k-th value equal to the goal in the context
    with the k-th condition, ` last(ctx) ` the final value."""
    cs, vs, e = ifchain(t)
    ctxs = [ctx]
    for c in cs:
        ctxs.append(pf.ext(ctxs[-1], R(("not", c))))
    r = last(ctxs[-1])
    for k in reversed(range(len(cs))):
        pos = cases[k](pf.ext(ctxs[k], R(cs[k])))
        sub = t
        for _ in range(k):
            sub = sub[3]
        r = pf.add("ifeqda", [pos, r], imp(ctxs[k], f"{R(sub)} = {R(goal)}"))
    return r


def lookstep(pf, ctx, m, a, t, lt, hyp, vallabel):
    """` ( ctx -> look(J) = val(J) ) ` for ` J = ( m NCPair a ) ` from the
    step ` lt ` proving ` a < t ` where ` n = ( m NCPair t ) ` ."""
    J = f"( {m} NCPair {R(T_(a))} )"
    jl = pf.mpd(lt, pf.use(ctx, "ncpairlt2", [pf.nn0(ctx, m), pf.nn0(ctx, a),
                pf.nn0(ctx, t)], A=m, B=R(T_(a)), C=t))
    n1 = pf.use(ctx, "ncpair1st2nd", [pf.nn0(ctx, "n")], N="n")
    jn = pf.add("breqtrd", [jl, n1], imp(ctx, f"{J} < n"))
    lf = pf.use(ctx, "covlookf", [pf.need(ctx, FF), pf.nn0(ctx, "n"),
                pf.nn0(ctx, J), jn], F="F", N="n", J=J)
    lv = pf.use(ctx, vallabel, [pf.nn0(ctx, m), pf.nn0(ctx, a)], hyps=[hyp],
                A=m, B=R(T_(a)))
    return pf.trans(ctx, [lf, lv])


def _stcov():
    pf = Pf(hyps=[STH])
    ph = FF
    fs_ = pf.add("prsynstf", ["f"], FF)
    i = pf.add("id", [], imp(ph, ph))
    Bt, Ct = st_expr(R(N1P), R(N2P)), st_expr("n", R(HN))
    g = pf.prim(ph, "p", Bt)
    s = cov_s(pf, ph, Bt, Ct)
    E0 = f"( {ph} /\\ n e. NN0 )"
    pf.put(E0, ph, pf.add("simpl", [], imp(E0, ph)))
    pf.put(E0, "n e. NN0", pf.add("simpr", [], imp(E0, "n e. NN0")))
    v1, I = fvmap(pf, E0, STF, "c", STB, "n", Fn="F", hyp="f")
    m, t = "( NC1st ` n )", "( NC2nd ` n )"
    S = f"( STerm ` {m} )"
    tS = f"{t} e. {S}"
    ag, fs, sn = [R(T_(x)) for x in (ARGX(t), FSTX(t), SNDX(t))]
    tt = T_(t)

    def c_bvar(K):
        h = pf.need(K, f"{t} = ( BVar ` {ag} )")
        e1 = pf.add("eleq1d", [h], imp(K, f"( {tS} <-> ( BVar ` {ag} ) e. "
                                          f"{S} )"))
        e2 = pf.use(K, "stermbvar", [pf.nn0(K, m), pf.nn0(K, ag)], N=m, A=ag)
        b = pf.add("bitrd", [e1, e2], imp(K, f"( {tS} <-> {ag} < {m} )"))
        return pf.comm(pf.add("ifbid", [b], imp(K, f"{R(I)} = if ( {ag} < "
                                                  f"{m} , 1 , 0 )")))

    def c_in(X, lab, args):
        def f(K):
            h = pf.need(K, f"{t} = {X}")
            mem = pf.use(K, lab, [pf.nn0(K, a) for a in args],
                         **dict(zip(["N", "A"], args)))
            e1 = pf.add("eleq1d", [h], imp(K, f"( {tS} <-> {X} e. {S} )"))
            tin = pf.add("mpbird", [mem, e1], imp(K, tS))
            return pf.comm(pf.add("iftrued", [tin], imp(K, f"{R(I)} = 1")))
        return f

    def c_bin(op, gts, lab):
        def f(K):
            X = f"( {fs} {op} {sn} )"
            h = pf.need(K, f"{t} = {X}")
            rep = {}
            for a, gt in zip([fs, sn], gts):
                la = pf.use(K, gt, [pf.nn0(K, fs), pf.nn0(K, sn)], A=fs, B=sn)
                lt = pf.add("breqtrrd", [la, h], imp(K, f"{a} < {t}"))
                st = lookstep(pf, K, m, a, t, lt, "f", "prsynstval")
                lk = T_(lookx("n", R(HN), f"( {m} NCPair {a} )"))
                rep[lk] = (st, T_(f"if ( {a} e. {S} , 1 , 0 )"))
            P = T_(f"( {lookx('n', R(HN), f'( {m} NCPair {fs} )')} x. "
                   f"{lookx('n', R(HN), f'( {m} NCPair {sn} )')} )")
            c, _ = pf.cong(K, P, rep)
            mul = pf.a1i(K, pf.lem("prsynif01mul", ph=f"{fs} e. {S}",
                                   ps=f"{sn} e. {S}"))
            e1 = pf.add("eleq1d", [h], imp(K, f"( {tS} <-> {X} e. {S} )"))
            e2 = pf.use(K, lab, [pf.nn0(K, m), pf.nn0(K, fs), pf.nn0(K, sn)],
                        N=m, A=fs, B=sn)
            b = pf.add("bitrd", [e1, e2], imp(K, f"( {tS} <-> ( {fs} e. {S} "
                                              f"/\\ {sn} e. {S} ) )"))
            ib = pf.add("ifbid", [b], imp(K, f"{R(I)} = if ( ( {fs} e. {S} /\\ "
                                          f"{sn} e. {S} ) , 1 , 0 )"))
            return pf.trans(K, [c, mul, ib])
        return f

    cs = ifchain(Ct)[0]

    def decode_eq(K, X, h):
        """From ` h : ( K -> t = X ) ` with ` X ` a constructor term, the step
        ` ( K -> t = X' ) ` where ` X' ` is ` X ` written with the decoders
        of ` t ` ."""
        return h

    def last(K7):
        K8 = pf.ext(K7, tS)
        inv = pf.use(K8, "sterminv", [pf.nn0(K8, m), pf.need(K8, tS)], N=m,
                     X=t)
        dj = split_imp(pf.F[inv])[1]
        ex1 = pf.add("ex", [inv], imp(K7, f"( {tS} -> {dj} )"))
        ncs = [pf.need(K7, R(("not", c))) for c in cs]

        def shape(c, Xc, Kx, hx):
            """` ( Kx -> c ) ` from ` hx : ( Kx -> t = Xc ) ` ."""
            target = T_(R(c[3]))
            s1, t1 = pf.cong(Kx, target, {tt: (hx, T_(Xc))})
            st, t2 = simp(pf, Kx, t1)
            assert R(t2) == norm(Xc), (R(t2), Xc)
            e = pf.trans(Kx, [s1] + st)
            return pf.trans(Kx, [hx, e])

        # bound and free variables
        nP = []
        for k, (pre, X) in enumerate([("( a < " + m + " /\\ ", "( BVar ` a )"),
                                      ("", "( FVar ` a )")]):
            Ka = pf.ext(K7, "a e. NN0")
            pf.put(Ka, "a e. NN0", pf.need(Ka, "a e. NN0"))
            body = f"{pre}{t} = {X}{' )' if pre else ''}"
            Kb = pf.ext(Ka, body)
            hx = pf.need(Kb, body) if not pre else pf.add(
                "simprd", [pf.need(Kb, body)], imp(Kb, f"{t} = {X}"))
            c1 = shape(cs[k], X, Kb, hx)
            r = pf.add("ex", [c1], imp(Ka, f"( {body} -> {R(cs[k])} )"))
            r = pf.add("rexlimdva", [r], imp(K7, f"( E. a e. NN0 {body} -> "
                                                 f"{R(cs[k])} )"))
            nP.append(pf.add("mtod", [ncs[k], r],
                             imp(K7, f"-. E. a e. NN0 {body}")))
        P = split_conj(dj)
        Pd = _top(dj, ("\\/",))[1]
        nPP = pf.add("sylibr", [pf.add("jca", nP, imp(K7, f"( {split_imp(pf.F[nP[0]])[1]} /\\ {split_imp(pf.F[nP[1]])[1]} )")),
                                pf.lem("ioran", ph=Pd[0][2:-2].split(" \\/ E. a")[0] if False else _top(Pd[0], ("\\/",))[1][0],
                                       ps=_top(Pd[0], ("\\/",))[1][1])],
                     imp(K7, f"-. {Pd[0]}"))
        q = _top(Pd[1], ("\\/",))[1]
        nQ = pf.add("sylibr", [pf.add("jca", [ncs[2], ncs[3]], imp(
            K7, f"( -. {q[0]} /\\ -. {q[1]} )")), pf.lem("ioran", ph=q[0],
                                                          ps=q[1])],
            imp(K7, f"-. {Pd[1]}"))
        # sums and products
        Kab = pf.ext(K7, f"( a e. {S} /\\ b e. {S} )")
        cab = pf.need(Kab, f"( a e. {S} /\\ b e. {S} )")
        for v, r in [("a", "simpld"), ("b", "simprd")]:
            mv = pf.add(r, [cab], imp(Kab, f"{v} e. {S}"))
            pf.put(Kab, f"{v} e. NN0", pf.use(Kab, "stermelnn0", [mv], A=v,
                                              N=m))
        imps = []
        for k, op in [(4, "+n"), (5, ".n")]:
            X = f"( a {op} b )"
            Kp = pf.ext(Kab, f"{t} = {X}")
            c5 = shape(cs[k], X, Kp, pf.need(Kp, f"{t} = {X}"))
            imps.append(pf.add("ex", [c5], imp(Kab, f"( {t} = {X} -> "
                                                    f"{R(cs[k])} )")))
        c56 = f"( {R(cs[4])} \\/ {R(cs[5])} )"
        o = pf.add("orim12d", imps, imp(Kab, f"( ( {t} = ( a +n b ) \\/ {t} "
                                             f"= ( a .n b ) ) -> {c56} )"))
        r = pf.add("rexlimdvva", [o], imp(K7, f"( {Pd[2]} -> {c56} )"))
        n56 = pf.add("sylibr", [pf.add("jca", [ncs[4], ncs[5]], imp(
            K7, f"( -. {R(cs[4])} /\\ -. {R(cs[5])} )")), pf.lem(
            "ioran", ph=R(cs[4]), ps=R(cs[5]))], imp(K7, f"-. {c56}"))
        nR = pf.add("mtod", [n56, r], imp(K7, f"-. {Pd[2]}"))
        nd = pf.add("sylibr", [pf.add("3jca", [nPP, nQ, nR], imp(
            K7, f"( -. {Pd[0]} /\\ -. {Pd[1]} /\\ -. {Pd[2]} )")),
            pf.lem("3ioran", ph=Pd[0], ps=Pd[1], ch=Pd[2])],
            imp(K7, f"-. {dj}"))
        nt = pf.add("mtod", [nd, ex1], imp(K7, f"-. {tS}"))
        return pf.comm(pf.add("iffalsed", [nt], imp(K7, f"{R(I)} = 0")))

    cases = [c_bvar, c_in(f"( FVar ` {ag} )", "stermfvar", [m, ag]),
             c_in("0n", "stermzero", [m]), c_in("1n", "stermone", [m]),
             c_bin("+n", ["tcplngt1", "tcplngt2"], "stermpln"),
             c_bin(".n", ["tcmungt1", "tcmungt2"], "stermmun")]
    ce = chain_eq(pf, E0, Ct, I, cases, last)
    e = pf.trans(E0, [v1, pf.comm(ce)])
    r = pf.add("primreccov2", [i, g, s, e], imp(ph, "F e. PrimRec"))
    qd = pf.add("ax-mp", [fs_, r], "F e. PrimRec")
    return T("prsynstcov",
             "Lemma for ~ prsynstermpr :  the semiterm test is primitive "
             "recursive, by course-of-values recursion ~ primreccov2 with "
             "the bound fixed.  A number of the shape of a sum or product "
             "of the decoded parts calls the test at those parts, which are "
             "smaller; by ~ sterminv every other number is not a term.",
             "F e. PrimRec", done(pf, "", qd, "F e. PrimRec"), hyps=[STH],
             dv=["$d a b n p u v F $.", "$d a b c n p u v $."])


_stcov()


def from_hyp(label, text, lemma, fdef, concl_of, dv=()):
    """The closed form of a lemma with the hypothesis ` F = fdef ` ."""
    pf = Pf()
    e = pf.add("eqid", [], f"{fdef} = {fdef}")
    concl = concl_of(fdef)
    q = pf.add(lemma, [e], concl)
    return T(label, text, concl, done(pf, "", q, concl), dv=dv)


from_hyp("prsynstermpr", "The semiterm test is primitive recursive:  the "
         "function that is ` 1 ` at the Cantor pair of ` n ` and ` t ` if "
         "` t ` is the code of a term with bound variables below ` n ` , "
         "and ` 0 ` otherwise.  Foundation proves the analogous fact in "
         "Foundation/FirstOrder/Syntax/Classical/PrimrecCoding.lean.",
         "prsynstcov", STF, lambda f: f"{f} e. PrimRec",
         dv=["$d a b c n p u v $."])
exists_thm("prsynstermex", "There is a primitive recursive function that "
           "decides, at the Cantor pair of ` n ` and ` t ` , whether ` t ` "
           "is the code of a semiterm with bound variables below ` n ` , "
           "namely ~ prsynstermpr .", "prsynstermpr", lambda c: STB.replace(
               "c", c), ["n", "t"], "( n NCPair t )",
           "if ( t e. ( STerm ` n ) , 1 , 0 )")

FNS[norm(STF)] = "prsynstermpr"


# ===========================================================================
# Structural induction and inversion on semiterms.
# ===========================================================================
def _if10():
    pf = Pf()
    I = "if ( ph , 1 , 0 )"
    a = pf.add("2thd", [pf.add("iftrue", [], f"( ph -> {I} = 1 )"),
                        pf.add("id", [], "( ph -> ph )")],
               f"( ph -> ( {I} = 1 <-> ph ) )")
    nph = "-. ph"
    b1 = pf.add("eqeq1d", [pf.add("iffalse", [], f"( {nph} -> {I} = 0 )")],
                f"( {nph} -> ( {I} = 1 <-> 0 = 1 ) )")
    ne = pf.a1i(nph, pf.add("necomi", [pf.lem("ax-1ne0")], "0 =/= 1"))
    b2 = pf.add("mtbird", [pf.add("neneqd", [ne], imp(nph, "-. 0 = 1")), b1],
                f"( {nph} -> -. {I} = 1 )")
    b = pf.add("2falsed", [b2, pf.add("id", [], f"( {nph} -> {nph} )")],
               f"( {nph} -> ( {I} = 1 <-> ph ) )")
    concl = f"( {I} = 1 <-> ph )"
    q = pf.add("pm2.61i", [a, b], concl)
    return T("prsynif10", "A characteristic value is ` 1 ` exactly when the "
             "condition holds.", concl, done(pf, "", q, concl))


_if10()


def numne(pf, a, b):
    """The closed step ` a =/= b ` for distinct numerals up to 5."""
    a, b = int(a), int(b)
    lo, hi = min(a, b), max(a, b)
    lt = "0lt1" if (lo, hi) == (0, 1) else (
        f"{hi}pos" if lo == 0 else f"{lo}lt{hi}")
    n = pf.add("ltneii", [pf.lem(f"{lo}re"), pf.lem(lt)], f"{lo} =/= {hi}")
    if a < b:
        return n
    return pf.add("necomi", [n], f"{a} =/= {b}")


NUMS = {str(k) for k in range(6)}


def evalif(pf, K, t, decide=None):
    """Steps chaining ` t = t' ` where the leading ifs with decided conditions
    are evaluated:  numeral equations, or ` decide(K, cond) ` returning
    (True or False, step proving the condition or its negation) or None."""
    st = []
    while isinstance(t, tuple) and t[0] == "if":
        c = t[1]
        r = None
        if c[0] == "rel" and c[1] == "=" and c[2] in NUMS and c[3] in NUMS:
            if c[2] == c[3]:
                r = (True, pf.add("eqidd", [], imp(K, f"{c[2]} = {c[2]}")))
            else:
                r = (False, pf.add("neneqd", [pf.a1i(K, numne(pf, c[2], c[3]))],
                                   imp(K, f"-. {R(c)}")))
        elif decide:
            r = decide(K, c)
        if r is None:
            break
        if r[0]:
            st.append(pf.add("iftrued", [r[1]], imp(K, f"{R(t)} = {R(t[2])}")))
            t = t[2]
        else:
            st.append(pf.add("iffalsed", [r[1]], imp(K, f"{R(t)} = "
                                                     f"{R(t[3])}")))
            t = t[3]
    return st, t


OPS = [("+n", "pln"), (".n", "mun")]


def induct(pf, base, N, P, cases, A, astep):
    """Structural induction with ~ stermind on the property ` P(X) ` (a
    function giving a formula); ` cases[k](ctx) ` proves the property of the
    shape k in a context with the facts of the shape (` a ` , ` b ` and their
    properties).  Returns ` ( base -> P(A) ) ` ."""
    SET = f"{{ t e. NN0 | {P('t')} }}"
    Pt = parse(P("t"), wff=True)

    def tin(X):
        cs = f"t = {X}"
        i = pf.add("id", [], imp(cs, cs))
        h, new = pf.wcong(cs, Pt, {"t": (i, T_(X))})
        assert R(new) == norm(R(parse(P(X), wff=True))), (R(new), P(X))
        return pf.add("elrab", [h], f"( {X} e. {SET} <-> ( {X} e. NN0 /\\ "
                                    f"{R(new)} ) )")

    def memb(c, X, cl, p):
        j = pf.add("jca", [cl, p], imp(c, f"( {X} e. NN0 /\\ "
                                          f"{R(parse(P(X), wff=True))} )"))
        return pf.add("sylibr", [j, tin(X)], imp(c, f"{X} e. {SET}"))

    Ea = pf.ext(base, "a e. NN0")
    E1 = pf.ext(Ea, f"a < {N}")
    p = cases["bv"](E1)
    m = memb(E1, "( BVar ` a )", pf.nn0(E1, "( BVar ` a )"), p)
    hb = pf.add("ralrimiva", [pf.add("ex", [m], imp(
        Ea, f"( a < {N} -> ( BVar ` a ) e. {SET} )"))],
        imp(base, f"A. a e. NN0 ( a < {N} -> ( BVar ` a ) e. {SET} )"))
    p = cases["fv"](Ea)
    m = memb(Ea, "( FVar ` a )", pf.nn0(Ea, "( FVar ` a )"), p)
    hf = pf.add("ralrimiva", [m], imp(base, f"A. a e. NN0 ( FVar ` a ) e. "
                                            f"{SET}"))
    hc = []
    for X, k in (("0n", "zero"), ("1n", "one")):
        hc.append(memb(base, X, pf.nn0(base, X), cases[k](base)))
    UU = f"( {SET} i^i ( STerm ` {N} ) )"
    Eo = pf.ext(base, f"( a e. {UU} /\\ b e. {UU} )")
    cond = pf.need(Eo, f"( a e. {UU} /\\ b e. {UU} )")
    for v, sel in (("a", "simpld"), ("b", "simprd")):
        x = pf.add(sel, [cond], imp(Eo, f"{v} e. {UU}"))
        i1 = pf.use(Eo, "elinel1", [x], A=v, B=SET, C=f"( STerm ` {N} )")
        pf.use(Eo, "elinel2", [x], A=v, B=SET, C=f"( STerm ` {N} )")
        r = pf.add("sylib", [i1, tin(v)], imp(Eo, f"( {v} e. NN0 /\\ "
                                                  f"{R(parse(P(v), wff=True))} )"))
        pf.put(Eo, f"{v} e. NN0", pf.add("simpld", [r], imp(Eo, f"{v} e. NN0")))
        pf.add("simprd", [r], imp(Eo, R(parse(P(v), wff=True))))
    ms = []
    for op, k in OPS:
        X = f"( a {op} b )"
        ms.append(memb(Eo, X, pf.nn0(Eo, X), cases[k](Eo)))
    j0 = pf.add("jca", ms, imp(Eo, f"( ( a +n b ) e. {SET} /\\ ( a .n b ) e. "
                                   f"{SET} )"))
    ho = pf.add("ralrimivva", [j0], imp(
        base, f"A. a e. {UU} A. b e. {UU} ( ( a +n b ) e. {SET} /\\ "
              f"( a .n b ) e. {SET} )"))
    j1 = pf.add("jca", [hb, hf], imp(base, f"( {split_imp(pf.F[hb])[1]} /\\ "
                                           f"{split_imp(pf.F[hf])[1]} )"))
    j2 = pf.add("jca", hc, imp(base, f"( 0n e. {SET} /\\ 1n e. {SET} )"))
    j3 = pf.add("3jca", [j1, j2, ho], imp(base, "( " + " /\\ ".join(
        split_imp(pf.F[x])[1] for x in (j1, j2, ho)) + " )"))
    ind = pf.use(base, "stermind", [pf.nn0(base, N), j3], N=N, S=SET)
    el = pf.add("sseldd", [ind, astep], imp(base, f"{A} e. {SET}"))
    r = pf.add("sylib", [el, tin(A)], imp(base, f"( {A} e. NN0 /\\ "
                                                f"{R(parse(P(A), wff=True))} )"))
    return pf.add("simprd", [r], imp(base, R(parse(P(A), wff=True))))


def _stup():
    pf = Pf()
    C0 = "( A e. ( STerm ` N ) /\\ M e. NN0 /\\ N <_ M )"
    a = pf.add("simp1", [], imp(C0, "A e. ( STerm ` N )"))
    pf.put(C0, "M e. NN0", pf.add("simp2", [], imp(C0, "M e. NN0")))
    le = pf.add("simp3", [], imp(C0, "N <_ M"))
    pf.put(C0, "N e. NN0", pf.use(C0, "stermdm", [a], A="A", N="N"))
    z = lambda v: pf.add("nn0zd", [pf.nn0(C0, v)], imp(C0, f"{v} e. ZZ"))
    u = pf.add("mpbird", [le, pf.use(C0, "eluz", [z("N"), z("M")], M="N",
                                     N="M")], imp(C0, "M e. ( ZZ>= ` N )"))
    s = pf.use(C0, "stermmono", [pf.nn0(C0, "N"), u], N="N", M="M")
    q = pf.add("sseldd", [s, a], imp(C0, "A e. ( STerm ` M )"))
    concl = imp(C0, "A e. ( STerm ` M )")
    return T("prsynstup", "A semiterm with bound variables below ` N ` is a "
             "semiterm with bound variables below any larger bound.", concl,
             done(pf, C0, q, concl))


_stup()


def _stself():
    pf = Pf()
    base = "A e. ( STerm ` N )"
    a = pf.add("id", [], imp(base, base))
    pf.put(base, "N e. NN0", pf.use(base, "stermdm", [a], A="A", N="N"))
    P = lambda X: f"{X} e. ( STerm ` {X} )"

    def bv(c):
        X = "( BVar ` a )"
        b = pf.use(c, "stermbvar", [pf.nn0(c, X), pf.nn0(c, "a")], N=X, A="a")
        g = pf.use(c, "tcbvargt", [pf.nn0(c, "a")], A="a")
        return pf.add("mpbird", [g, b], imp(c, P(X)))

    def fv(c):
        X = "( FVar ` a )"
        return pf.use(c, "stermfvar", [pf.nn0(c, X), pf.nn0(c, "a")], N=X,
                      A="a")

    def const(X, lab):
        return lambda c: pf.use(c, lab, [pf.nn0(c, X)], N=X)

    def op(o, k):
        def f(c):
            X = f"( a {o} b )"
            ins = []
            for v, gt in (("a", f"tc{k}gt1"), ("b", f"tc{k}gt2")):
                lt = pf.use(c, gt, [pf.nn0(c, "a"), pf.nn0(c, "b")], A="a",
                            B="b")
                le = pf.add("ltled", [pf.real(c, v), pf.real(c, X), lt],
                            imp(c, f"{v} <_ {X}"))
                ins.append(pf.use(c, "prsynstup", [pf.need(c, P(v)),
                           pf.nn0(c, X), le], A=v, N=v, M=X))
            return pf.use(c, f"sterm{k}cl", ins, A="a", B="b", N=X)
        return f

    cases = dict(bv=bv, fv=fv, zero=const("0n", "stermzero"),
                 one=const("1n", "stermone"), pln=op("+n", "pln"),
                 mun=op(".n", "mun"))
    q = induct(pf, base, "N", P, cases, "A", a)
    concl = imp(base, P("A"))
    return T("prsynstself", "Every semiterm is a semiterm with bound "
             "variables below its own code, by structural induction with "
             "~ stermind .", concl, done(pf, base, q, concl),
             dv=["$d a b t A $.", "$d a b t N $."])


_stself()


def _tsubstcl():
    pf = Pf()
    base = "( A e. ( STerm ` N ) /\\ K e. NN0 /\\ U e. NN0 )"
    a = pf.add("simp1", [], imp(base, "A e. ( STerm ` N )"))
    pf.put(base, "K e. NN0", pf.add("simp2", [], imp(base, "K e. NN0")))
    pf.put(base, "U e. NN0", pf.add("simp3", [], imp(base, "U e. NN0")))
    pf.put(base, "N e. NN0", pf.use(base, "stermdm", [a], A="A", N="N"))
    S = "( K TSubst U )"
    P = lambda X: f"( {S} ` {X} ) e. NN0"
    kn = lambda c: [pf.nn0(c, "K"), pf.nn0(c, "U")]

    def bv(c):
        X = "( BVar ` a )"
        c1 = pf.ext(c, "a = K")
        e1 = pf.add("fveq2d", [pf.add("fveq2d", [pf.need(c1, "a = K")], imp(
            c1, "( BVar ` a ) = ( BVar ` K )"))], imp(
            c1, f"( {S} ` {X} ) = ( {S} ` ( BVar ` K ) )"))
        e2 = pf.use(c1, "tsubstbvar", kn(c1), K="K", U="U")
        p1 = pf.add("eqeltrd", [pf.trans(c1, [e1, e2]), pf.nn0(c1, "U")],
                    imp(c1, P(X)))
        c2 = pf.ext(c, "-. a = K")
        ne = pf.add("neqned", [pf.need(c2, "-. a = K")], imp(c2, "a =/= K"))
        e3 = pf.mpd(ne, pf.use(c2, "tsubstbvarne", kn(c2) + [pf.nn0(c2, "a")],
                               K="K", U="U", A="a"))
        p2 = pf.add("eqeltrd", [e3, pf.nn0(c2, X)], imp(c2, P(X)))
        return pf.add("pm2.61dan", [p1, p2], imp(c, P(X)))

    def fv(c):
        X = "( FVar ` a )"
        e = pf.use(c, "tsubstfvar", kn(c) + [pf.nn0(c, "a")], K="K", U="U",
                   A="a")
        return pf.add("eqeltrd", [e, pf.nn0(c, X)], imp(c, P(X)))

    def const(X, lab):
        def f(c):
            e = pf.use(c, lab, kn(c), K="K", U="U")
            return pf.add("eqeltrd", [e, pf.nn0(c, X)], imp(c, P(X)))
        return f

    def op(o, k):
        def f(c):
            X = f"( a {o} b )"
            e = pf.use(c, f"tsubst{k}", kn(c) + [pf.nn0(c, "a"),
                       pf.nn0(c, "b")], K="K", U="U", A="a", B="b")
            Y = f"( ( {S} ` a ) {o} ( {S} ` b ) )"
            cl = pf.use(c, f"tc{k}cl", [pf.need(c, P("a")), pf.need(c, P("b"))],
                        A=f"( {S} ` a )", B=f"( {S} ` b )")
            return pf.add("eqeltrd", [e, cl], imp(c, P(X)))
        return f

    cases = dict(bv=bv, fv=fv, zero=const("0n", "tsubstzero"),
                 one=const("1n", "tsubstone"), pln=op("+n", "pln"),
                 mun=op(".n", "mun"))
    q = induct(pf, base, "N", P, cases, "A", a)
    concl = imp(base, P("A"))
    return T("prsyntsubstcl", "Substitution of any number into a semiterm "
             "gives a nonnegative integer, by structural induction with "
             "~ stermind .", concl, done(pf, base, q, concl),
             dv=["$d a b t A $.", "$d a b t N $.", "$d a b t K $.",
                 "$d a b t U $."])


_tsubstcl()


def shape_cases(pf, K, N, X, hX, G, H):
    """` ( K -> G ) ` by the inversion ~ sterminv of ` hX : ( K -> X e.
    ( STerm `` N ) ) ` ; ` H[k](ctx, h, shape) ` proves ` G ` in a context
    where ` h ` proves ` X = shape ` ."""
    S = f"( STerm ` {N} )"
    inv = pf.use(K, "sterminv", [pf.nn0(K, N), hX], N=N, X=X)
    dj = split_imp(pf.F[inv])[1]
    Pd = _top(dj, ("\\/",))[1]
    # variables
    parts = []
    for k, (pre, sh) in enumerate([(f"( a < {N} /\\ ", "( BVar ` a )"),
                                   ("", "( FVar ` a )")]):
        Ka = pf.ext(K, "a e. NN0")
        body = f"{pre}{X} = {sh}{' )' if pre else ''}"
        Kb = pf.ext(Ka, body)
        if pre:
            c = pf.need(Kb, body)
            pf.add("simpld", [c], imp(Kb, f"a < {N}"))
            h = pf.add("simprd", [c], imp(Kb, f"{X} = {sh}"))
        else:
            h = pf.need(Kb, body)
        g = H[("bv", "fv")[k]](Kb, h, sh)
        r = pf.add("ex", [g], imp(Ka, f"( {body} -> {G} )"))
        parts.append(pf.add("rexlimdva", [r], imp(
            K, f"( E. a e. NN0 {body} -> {G} )")))
    j1 = pf.add("jaod", parts, imp(K, f"( {Pd[0]} -> {G} )"))
    parts = []
    for sh, k in (("0n", "zero"), ("1n", "one")):
        Kz = pf.ext(K, f"{X} = {sh}")
        g = H[k](Kz, pf.need(Kz, f"{X} = {sh}"), sh)
        parts.append(pf.add("ex", [g], imp(K, f"( {X} = {sh} -> {G} )")))
    j2 = pf.add("jaod", parts, imp(K, f"( {Pd[1]} -> {G} )"))
    Kab = pf.ext(K, f"( a e. {S} /\\ b e. {S} )")
    cab = pf.need(Kab, f"( a e. {S} /\\ b e. {S} )")
    for v, r in [("a", "simpld"), ("b", "simprd")]:
        mv = pf.add(r, [cab], imp(Kab, f"{v} e. {S}"))
        pf.put(Kab, f"{v} e. NN0", pf.use(Kab, "stermelnn0", [mv], A=v, N=N))
    parts = []
    for op, k in OPS:
        sh = f"( a {op} b )"
        Kp = pf.ext(Kab, f"{X} = {sh}")
        g = H[k](Kp, pf.need(Kp, f"{X} = {sh}"), sh)
        parts.append(pf.add("ex", [g], imp(Kab, f"( {X} = {sh} -> {G} )")))
    o = pf.add("jaod", parts, imp(Kab, f"( ( {X} = ( a +n b ) \\/ {X} = "
                                       f"( a .n b ) ) -> {G} )"))
    j3 = pf.add("rexlimdvva", [o], imp(K, f"( {Pd[2]} -> {G} )"))
    j = pf.add("3jaod", [j1, j2, j3], imp(K, f"( {dj} -> {G} )"))
    return pf.add("mpd", [inv, j], imp(K, G))


def is_look(t):
    return (isinstance(t, tuple) and t[0] == "if" and t[1][0] == "rel" and
            t[1][1] == "<" and t[3] == "0" and isinstance(t[2], tuple) and
            t[2][0] == "op" and t[2][2] == "NCNth")


def find_looks(t, out):
    if is_look(t):
        if t not in out:
            out.append(t)
        return out
    if isinstance(t, tuple):
        for x in t[1:]:
            find_looks(x, out)
    return out


def op_case(pf, K, h, Xt, shape, BODY, rhs, decide, lookval):
    """` ( K -> BODY = OP(X) ) ` in a context where ` h ` proves
    ` X = shape ` ; ` rhs(K) ` gives the steps for ` OP(X) = value ` and
    ` lookval(K, look) ` the step evaluating a lookup."""
    h = pf.need(K, split_imp(pf.F[h])[1])
    s1, B1 = pf.cong(K, BODY, {Xt: (h, T_(shape))})
    st, B2 = simp(pf, K, B1)
    ev, B3 = evalif(pf, K, B2, decide)
    rep = {}
    for lk in find_looks(B3, []):
        rep[lk] = lookval(K, lk)
    l, B4 = pf.cong(K, B3, rep) if rep else (None, B3)
    left = pf.trans(K, [x for x in [s1] + st + ev + [l] if x])
    right = rhs(K)
    return pf.trans(K, [left, pf.comm(right)])


MAC["@STF"] = norm(STF)


def exists_gen(label, text, prlabel, M, quants, arg, rhs, valfn, dv=()):
    """` E. f e. PrimRec A. x1 e. D1 ... ( f ` arg ) = rhs ` with the witness
    ` M ` ; ` valfn(pf, C0) ` proves ` ( C0 -> ( M ` arg ) = rhs ) ` where
    ` C0 ` is the conjunction of the domain facts."""
    pf = Pf()
    cj = lambda qs: "( " + " /\\ ".join(f"{v} e. {d}" for v, d in qs) + " )"
    Q = " ".join(f"A. {v} e. {d}" for v, d in quants)
    body = f"( {M} ` {arg} ) = {rhs}"
    if len(quants) == 4:
        C0 = f"( {cj(quants[:2])} /\\ {cj(quants[2:])} )"
        e = valfn(pf, C0)
        Q2 = " ".join(f"A. {v} e. {d}" for v, d in quants[2:])
        e = pf.add("ralrimivva", [e], imp(cj(quants[:2]), f"{Q2} {body}"))
        rg = pf.add("rgen2", [e], f"{Q} {body}")
    else:
        C0 = cj(quants)
        e = valfn(pf, C0)
        rg = pf.add({2: "rgen2", 3: "rgen3"}[len(quants)], [e],
                    f"{Q} {body}")
    X = f"f = {M}"
    s = pf.add("fveq1", [], imp(X, f"( f ` {arg} ) = ( {M} ` {arg} )"))
    s = pf.add("eqeq1d", [s], imp(X, f"( ( f ` {arg} ) = {rhs} <-> {body} )"))
    for v, d in reversed(quants):
        a, b = split_imp(pf.F[s])[1][2:-2].split(" <-> ")
        s = pf.add("ralbidv", [s], imp(X, f"( A. {v} e. {d} {a} <-> "
                                          f"A. {v} e. {d} {b} )"))
    ph = f"{Q} ( f ` {arg} ) = {rhs}"
    r = pf.add("rspcev", [s], f"( ( {M} e. PrimRec /\\ {pf.F[rg]} ) -> "
                              f"E. f e. PrimRec {ph} )")
    concl = f"E. f e. PrimRec {ph}"
    q = pf.add("mp2an", [pf.lem(prlabel), rg, r], concl)
    return T(label, text, concl, done(pf, "", q, concl), dv=dv)


def fmap_if(label, text, hyp, fdef, cond, val, pos):
    """` F : NN0 --> NN0 ` for ` F = ( c e. NN0 |-> if ( cond , val , 0 ) ) `
    where ` pos(ctx) ` proves ` val e. NN0 ` under ` cond ` ."""
    pf = Pf(hyps=[hyp])
    X = "c e. NN0"
    pf.put(X, X, pf.add("id", [], imp(X, X)))
    p = pos(pf.ext(X, cond))
    Kn = pf.ext(X, f"-. {cond}")
    n = pf.a1i(Kn, pf.lem("0nn0"))
    body = f"if ( {cond} , {val} , 0 )"
    c = pf.add("ifclda", [p, n], imp(X, f"{body} e. NN0"))
    r = pf.add("rgen", [c], f"A. c e. NN0 {body} e. NN0")
    fm = pf.add("fmpt", ["f"], f"( A. c e. NN0 {body} e. NN0 <-> {FF} )")
    q = pf.add("mpbi", [r, fm], FF)
    return T(label, text, FF, done(pf, "", q, FF), hyps=[hyp])


def rhs_of(f):
    """The right side of the equation in ` ( ctx -> A = B ) ` ."""
    return _top("( " + split_imp(f)[1] + " )", ("=",))[1][1]


def guard_cov(pf, ph, FB, FBB, Ct, I_of, psi, core):
    """The hypothesis ` e ` of ~ primreccov2 for a function
    ` F = ( c e. NN0 |-> if ( psi(c) , V(c) , 0 ) ) ` whose recursion is
    ` if ( ( STF ` ( T NCPair T ) ) = 1 , BODY , 0 ) ` :  ` core(K) `
    proves ` BODY = V ` under ` psi ` ."""
    E0 = f"( {ph} /\\ n e. NN0 )"
    pf.put(E0, ph, pf.add("simpl", [], imp(E0, ph)))
    pf.put(E0, "n e. NN0", pf.add("simpr", [], imp(E0, "n e. NN0")))
    v1, I = fvmap(pf, E0, FB, "c", FBB, "n", Fn="F", hyp="f")
    cond, BODY = Ct[1], Ct[2]
    Tt = cond[2][2][1]                 # the term of ( T NCPair T )
    s1 = pf.use(E0, "prsynstval", [pf.nn0(E0, Tt), pf.nn0(E0, Tt)],
                hyps=[pf.add("eqid", [], f"{STF} = {STF}")], F=STF,
                A=R(Tt), B=R(Tt))
    I1 = rhs_of(pf.F[s1])
    c1 = pf.add("eqeq1d", [s1], imp(E0, f"( {R(cond)} <-> {I1} = 1 )"))
    c2 = pf.a1i(E0, pf.lem("prsynif10", ph=psi))
    c = pf.add("bitrd", [c1, c2], imp(E0, f"( {R(cond)} <-> {psi} )"))
    ib = pf.add("ifbid", [c], imp(E0, f"{R(Ct)} = if ( {psi} , {R(BODY)} , 0 )"))
    K = pf.ext(E0, psi)
    co = core(K, BODY)
    V = rhs_of(pf.F[co])
    ie = pf.add("ifeq1da", [co], imp(E0, f"if ( {psi} , {R(BODY)} , 0 ) = "
                                         f"if ( {psi} , {V} , 0 )"))
    return pf.trans(E0, [v1, ie, ib])


def shift_thms(OP, pre, tag, ctor, cl, name):
    FBB = f"if ( c e. ( STerm ` c ) , ( {OP} ` c ) , 0 )"
    FB = f"( c e. NN0 |-> {FBB} )"
    hyp = ("f", f"F = {FB}")

    lab_f = f"prsyn{pre}f"

    def fmap_here():
        pf = Pf(hyps=[hyp])
        X = "c e. NN0"
        pf.put(X, X, pf.add("id", [], imp(X, X)))
        Kp = pf.ext(X, "c e. ( STerm ` c )")
        x = pf.use(Kp, cl, [pf.need(Kp, "c e. ( STerm ` c )")], A="c", N="c")
        Nx = split_imp(pf.F[x])[1].split(" e. ( STerm ` ", 1)[1][:-2]
        p = pf.use(Kp, "stermelnn0", [x], A=f"( {OP} ` c )", N=Nx)
        Kn = pf.ext(X, "-. c e. ( STerm ` c )")
        n = pf.a1i(Kn, pf.lem("0nn0"))
        c = pf.add("ifclda", [p, n], imp(X, f"{FBB} e. NN0"))
        r = pf.add("rgen", [c], f"A. c e. NN0 {FBB} e. NN0")
        fm_ = pf.add("fmpt", ["f"], f"( A. c e. NN0 {FBB} e. NN0 <-> {FF} )")
        q = pf.add("mpbi", [r, fm_], FF)
        return T(lab_f, f"Lemma for ~ prsyn{pre}pr :  the guarded {name} "
                 "maps ` NN0 ` to ` NN0 ` .", FF, done(pf, "", q, FF),
                 hyps=[hyp])

    fmap_here()

    def C_expr(N, HH):
        TG, AG, FS, SN = [R(T_(f(N))) for f in (TAGX, ARGX, FSTX, SNDX)]
        L = lambda a: lookx(N, HH, a)
        body = (f"if ( {TG} = {tag} , ( {ctor} ` ( {AG} + 1 ) ) , "
                f"if ( {TG} = 4 , ( {L(FS)} +n {L(SN)} ) , "
                f"if ( {TG} = 5 , ( {L(FS)} .n {L(SN)} ) , {N} ) ) )")
        return parse(f"if ( ( @STF ` ( {N} NCPair {N} ) ) = 1 , {body} , 0 )")

    pf = Pf(hyps=[hyp])
    ph = FF
    fs_ = pf.add(lab_f, ["f"], FF)
    i = pf.add("id", [], imp(ph, ph))
    Bt, Ct = C_expr(R(N1P), R(N2P)), C_expr("n", R(HN))
    g = pf.prim(ph, "p", Bt)
    s = cov_s(pf, ph, Bt, Ct)
    gts = {"+n": "tcplngt", ".n": "tcmungt"}

    def core(K, BODY):
        def handler(kind):
            def f(Kc, h, sh):
                def rhs(Kx):
                    r1 = pf.add("fveq2d", [h], imp(Kx, f"( {OP} ` n ) = "
                                                   f"( {OP} ` {sh} )"))
                    if kind in ("bv", "fv"):
                        r2 = pf.use(Kx, f"{pre}{['bvar', 'fvar'][kind == 'fv']}",
                                    [pf.nn0(Kx, "a")], A="a")
                    elif kind in ("zero", "one"):
                        r2 = pf.a1i(Kx, pf.lem(f"{pre}{kind}"))
                    else:
                        r2 = pf.use(Kx, f"{pre}{kind}", [pf.nn0(Kx, "a"),
                                    pf.nn0(Kx, "b")], A="a", B="b")
                    return pf.trans(Kx, [r1, r2])

                def lookval(Kx, lk):
                    J, Nn = lk[1][2], lk[1][3]
                    o = Nn[2]
                    jl = pf.use(Kx, gts[o] + ("1" if J == "a" else "2"),
                                [pf.nn0(Kx, "a"), pf.nn0(Kx, "b")], A="a",
                                B="b")
                    lf = pf.use(Kx, "covlookf", [pf.need(Kx, FF),
                                pf.nn0(Kx, Nn), pf.nn0(Kx, J), jl], F="F",
                                N=R(Nn), J=R(J))
                    v, _ = fvmap(pf, Kx, FB, "c", FBB, J, Fn="F", hyp="f")
                    sf = pf.use(Kx, "prsynstself", [pf.need(
                        Kx, f"{J} e. ( STerm ` n )")], A=J, N="n")
                    it = pf.add("iftrued", [sf], imp(
                        Kx, f"if ( {J} e. ( STerm ` {J} ) , ( {OP} ` {J} ) , "
                            f"0 ) = ( {OP} ` {J} )"))
                    return pf.trans(Kx, [lf, v, it]), T_(f"( {OP} ` {J} )")
                return op_case(pf, Kc, h, "n", sh, BODY, rhs, None, lookval)
            return f
        H = {k: handler(k) for k in ("bv", "fv", "zero", "one", "pln", "mun")}
        return shape_cases(pf, K, "n", "n", pf.need(K, "n e. ( STerm ` n )"),
                           f"{R(BODY)} = ( {OP} ` n )", H)

    e = guard_cov(pf, ph, FB, FBB, Ct, None, "n e. ( STerm ` n )", core)
    r = pf.add("primreccov2", [i, g, s, e], imp(ph, "F e. PrimRec"))
    qd = pf.add("ax-mp", [fs_, r], "F e. PrimRec")
    T(f"prsyn{pre}cov",
      f"Lemma for ~ prsyn{pre}pr :  the {name}, guarded by the semiterm test "
      "~ prsynstermpr , is primitive recursive by course-of-values recursion "
      "~ primreccov2 on the unfolded form with the primitive recursive "
      "decodings in place of ` CTag ` , ` CArg ` , ` CFst ` and ` CSnd ` .  "
      "Every case of ~ sterminv is checked with the constructor equations.",
      "F e. PrimRec", done(pf, "", qd, "F e. PrimRec"), hyps=[hyp],
      dv=["$d a b n p u v F $.", "$d a b c n p u v $."])
    from_hyp(f"prsyn{pre}pr", f"The {name} of terms agrees on semiterms with "
             f"a primitive recursive function, see ~ prsyn{pre}val .  "
             "Foundation proves the analogous fact in "
             "Foundation/FirstOrder/Syntax/Classical/PrimrecCoding.lean.",
             f"prsyn{pre}cov", FB, lambda f: f"{f} e. PrimRec",
             dv=["$d a b c n p u v $."])
    # value on semiterms
    pf = Pf()
    base = "A e. ( STerm ` N )"
    a = pf.add("id", [], imp(base, base))
    pf.put(base, "A e. NN0", pf.use(base, "stermelnn0", [a], A="A", N="N"))
    v, _ = fvmap(pf, base, FB, "c", FBB, "A")
    sf = pf.use(base, "prsynstself", [a], A="A", N="N")
    it = pf.add("iftrued", [sf], imp(base, f"if ( A e. ( STerm ` A ) , ( {OP} "
                                           f"` A ) , 0 ) = ( {OP} ` A )"))
    q = pf.trans(base, [v, it])
    concl = imp(base, f"( {FB} ` A ) = ( {OP} ` A )")
    T(f"prsyn{pre}val", f"The primitive recursive function ~ prsyn{pre}pr "
      f"agrees with the {name} on semiterms.", concl,
      done(pf, base, q, concl), dv=["$d c A $.", "$d c N $."])

    def valfn(pf, C0):
        x = pf.add("simpr", [], imp(C0, "t e. ( STerm ` n )"))
        return pf.use(C0, f"prsyn{pre}val", [x], A="t", N="n")

    exists_gen(f"prsyn{pre}ex", f"There is a primitive recursive function "
               f"that agrees with the {name} on all semiterms, namely "
               f"~ prsyn{pre}pr .", f"prsyn{pre}pr", FB,
               [("n", "NN0"), ("t", "( STerm ` n )")], "t",
               f"( {OP} ` t )", valfn, dv=["$d c f n t $."])


shift_thms("TBSh", "tbsh", "0", "BVar", "stermoptbshcl",
           "shift ` TBSh ` of bound variables")


shift_thms("TSh", "tsh", "1", "FVar", "stermoptshcl",
           "shift ` TSh ` of free variables")


def subst_thms():
    t, P = "( NC2nd ` c )", "( NC1st ` c )"
    S_c = f"( ( NC1st ` {P} ) TSubst ( NC2nd ` {P} ) )"
    FSB = f"if ( {t} e. ( STerm ` {t} ) , ( {S_c} ` {t} ) , 0 )"
    FS = f"( c e. NN0 |-> {FSB} )"
    hyp = ("f", f"F = {FS}")
    # F maps NN0 to NN0
    pf = Pf(hyps=[hyp])
    X = "c e. NN0"
    pf.put(X, X, pf.add("id", [], imp(X, X)))
    psi_c = f"{t} e. ( STerm ` {t} )"
    Kp = pf.ext(X, psi_c)
    p = pf.use(Kp, "prsyntsubstcl", [pf.need(Kp, psi_c),
               pf.nn0(Kp, f"( NC1st ` {P} )"), pf.nn0(Kp, f"( NC2nd ` {P} )")],
               A=t, N=t, K=f"( NC1st ` {P} )", U=f"( NC2nd ` {P} )")
    Kn = pf.ext(X, f"-. {psi_c}")
    n = pf.a1i(Kn, pf.lem("0nn0"))
    c = pf.add("ifclda", [p, n], imp(X, f"{FSB} e. NN0"))
    r = pf.add("rgen", [c], f"A. c e. NN0 {FSB} e. NN0")
    fm_ = pf.add("fmpt", ["f"], f"( A. c e. NN0 {FSB} e. NN0 <-> {FF} )")
    q = pf.add("mpbi", [r, fm_], FF)
    T("prsyntsubstf", "Lemma for ~ prsyntsubstpr :  the guarded "
      "substitution maps ` NN0 ` to ` NN0 ` , by ~ prsyntsubstcl .", FF,
      done(pf, "", q, FF), hyps=[hyp])
    pairval_thm("prsyntsubstpv", "Lemma for ~ prsyntsubstpr :  the value of "
                "the guarded substitution at a pair of the parameters and "
                "the term.", hyp, FS, FSB,
                "if ( B e. ( STerm ` B ) , ( ( ( NC1st ` A ) TSubst "
                "( NC2nd ` A ) ) ` B ) , 0 )")

    def C_expr(N, HH):
        Pn, tn = f"( NC1st ` {N} )", f"( NC2nd ` {N} )"
        k, u = f"( NC1st ` {Pn} )", f"( NC2nd ` {Pn} )"
        TG, FS_, SN = [R(T_(f(tn))) for f in (TAGX, FSTX, SNDX)]
        L = lambda a: lookx(N, HH, f"( {Pn} NCPair {a} )")
        body = (f"if ( {tn} = ( BVar ` {k} ) , {u} , "
                f"if ( {TG} = 4 , ( {L(FS_)} +n {L(SN)} ) , "
                f"if ( {TG} = 5 , ( {L(FS_)} .n {L(SN)} ) , {tn} ) ) )")
        return parse(f"if ( ( @STF ` ( {tn} NCPair {tn} ) ) = 1 , {body} , "
                     "0 )")

    pf = Pf(hyps=[hyp])
    ph = FF
    fs_ = pf.add("prsyntsubstf", ["f"], FF)
    i = pf.add("id", [], imp(ph, ph))
    Bt, Ct = C_expr(R(N1P), R(N2P)), C_expr("n", R(HN))
    g = pf.prim(ph, "p", Bt)
    s = cov_s(pf, ph, Bt, Ct)
    tn, Pn = "( NC2nd ` n )", "( NC1st ` n )"
    k, u = f"( NC1st ` {Pn} )", f"( NC2nd ` {Pn} )"
    S = f"( {k} TSubst {u} )"
    gts = {"+n": "tcplngt", ".n": "tcmungt"}
    nebv = {"fv": "tcfvarnebvar", "zero": "tczeronebvar",
            "one": "tconenebvar", "pln": "tcplnnebvar", "mun": "tcmunnebvar"}

    def core(K, BODY):
        def lookval(Kx, lk, h):
            J = lk[1][2]
            a = J[3]
            sh = R(T_(split_imp(pf.F[h])[1].split(" = ", 1)[1]))
            o = T_(sh)[2]
            la = pf.use(Kx, gts[o] + ("1" if a == "a" else "2"),
                        [pf.nn0(Kx, "a"), pf.nn0(Kx, "b")], A="a", B="b")
            lt = pf.add("breqtrrd", [la, h], imp(Kx, f"{a} < {tn}"))
            jl = pf.mpd(lt, pf.use(Kx, "ncpairlt2", [pf.nn0(Kx, Pn),
                        pf.nn0(Kx, a), pf.nn0(Kx, tn)], A=Pn, B=a, C=tn))
            n1 = pf.use(Kx, "ncpair1st2nd", [pf.nn0(Kx, "n")], N="n")
            jn = pf.add("breqtrd", [jl, n1], imp(Kx, f"{R(J)} < n"))
            lf = pf.use(Kx, "covlookf", [pf.need(Kx, FF), pf.nn0(Kx, "n"),
                        pf.nn0(Kx, J), jn], F="F", N="n", J=R(J))
            v = pf.use(Kx, "prsyntsubstpv", [pf.nn0(Kx, Pn), pf.nn0(Kx, a)],
                       hyps=["f"], A=Pn, B=a)
            sf = pf.use(Kx, "prsynstself", [pf.need(
                Kx, f"{a} e. ( STerm ` {tn} )")], A=a, N=tn)
            it = pf.add("iftrued", [sf], imp(
                Kx, f"if ( {a} e. ( STerm ` {a} ) , ( {S} ` {a} ) , 0 ) = "
                    f"( {S} ` {a} )"))
            return pf.trans(Kx, [lf, v, it]), T_(f"( {S} ` {a} )")

        def r1(Kx, h, sh):
            h = pf.need(Kx, split_imp(pf.F[h])[1])
            return pf.add("fveq2d", [h], imp(Kx, f"( {S} ` {tn} ) = "
                                             f"( {S} ` {sh} )"))

        def kn(Kx):
            return [pf.nn0(Kx, k), pf.nn0(Kx, u)]

        def handler(kind):
            def f(Kc, h, sh):
                def decide(Kx, c):
                    if not (c[0] == "rel" and c[1] == "=" and
                            c[3] == ("fv", "BVar", T_(k))):
                        return None
                    args = {"fv": ["a"], "zero": [], "one": [],
                            "pln": ["a", "b"], "mun": ["a", "b"]}[kind]
                    ne = pf.use(Kx, nebv[kind], [pf.nn0(Kx, x) for x in
                                args + [k]], K=k,
                                **dict(zip(["A", "B"], args)))
                    return False, pf.add("neneqd", [ne], imp(Kx, f"-. {R(c)}"))

                def rhs(Kx):
                    if kind == "fv":
                        r2 = pf.use(Kx, "tsubstfvar", kn(Kx) + [pf.nn0(
                            Kx, "a")], K=k, U=u, A="a")
                    elif kind in ("zero", "one"):
                        r2 = pf.use(Kx, f"tsubst{kind}", kn(Kx), K=k, U=u)
                    else:
                        r2 = pf.use(Kx, f"tsubst{kind}", kn(Kx) + [
                            pf.nn0(Kx, "a"), pf.nn0(Kx, "b")], K=k, U=u,
                            A="a", B="b")
                    return pf.trans(Kx, [r1(Kx, h, sh), r2])
                return op_case(pf, Kc, h, T_(tn), sh, BODY, rhs, decide,
                               lambda Kx, lk: lookval(Kx, lk, h))
            return f

        def bv(Kc, h, sh):
            K1 = pf.ext(Kc, f"a = {k}")
            ak = pf.need(K1, f"a = {k}")
            bk = pf.add("fveq2d", [ak], imp(K1, f"( BVar ` a ) = ( BVar ` "
                                               f"{k} )"))

            def d1(Kx, c):
                if c[0] == "rel" and c[3] == ("fv", "BVar", T_(k)):
                    return True, bk
                return None

            def rhs1(Kx):
                x = pf.add("fveq2d", [bk], imp(Kx, f"( {S} ` ( BVar ` a ) ) "
                                                f"= ( {S} ` ( BVar ` {k} ) )"))
                r2 = pf.use(Kx, "tsubstbvar", kn(Kx), K=k, U=u)
                return pf.trans(Kx, [r1(Kx, h, sh), x, r2])
            g1 = op_case(pf, K1, h, T_(tn), sh, BODY, rhs1, d1, None)
            K2 = pf.ext(Kc, f"-. a = {k}")
            nak = pf.need(K2, f"-. a = {k}")
            bi = pf.use(K2, "tcbvareq", [pf.nn0(K2, "a"), pf.nn0(K2, k)],
                        A="a", B=k)
            nb = pf.add("mtbird", [nak, bi], imp(K2, f"-. ( BVar ` a ) = "
                                                   f"( BVar ` {k} )"))

            def d2(Kx, c):
                if c[0] == "rel" and c[3] == ("fv", "BVar", T_(k)):
                    return False, nb
                return None

            def rhs2(Kx):
                ne = pf.add("neqned", [nak], imp(Kx, f"a =/= {k}"))
                r2 = pf.mpd(ne, pf.use(Kx, "tsubstbvarne", kn(Kx) + [
                    pf.nn0(Kx, "a")], K=k, U=u, A="a"))
                return pf.trans(Kx, [r1(Kx, h, sh), r2])
            g2 = op_case(pf, K2, h, T_(tn), sh, BODY, rhs2, d2, None)
            return pf.add("pm2.61dan", [g1, g2], imp(Kc, split_imp(
                pf.F[g1])[1]))

        H = {kk: handler(kk) for kk in ("fv", "zero", "one", "pln", "mun")}
        H["bv"] = bv
        return shape_cases(pf, K, tn, tn, pf.need(K, f"{tn} e. ( STerm ` "
                                                    f"{tn} )"),
                           f"{R(BODY)} = ( {S} ` {tn} )", H)

    e = guard_cov(pf, ph, FS, FSB, Ct, None, f"{tn} e. ( STerm ` {tn} )",
                  core)
    r = pf.add("primreccov2", [i, g, s, e], imp(ph, "F e. PrimRec"))
    qd = pf.add("ax-mp", [fs_, r], "F e. PrimRec")
    T("prsyntsubstcov",
      "Lemma for ~ prsyntsubstpr :  the substitution, as a function of the "
      "Cantor pair of the pair of its parameters and the term and guarded by "
      "the semiterm test ~ prsynstermpr , is primitive recursive by "
      "course-of-values recursion ~ primreccov2 , with the parameters fixed "
      "during the recursion.  Every case of ~ sterminv is checked with the "
      "constructor equations.",
      "F e. PrimRec", done(pf, "", qd, "F e. PrimRec"), hyps=[hyp],
      dv=["$d a b n p u v F $.", "$d a b c n p u v $."])
    from_hyp("prsyntsubstpr", "Substitution in terms agrees on semiterms "
             "with a primitive recursive function of the Cantor pair of the "
             "pair of the parameters and the term, see ~ prsyntsubstval .  "
             "Foundation proves the analogous fact in "
             "Foundation/FirstOrder/Syntax/Classical/PrimrecCoding.lean.",
             "prsyntsubstcov", FS, lambda f: f"{f} e. PrimRec",
             dv=["$d a b c n p u v $."])
    # value on semiterms
    pf = Pf()
    base = "( K e. NN0 /\\ U e. NN0 /\\ A e. ( STerm ` N ) )"
    pf.put(base, "K e. NN0", pf.add("simp1", [], imp(base, "K e. NN0")))
    pf.put(base, "U e. NN0", pf.add("simp2", [], imp(base, "U e. NN0")))
    a = pf.add("simp3", [], imp(base, "A e. ( STerm ` N )"))
    pf.put(base, "A e. NN0", pf.use(base, "stermelnn0", [a], A="A", N="N"))
    arg = "( ( K NCPair U ) NCPair A )"
    v, b2 = fvmap(pf, base, FS, "c", FSB, arg)
    st, b3 = simp(pf, base, b2)
    sf = pf.use(base, "prsynstself", [a], A="A", N="N")
    it = pf.add("iftrued", [sf], imp(base, f"{R(b3)} = ( ( K TSubst U ) ` A "
                                           ")"))
    q = pf.trans(base, [v] + st + [it])
    concl = imp(base, f"( {FS} ` {arg} ) = ( ( K TSubst U ) ` A )")
    T("prsyntsubstval", "The primitive recursive function ~ prsyntsubstpr "
      "agrees with the substitution on semiterms.", concl,
      done(pf, base, q, concl), dv=["$d c A $.", "$d c K $.", "$d c N $.",
                                    "$d c U $."])

    def valfn(pf, C0):
        x1 = pf.add("simpll", [], imp(C0, "k e. NN0"))
        x2 = pf.add("simplr", [], imp(C0, "u e. NN0"))
        x3 = pf.add("simprr", [], imp(C0, "t e. ( STerm ` n )"))
        return pf.use(C0, "prsyntsubstval", [x1, x2, x3], K="k", U="u",
                      A="t", N="n")

    exists_gen("prsyntsubstex", "There is a primitive recursive function "
               "that agrees with substitution on all semiterms, with the "
               "parameters and the term passed as a Cantor pair, namely "
               "~ prsyntsubstpr .", "prsyntsubstpr", FS,
               [("k", "NN0"), ("u", "NN0"), ("n", "NN0"),
                ("t", "( STerm ` n )")], "( ( k NCPair u ) NCPair t )",
               "( ( k TSubst u ) ` t )", valfn, dv=["$d c f k n t u $."])


subst_thms()
