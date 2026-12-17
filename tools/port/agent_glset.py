"""Comparisons of finite sets coded by numbers are primitive recursive:
bounded quantifiers and connectives on 0/1-valued tests, membership in
` ( LSetn ` L ) ` , inclusion and equality of such sets, the equations used
by the rules of coded derivations, and the decoder ` DConcn ` .
The proof engine (parse, Pf, cong, prim) is copied from agent_gpr1.py and
extended with class constructors (union, singletons, pairs, images)."""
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
    k = text.find(" ginccon $p ")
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
        if t == "{":
            take()
            a = term()
            if peek() == ",":
                take()
                b = term()
                take("}")
                return ("pr", a, b)
            take("}")
            return ("sn", a)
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
    if k == "sn":
        return f"{{ {R(t[1])} }}"
    if k == "pr":
        return f"{{ {R(t[1])} , {R(t[2])} }}"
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
            if o is None and t[2] in CLASSOP:
                r1, r2, r12 = CLASSOP[t[2]]
                if a is None:
                    return self.add(r2, [b], f), new
                if b is None:
                    return self.add(r1, [a], f), new
                return self.add(r12, [a, b], f), new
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
        if k == "sn":
            a, A2 = self.cong(ctx, t[1], repl)
            if a is None:
                return None, t
            new = ("sn", A2)
            return self.add("sneqd", [a], imp(ctx, f"{R(t)} = {R(new)}")), new
        if k == "pr":
            (a, A2), (b, B2) = self.cong(ctx, t[1], repl), \
                self.cong(ctx, t[2], repl)
            if a is None and b is None:
                return None, t
            new = ("pr", A2, B2)
            a = a or self.eq("eqidd", [], ctx, t[1], t[1])
            b = b or self.eq("eqidd", [], ctx, t[2], t[2])
            return self.add("preq12d", [a, b], imp(ctx, f"{R(t)} = {R(new)}")), \
                new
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
        elif r == "C_":
            refs = ("sseq1d", "sseq2d", "sseq12d")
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
# class operations:  congruence lemmas for the left, right and both sides
CLASSOP = {"u.": ("uneq1d", "uneq2d", "uneq12d"),
           '"': ("imaeq1d", "imaeq2d", "imaeq12d")}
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


# ===========================================================================
# Small helpers.
# ===========================================================================
def PR(v, e):
    return f"( {v} e. NN0 |-> {norm(e)} ) e. PrimRec"


def IF(c):
    return f"if ( {c} , 1 , 0 )"


def AND(a, b):
    return f"( {a} /\\ {b} )"


def const(pf, v, k):
    """The closed step ` ( v e. NN0 |-> k ) e. PrimRec ` ."""
    n = pf.add({"0": "0nn0", "1": "1nn0"}[k], [], f"{k} e. NN0")
    i = pf.add("primrecmptconst", [], f"( {k} e. NN0 -> "
               f"( {v} e. NN0 |-> {k} ) e. PrimRec )")
    return pf.add("ax-mp", [n, i], PR(v, k))


def retarget(pf, ctx, prim, v, b1, b2, eq):
    """From ` ( ctx -> ( v |-> b1 ) e. PrimRec ) ` and the closed equation
    ` b1 = b2 ` the step ` ( ctx -> ( v |-> b2 ) e. PrimRec ) ` ."""
    m = pf.add("mpteq2i", [eq], f"( {v} e. NN0 |-> {norm(b1)} ) = "
               f"( {v} e. NN0 |-> {norm(b2)} )")
    e = pf.add("eleq1i", [m], f"( {PR(v, b1)} <-> {PR(v, b2)} )")
    if ctx is None:
        return pf.add("mpbi", [prim, e], PR(v, b2))
    return pf.add("sylib", [prim, e], imp(ctx, PR(v, b2)))


def retargetd(pf, ctx, prim, v, b1, b2, eqd, nf="nf"):
    """As ~ retarget with ` ( ( ctx /\\ v e. NN0 ) -> b1 = b2 ) ` and the
    step ` nf ` proving ` F/ v ctx ` ."""
    m = pf.add("mpteq2da", [nf, eqd], imp(ctx, f"( {v} e. NN0 |-> {norm(b1)} ) "
                                       f"= ( {v} e. NN0 |-> {norm(b2)} )"))
    return pf.add("eqeltrrd", [m, prim], imp(ctx, PR(v, b2)))


def ifbi(pf, bi, a="1", b="0"):
    """From the closed step ` ( p <-> q ) ` the equation of the tests."""
    p, q = _top(pf.F[bi], ("<->",))[1]
    i = pf.add("ifbi", [], f"( ( {p} <-> {q} ) -> if ( {p} , {a} , {b} ) = "
               f"if ( {q} , {a} , {b} ) )")
    return pf.add("ax-mp", [bi, i], f"if ( {p} , {a} , {b} ) = "
                  f"if ( {q} , {a} , {b} )")


# ===========================================================================
# 0/1-valued tests:  connectives.
# ===========================================================================
def thm_mptcl():
    pf = Pf()
    P = PR("x", "A")
    s1 = pf.add("primrecf", [], f"( {P} -> ( x e. NN0 |-> A ) : NN0 --> "
                "NN0 )")
    e = pf.add("eqid", [], "( x e. NN0 |-> A ) = ( x e. NN0 |-> A )")
    s2 = pf.add("fmpt", [e], "( A. x e. NN0 A e. NN0 <-> ( x e. NN0 |-> A )"
                " : NN0 --> NN0 )")
    s3 = pf.add("sylibr", [s1, s2], f"( {P} -> A. x e. NN0 A e. NN0 )")
    concl = f"( ( {P} /\\ x e. NN0 ) -> A e. NN0 )"
    s4 = pf.add("r19.21bi", [s3], concl)
    T("lsetpmptcl", "The values of a primitive recursive function given in "
      "mapping form are nonnegative integers.", concl,
      done(pf, "", s4, concl))


thm_mptcl()


def thm_if10():
    pf = Pf()
    s1 = pf.add("ifnot", [], "if ( -. ph , 0 , 1 ) = if ( ph , 1 , 0 )")
    s2 = pf.add("prlemif01", [], "( if ( -. ph , 0 , 1 ) = 0 <-> -. ph )")
    s3 = pf.add("eqeq1i", [s1], "( if ( -. ph , 0 , 1 ) = 0 <-> "
                "if ( ph , 1 , 0 ) = 0 )")
    concl = "( if ( ph , 1 , 0 ) = 0 <-> -. ph )"
    s4 = pf.add("bitr3i", [s3, s2], concl)
    T("lsetpif10", "A test with values 1 for true and 0 for false is zero "
      "exactly when the condition fails.", concl, done(pf, "", s4, concl))


thm_if10()


def if10(pf, ph):
    return pf.add("lsetpif10", [], f"( if ( {ph} , 1 , 0 ) = 0 <-> -. {ph} )")


def thm_conn(label, text, a, b, cons, final, eqs):
    """` primrecmptif0 ` with ` C = if ( ph , 1 , 0 ) ` and the closed
    equation chain ` eqs ` turning its body into ` if ( final , 1 , 0 ) ` ."""
    pf = Pf()
    P1, P2 = PR("x", IF("ph")), PR("x", IF("ps"))
    two = any(IF("ps") in t for t in (a, b))
    ctx = AND(P1, P2) if two else P1
    body = f"if ( if ( ph , 1 , 0 ) = 0 , {a} , {b} )"
    fact = {}
    if two:
        fact[P1] = pf.add("simpl", [], imp(ctx, P1))
        fact[P2] = pf.add("simpr", [], imp(ctx, P2))
    else:
        fact[P1] = pf.add("id", [], imp(ctx, P1))
    args = []
    for t in (a, b):
        if t in ("0", "1"):
            args.append(pf.a1i(ctx, const(pf, "x", t)))
        else:
            args.append(fact[PR("x", t)])
    j = pf.add("3jca", [fact[P1]] + args, imp(ctx, f"( {P1} /\\ "
               f"{PR('x', a)} /\\ {PR('x', b)} )"))
    l = pf.add("primrecmptif0", [], f"( ( {P1} /\\ {PR('x', a)} /\\ "
               f"{PR('x', b)} ) -> {PR('x', body)} )")
    p = pf.add("syl", [j, l], imp(ctx, PR("x", body)))
    e = eqs(pf, body)
    concl = imp(ctx, PR("x", IF(final)))
    q = retarget(pf, ctx, p, "x", body, IF(final), e)
    T(label, text, concl, done(pf, ctx, q, concl))


def eq_not(pf, body):
    return ifbi(pf, if10(pf, "ph"))


def eq_and(pf, body):
    Y = IF("ps")
    a = ifbi(pf, if10(pf, "ph"), "0", Y)
    b = pf.add("ifnot", [], f"if ( -. ph , 0 , {Y} ) = if ( ph , {Y} , 0 )")
    c = pf.add("ifan", [], f"if ( ( ph /\\ ps ) , 1 , 0 ) = "
               f"if ( ph , {Y} , 0 )")
    ab = pf.add("eqtri", [a, b], f"{body} = if ( ph , {Y} , 0 )")
    return pf.add("eqtr4i", [ab, c], f"{body} = if ( ( ph /\\ ps ) , 1 , 0 )")


def eq_or(pf, body):
    Y = IF("ps")
    a = ifbi(pf, if10(pf, "ph"), Y, "1")
    b = pf.add("ifnot", [], f"if ( -. ph , {Y} , 1 ) = if ( ph , 1 , {Y} )")
    c = pf.add("ifor", [], f"if ( ( ph \\/ ps ) , 1 , 0 ) = "
               f"if ( ph , 1 , {Y} )")
    ab = pf.add("eqtri", [a, b], f"{body} = if ( ph , 1 , {Y} )")
    return pf.add("eqtr4i", [ab, c], f"{body} = if ( ( ph \\/ ps ) , 1 , 0 )")


def eq_im(pf, body):
    Y = IF("ps")
    a = ifbi(pf, if10(pf, "ph"), "1", Y)
    c = pf.add("ifor", [], f"if ( ( -. ph \\/ ps ) , 1 , 0 ) = "
               f"if ( -. ph , 1 , {Y} )")
    d = ifbi(pf, pf.add("imor", [], "( ( ph -> ps ) <-> ( -. ph \\/ ps ) )"))
    cd = pf.add("eqtri", [d, c], f"if ( ( ph -> ps ) , 1 , 0 ) = "
                f"if ( -. ph , 1 , {Y} )")
    return pf.add("eqtr4i", [a, cd], f"{body} = if ( ( ph -> ps ) , 1 , 0 )")


thm_conn("lsetpnot", "The negation of a primitive recursive test (value 1 "
         "for true and 0 for false) is a primitive recursive test.",
         "1", "0", None, "-. ph", eq_not)
thm_conn("lsetpand", "The conjunction of two primitive recursive tests "
         "(value 1 for true and 0 for false) is a primitive recursive test.",
         "0", IF("ps"), None, "( ph /\\ ps )", eq_and)
thm_conn("lsetpor", "The disjunction of two primitive recursive tests "
         "(value 1 for true and 0 for false) is a primitive recursive test.",
         IF("ps"), "1", None, "( ph \\/ ps )", eq_or)
thm_conn("lsetpim", "The implication between two primitive recursive tests "
         "(value 1 for true and 0 for false) is a primitive recursive test.",
         "1", IF("ps"), None, "( ph -> ps )", eq_im)


# ===========================================================================
# Bounded quantifiers.
# ===========================================================================
def thm_sum0():
    pf = Pf()
    S = "sum_ i e. ( 0 ..^ B ) if ( ps , 1 , 0 )"
    n = pf.add("pm3.2i", ["1nn0", "0nn0"], "( 1 e. NN0 /\\ 0 e. NN0 )")
    c = pf.add("ifcl", [], "( ( 1 e. NN0 /\\ 0 e. NN0 ) -> "
               "if ( ps , 1 , 0 ) e. NN0 )")
    c2 = pf.add("ax-mp", [n, c], "if ( ps , 1 , 0 ) e. NN0")
    r = pf.add("nn0rei", [c2], "if ( ps , 1 , 0 ) e. RR")
    g = pf.add("nn0ge0i", [c2], "0 <_ if ( ps , 1 , 0 )")
    X = "( T. /\\ i e. ( 0 ..^ B ) )"
    fi = pf.add("fzofi", [], "( 0 ..^ B ) e. Fin")
    s = pf.add("fsum00", [pf.a1i("T.", fi), pf.a1i(X, r), pf.a1i(X, g)],
               f"( T. -> ( {S} = 0 <-> A. i e. ( 0 ..^ B ) "
               "if ( ps , 1 , 0 ) = 0 ) )")
    s2 = pf.add("mptru", [s], f"( {S} = 0 <-> A. i e. ( 0 ..^ B ) "
                "if ( ps , 1 , 0 ) = 0 )")
    s3 = pf.add("ralbii", [if10(pf, "ps")], "( A. i e. ( 0 ..^ B ) "
                "if ( ps , 1 , 0 ) = 0 <-> A. i e. ( 0 ..^ B ) -. ps )")
    s4 = pf.add("ralnex", [], "( A. i e. ( 0 ..^ B ) -. ps <-> "
                "-. E. i e. ( 0 ..^ B ) ps )")
    concl = f"( {S} = 0 <-> -. E. i e. ( 0 ..^ B ) ps )"
    q = pf.add("3bitri", [s2, s3, s4], concl)
    T("lsetpsum0", "A bounded sum of a test is zero exactly when no index "
      "below the bound passes the test.", concl, done(pf, "", q, concl),
      dv=["$d i B $."])


thm_sum0()

G_BS = ("( n e. NN0 |-> sum_ i e. ( 0 ..^ ( NC2nd ` n ) ) ( F ` ( "
        "( NC1st ` n ) NCPair i ) ) )")
BQHYPS = [("nf", "F/ x ph"), ("h1", "( ph -> F e. PrimRec )"),
          ("h2", "( ph -> ( x e. NN0 |-> B ) e. PrimRec )"),
          ("h3", "( ( ph /\\ ( x e. NN0 /\\ i e. NN0 ) ) -> "
                 "( F ` ( x NCPair i ) ) = if ( ps , 1 , 0 ) )")]
BQDV = ["$d i n ph $.", "$d i n x F $.", "$d i n B $.", "$d n ps $."]


def thm_bex():
    pf = Pf(hyps=BQHYPS)
    G = G_BS
    GX = f"( {G} ` ( x NCPair B ) )"
    s1 = pf.add("primrecbsum", [], f"( F e. PrimRec -> {G} e. PrimRec )")
    s2 = pf.add("syl", ["h1", s1], f"( ph -> {G} e. PrimRec )")
    s3 = pf.a1i("ph", pf.add("primrecmptid", [], PR("x", "x")))
    s4 = pf.add("primrecmptpair", [], f"( ( {PR('x', 'x')} /\\ "
                f"{PR('x', 'B')} ) -> {PR('x', '( x NCPair B )')} )")
    s4 = pf.add("syl2anc", [s3, "h2", s4], imp("ph",
                PR("x", "( x NCPair B )")))
    s5 = pf.add("primrecmptco", [], f"( ( {PR('x', '( x NCPair B )')} /\\ "
                f"{G} e. PrimRec ) -> {PR('x', GX)} )")
    s5 = pf.add("syl2anc", [s4, s2, s5], imp("ph", PR("x", GX)))
    B1 = f"if ( {GX} = 0 , 0 , 1 )"
    s6 = pf.add("primrecmptif0", [], f"( ( {PR('x', GX)} /\\ "
                f"{PR('x', '0')} /\\ {PR('x', '1')} ) -> {PR('x', B1)} )")
    s6 = pf.add("mp3an23", [const(pf, "x", "0"), const(pf, "x", "1"), s6],
                f"( {PR('x', GX)} -> {PR('x', B1)} )")
    s6 = pf.add("syl", [s5, s6], imp("ph", PR("x", B1)))
    Q = "( ph /\\ x e. NN0 )"
    q1 = pf.add("simpr", [], imp(Q, "x e. NN0"))
    h2q = pf.add("adantr", ["h2"], imp(Q, PR("x", "B")))
    q2 = pf.add("lsetpmptcl", [], f"( ( {PR('x', 'B')} /\\ x e. NN0 ) -> "
                "B e. NN0 )")
    q2 = pf.add("syl2anc", [h2q, q1, q2], imp(Q, "B e. NN0"))
    SF = "sum_ i e. ( 0 ..^ B ) ( F ` ( x NCPair i ) )"
    SI = "sum_ i e. ( 0 ..^ B ) if ( ps , 1 , 0 )"
    q3 = pf.add("prlembsumval", [], f"( ( x e. NN0 /\\ B e. NN0 ) -> "
                f"{GX} = {SF} )")
    q3 = pf.add("syl2anc", [q1, q2, q3], imp(Q, f"{GX} = {SF}"))
    Rc = f"( {Q} /\\ i e. ( 0 ..^ B ) )"
    r1 = pf.add("simpr", [], imp(Rc, "i e. ( 0 ..^ B )"))
    r2 = pf.add("elfzonn0", [], "( i e. ( 0 ..^ B ) -> i e. NN0 )")
    r2 = pf.add("syl", [r1, r2], imp(Rc, "i e. NN0"))
    r3 = pf.add("simpll", [], imp(Rc, "ph"))
    r4 = pf.add("simplr", [], imp(Rc, "x e. NN0"))
    r5 = pf.add("jca", [r4, r2], imp(Rc, "( x e. NN0 /\\ i e. NN0 )"))
    r6 = pf.add("jca", [r3, r5], imp(Rc, "( ph /\\ ( x e. NN0 /\\ "
                                     "i e. NN0 ) )"))
    r7 = pf.add("syl", [r6, "h3"], imp(Rc, "( F ` ( x NCPair i ) ) = "
                                       "if ( ps , 1 , 0 )"))
    q4 = pf.add("sumeq2dv", [r7], imp(Q, f"{SF} = {SI}"))
    q5 = pf.add("eqtrd", [q3, q4], imp(Q, f"{GX} = {SI}"))
    q6 = pf.add("eqeq1d", [q5], imp(Q, f"( {GX} = 0 <-> {SI} = 0 )"))
    E = "E. i e. ( 0 ..^ B ) ps"
    q7 = pf.add("lsetpsum0", [], f"( {SI} = 0 <-> -. {E} )")
    q7 = pf.add("bitrdi", [q6, q7], imp(Q, f"( {GX} = 0 <-> -. {E} )"))
    q8 = pf.add("ifbid", [q7], imp(Q, f"{B1} = if ( -. {E} , 0 , 1 )"))
    q9 = pf.add("ifnot", [], f"if ( -. {E} , 0 , 1 ) = if ( {E} , 1 , 0 )")
    q9 = pf.add("eqtrdi", [q8, q9], imp(Q, f"{B1} = {IF(E)}"))
    q = retargetd(pf, "ph", s6, "x", B1, IF(E), q9)
    concl = imp("ph", PR("x", IF(E)))
    T("lsetpbex", "Bounded existential quantification preserves primitive "
      "recursive tests:  if ` F ` is primitive recursive and its value at "
      "the pair of ` x ` and ` i ` is the test of ` ps ` , then the test "
      "whether some ` i ` below the primitive recursive bound ` B ` "
      "satisfies ` ps ` is primitive recursive.  The context ` ph ` may "
      "mention ` x ` only bound, ` F/ x ph ` .  The proof uses the "
      "bounded sum ~ primrecbsum .", concl, done(pf, "ph", q, concl),
      dv=BQDV, hyps=BQHYPS)


thm_bex()


def thm_bal():
    pf = Pf(hyps=BQHYPS)
    Fp = "( c e. NN0 |-> if ( ( F ` c ) = 0 , 1 , 0 ) )"
    a1 = pf.add("primrecmptco", [], f"( ( {PR('c', 'c')} /\\ F e. PrimRec ) "
                f"-> {PR('c', '( F ` c )')} )")
    a1 = pf.add("mpan", [pf.add("primrecmptid", [], PR("c", "c")), a1],
                f"( F e. PrimRec -> {PR('c', '( F ` c )')} )")
    a1 = pf.add("syl", ["h1", a1], imp("ph", PR("c", "( F ` c )")))
    B1 = "if ( ( F ` c ) = 0 , 1 , 0 )"
    a2 = pf.add("primrecmptif0", [], f"( ( {PR('c', '( F ` c )')} /\\ "
                f"{PR('c', '1')} /\\ {PR('c', '0')} ) -> {PR('c', B1)} )")
    a2 = pf.add("mp3an23", [const(pf, "c", "1"), const(pf, "c", "0"), a2],
                f"( {PR('c', '( F ` c )')} -> {PR('c', B1)} )")
    a2 = pf.add("syl", [a1, a2], imp("ph", f"{Fp} e. PrimRec"))
    V = "( ph /\\ ( x e. NN0 /\\ i e. NN0 ) )"
    P = "( x NCPair i )"
    v0 = pf.add("simpr", [], imp(V, "( x e. NN0 /\\ i e. NN0 )"))
    v1 = pf.add("ncpaircl", [], f"( ( x e. NN0 /\\ i e. NN0 ) -> {P} e. NN0 )")
    v1 = pf.add("syl", [v0, v1], imp(V, f"{P} e. NN0"))
    e0 = pf.add("eqid", [], f"{Fp} = {Fp}")
    X = f"c = {P}"
    f1 = pf.add("fveq2", [], f"( {X} -> ( F ` c ) = ( F ` {P} ) )")
    f2 = pf.add("eqeq1d", [f1], f"( {X} -> ( ( F ` c ) = 0 <-> "
                f"( F ` {P} ) = 0 ) )")
    B2 = f"if ( ( F ` {P} ) = 0 , 1 , 0 )"
    f3 = pf.add("ifbid", [f2], f"( {X} -> {B1} = {B2} )")
    vx = pf.a1i(V, pf.add("ifex", ["1ex", "c0ex"], f"{B2} e. _V"))
    g1 = pf.add("fvmptd3", [e0, f3, v1, vx], imp(V, f"( {Fp} ` {P} ) = {B2}"))
    g2 = pf.add("eqeq1d", ["h3"], imp(V, f"( ( F ` {P} ) = 0 <-> "
                                      "if ( ps , 1 , 0 ) = 0 )"))
    g3 = pf.add("bitrdi", [g2, if10(pf, "ps")],
                imp(V, f"( ( F ` {P} ) = 0 <-> -. ps )"))
    g4 = pf.add("ifbid", [g3], imp(V, f"{B2} = if ( -. ps , 1 , 0 )"))
    g5 = pf.add("eqtrd", [g1, g4], imp(V, f"( {Fp} ` {P} ) = "
                                   "if ( -. ps , 1 , 0 )"))
    EN = "E. i e. ( 0 ..^ B ) -. ps"
    c = pf.add("lsetpbex", ["nf", a2, "h2", g5], imp("ph", PR("x", IF(EN))))
    d = pf.add("lsetpnot", [], f"( {PR('x', IF(EN))} -> "
               f"{PR('x', IF('-. ' + EN))} )")
    d = pf.add("syl", [c, d], imp("ph", PR("x", IF("-. " + EN))))
    A = "A. i e. ( 0 ..^ B ) ps"
    e = ifbi(pf, pf.add("dfral2", [], f"( {A} <-> -. {EN} )"))
    m = pf.add("mpteq2i", [e], f"( x e. NN0 |-> {IF(A)} ) = "
               f"( x e. NN0 |-> {IF('-. ' + EN)} )")
    concl = imp("ph", PR("x", IF(A)))
    q = pf.add("eqeltrid", [m, d], concl)
    T("lsetpbal", "Bounded universal quantification preserves primitive "
      "recursive tests:  if ` F ` is primitive recursive and its value at "
      "the pair of ` x ` and ` i ` is the test of ` ps ` , then the test "
      "whether every ` i ` below the primitive recursive bound ` B ` "
      "satisfies ` ps ` is primitive recursive.  The context ` ph ` may "
      "mention ` x ` only bound.  Negation of ~ lsetpbex .",
      concl, done(pf, "ph", q, concl), hyps=BQHYPS,
      dv=BQDV + ["$d c i n x $.", "$d c F $.", "$d c ph $."])


thm_bal()


# ===========================================================================
# Membership and inclusion by entries below the code.
# ===========================================================================
def thm_elb():
    pf = Pf()
    e = "( L NCNth i )"
    EN = f"E. i e. NN0 A = {e}"
    EF = f"E. i e. ( 0 ..^ L ) A = {e}"
    C = "( L e. NN0 /\\ A =/= 0 )"
    z1 = pf.add("fzossnn0", [], "( 0 e. NN0 -> ( 0 ..^ L ) C_ NN0 )")
    z1 = pf.add("ax-mp", ["0nn0", z1], "( 0 ..^ L ) C_ NN0")
    EA = f"E. i e. NN0 ( i e. ( 0 ..^ L ) /\\ A = {e} )"
    z2 = pf.add("rexss", [], f"( ( 0 ..^ L ) C_ NN0 -> ( {EF} <-> {EA} ) )")
    z2 = pf.add("ax-mp", [z1, z2], f"( {EF} <-> {EA} )")
    D = f"( ( {C} /\\ i e. NN0 ) /\\ A = {e} )"
    di = pf.add("simplr", [], imp(D, "i e. NN0"))
    dL = pf.add("simplll", [], imp(D, "L e. NN0"))
    dn = pf.add("simpllr", [], imp(D, "A =/= 0"))
    de = pf.add("simpr", [], imp(D, f"A = {e}"))
    E2 = f"( {D} /\\ L <_ i )"
    x1 = pf.add("3jca", [pf.add("adantr", [dL], imp(E2, "L e. NN0")),
                         pf.add("adantr", [di], imp(E2, "i e. NN0")),
                         pf.add("simpr", [], imp(E2, "L <_ i"))],
                imp(E2, "( L e. NN0 /\\ i e. NN0 /\\ L <_ i )"))
    x1 = pf.add("syl", [x1, pf.add("ncnthfs", [], "( ( L e. NN0 /\\ i e. NN0 "
                                   f"/\\ L <_ i ) -> {e} = 0 )")],
                imp(E2, f"{e} = 0"))
    x2 = pf.add("eqtrd", [pf.add("adantr", [de], imp(E2, f"A = {e}")), x1],
                imp(E2, "A = 0"))
    x3 = pf.add("neneqd", [pf.add("adantr", [dn], imp(E2, "A =/= 0"))],
                imp(E2, "-. A = 0"))
    x4 = pf.add("pm2.65da", [x2, x3], imp(D, "-. L <_ i"))
    l1 = pf.add("ltnle", [], "( ( i e. RR /\\ L e. RR ) -> ( i < L <-> "
                "-. L <_ i ) )")
    l1 = pf.add("syl2anc", [pf.add("nn0red", [di], imp(D, "i e. RR")),
                            pf.add("nn0red", [dL], imp(D, "L e. RR")), l1],
                imp(D, "( i < L <-> -. L <_ i )"))
    l2 = pf.add("mpbird", [x4, l1], imp(D, "i < L"))
    m1 = pf.add("3jca", [di, pf.add("nn0zd", [dL], imp(D, "L e. ZZ")), l2],
                imp(D, "( i e. NN0 /\\ L e. ZZ /\\ i < L )"))
    m2 = pf.add("elfzo0z", [], "( i e. ( 0 ..^ L ) <-> ( i e. NN0 /\\ "
                "L e. ZZ /\\ i < L ) )")
    m3 = pf.add("sylibr", [m1, m2], imp(D, "i e. ( 0 ..^ L )"))
    C2 = f"( {C} /\\ i e. NN0 )"
    w = pf.add("ex", [m3], imp(C2, f"( A = {e} -> i e. ( 0 ..^ L ) )"))
    w = pf.add("pm4.71rd", [w], imp(C2, f"( A = {e} <-> ( i e. ( 0 ..^ L ) "
                                    f"/\\ A = {e} ) )"))
    w = pf.add("rexbidva", [w], imp(C, f"( {EN} <-> {EA} )"))
    b = pf.add("bitr4di", [w, z2], imp(C, f"( {EN} <-> {EF} )"))
    b = pf.add("pm5.32da", [b], imp("L e. NN0", f"( ( A =/= 0 /\\ {EN} ) <-> "
                                    f"( A =/= 0 /\\ {EF} ) )"))
    a = pf.add("lsetnel", [], imp("L e. NN0", f"( A e. ( LSetn ` L ) <-> "
                                  f"( A =/= 0 /\\ {EN} ) )"))
    concl = imp("L e. NN0", f"( A e. ( LSetn ` L ) <-> ( A =/= 0 /\\ {EF} ) )")
    q = pf.add("bitrd", [a, b], concl)
    T("lsetpelb", "Membership in the finite set coded by ` L ` only needs "
      "the entries below position ` L ` , by ~ ncnthfs .", concl,
      done(pf, "", q, concl), dv=["$d i A $.", "$d i L $."])


thm_elb()


def thm_ssb():
    pf = Pf()
    e = "( L NCNth i )"
    AL = f"A. i e. ( 0 ..^ L ) ( {e} = 0 \\/ {e} e. X )"
    S = "( LSetn ` L ) C_ X"
    L0 = "L e. NN0"
    pf.add("id", [], imp(L0, L0))
    # (->)
    C1 = pf.ext(L0, S)
    E = pf.ext(C1, "i e. ( 0 ..^ L )")
    E1 = pf.ext(E, f"-. {e} = 0")
    y1 = pf.add("df-ne", [], f"( {e} =/= 0 <-> -. {e} = 0 )")
    y1 = pf.add("sylibr", [pf.need(E1, f"-. {e} = 0"), y1],
                imp(E1, f"{e} =/= 0"))
    ej = "( L NCNth j )"
    EJ = f"E. j e. ( 0 ..^ L ) {e} = {ej}"
    h = pf.add("oveq2", [], f"( j = i -> {ej} = {e} )")
    h = pf.add("eqeq2d", [h], f"( j = i -> ( {e} = {ej} <-> {e} = {e} ) )")
    y2 = pf.add("rspcev", [h], f"( ( i e. ( 0 ..^ L ) /\\ {e} = {e} ) -> "
                f"{EJ} )")
    y2 = pf.add("syl2anc", [pf.need(E1, "i e. ( 0 ..^ L )"),
                            pf.add("eqidd", [], imp(E1, f"{e} = {e}")), y2],
                imp(E1, EJ))
    y3 = pf.add("jca", [y1, y2], imp(E1, f"( {e} =/= 0 /\\ {EJ} )"))
    y4 = pf.add("lsetpelb", [], imp(L0, f"( {e} e. ( LSetn ` L ) <-> "
                                    f"( {e} =/= 0 /\\ {EJ} ) )"))
    y4 = pf.add("syl", [pf.need(E1, L0), y4], imp(
        E1, f"( {e} e. ( LSetn ` L ) <-> ( {e} =/= 0 /\\ {EJ} ) )"))
    y4 = pf.add("mpbird", [y3, y4], imp(E1, f"{e} e. ( LSetn ` L )"))
    y5 = pf.add("sseldd", [pf.need(E1, S), y4], imp(E1, f"{e} e. X"))
    y6 = pf.add("ex", [y5], imp(E, f"( -. {e} = 0 -> {e} e. X )"))
    y6 = pf.add("orrd", [y6], imp(E, f"( {e} = 0 \\/ {e} e. X )"))
    to = pf.add("ralrimiva", [y6], imp(C1, AL))
    # (<-)
    C2 = pf.ext(L0, AL)
    H = pf.ext(C2, "y e. ( LSetn ` L )")
    EI = f"E. j e. ( 0 ..^ L ) y = {ej}"
    k1 = pf.add("lsetpelb", [], imp(L0, f"( y e. ( LSetn ` L ) <-> "
                                    f"( y =/= 0 /\\ {EI} ) )"))
    k1 = pf.add("syl", [pf.need(H, L0), k1], imp(
        H, f"( y e. ( LSetn ` L ) <-> ( y =/= 0 /\\ {EI} ) )"))
    k1 = pf.add("mpbid", [pf.need(H, "y e. ( LSetn ` L )"), k1],
                imp(H, f"( y =/= 0 /\\ {EI} )"))
    kn = pf.add("simpld", [k1], imp(H, "y =/= 0"))
    ke = pf.add("simprd", [k1], imp(H, EI))
    H2 = pf.ext(H, "j e. ( 0 ..^ L )")
    K = pf.ext(H2, f"y = {ej}")
    PS = f"( {ej} = 0 \\/ {ej} e. X )"
    c1 = pf.add("oveq2", [], f"( i = j -> {e} = {ej} )")
    c2 = pf.add("eqeq1d", [c1], f"( i = j -> ( {e} = 0 <-> {ej} = 0 ) )")
    c3 = pf.add("eleq1d", [c1], f"( i = j -> ( {e} e. X <-> {ej} e. X ) )")
    c4 = pf.add("orbi12d", [c2, c3], f"( i = j -> ( ( {e} = 0 \\/ {e} e. X )"
                f" <-> {PS} ) )")
    k2 = pf.add("rspcv", [c4], f"( j e. ( 0 ..^ L ) -> ( {AL} -> {PS} ) )")
    k2 = pf.add("syl", [pf.need(K, "j e. ( 0 ..^ L )"), k2],
                imp(K, f"( {AL} -> {PS} )"))
    k2 = pf.add("mpd", [pf.need(K, AL), k2], imp(K, PS))
    e = ej
    k3 = pf.add("eqnetrrd", [pf.need(K, f"y = {e}"), pf.need(K, "y =/= 0")],
                imp(K, f"{e} =/= 0"))
    k3 = pf.add("neneqd", [k3], imp(K, f"-. {e} = 0"))
    k4 = pf.add("ord", [k2], imp(K, f"( -. {e} = 0 -> {e} e. X )"))
    k4 = pf.add("mpd", [k3, k4], imp(K, f"{e} e. X"))
    k5 = pf.add("eqeltrd", [pf.need(K, f"y = {e}"), k4], imp(K, "y e. X"))
    k6 = pf.add("ex", [k5], imp(H2, f"( y = {e} -> y e. X )"))
    k6 = pf.add("rexlimdva", [k6], imp(H, f"( {EI} -> y e. X )"))
    k6 = pf.add("mpd", [ke, k6], imp(H, "y e. X"))
    k7 = pf.add("ex", [k6], imp(C2, "( y e. ( LSetn ` L ) -> y e. X )"))
    fro = pf.add("ssrdv", [k7], imp(C2, S))
    concl = imp(L0, f"( {S} <-> {AL} )")
    q = pf.add("impbida", [to, fro], concl)
    T("lsetpssb", "Inclusion of the finite set coded by ` L ` in a class "
      "only needs the entries below position ` L ` :  each is zero or in "
      "the class.", concl, done(pf, "", q, concl),
      dv=["$d i j y L $.", "$d i j y X $."])


thm_ssb()


# ===========================================================================
# Helpers for closed theorems in mapping form.
# ===========================================================================
def MP(v, A):
    return f"( {v} e. NN0 |-> {A} )"


def setup(pf, v, classes, extra=()):
    """The antecedent ` ( ( v |-> A1 ) e. PrimRec /\\ ... ) ` with its facts
    registered and a step proving that ` v ` is not free in it.  ` extra `
    lists further conjuncts without ` v ` (such as ` F e. PrimRec ` )."""
    parts = list(extra) + [PR(v, A) for A in classes]
    if len(parts) == 1:
        ctx = parts[0]
        pf.put(ctx, parts[0], pf.add("id", [], imp(ctx, ctx)))
    elif len(parts) == 2:
        ctx = f"( {parts[0]} /\\ {parts[1]} )"
        pf.put(ctx, parts[0], pf.add("simpl", [], imp(ctx, parts[0])))
        pf.put(ctx, parts[1], pf.add("simpr", [], imp(ctx, parts[1])))
    elif len(parts) == 3:
        ctx = f"( {' /\\ '.join(parts)} )"
        for k, p in enumerate(parts):
            pf.put(ctx, p, pf.add(f"simp{k + 1}", [], imp(ctx, p)))
    else:
        ctx = (f"( ( {parts[0]} /\\ {parts[1]} ) /\\ ( {parts[2]} /\\ "
               f"{parts[3]} ) )")
        for r, p in zip(["simpll", "simplr", "simprl", "simprr"], parts):
            pf.put(ctx, p, pf.add(r, [], imp(ctx, p)))
    nfs = []
    for p in parts:
        if p.startswith(f"( {v} e. NN0 |->"):
            m = p[:-len(" e. PrimRec")]
            a = pf.add("nfmpt1", [], f"F/_ {v} {m}")
            nfs.append(pf.add("nfel1", [a], f"F/ {v} {p}"))
        else:
            nfs.append(pf.add("nfv", [], f"F/ {v} {p}"))
    if len(nfs) == 1:
        nf = nfs[0]
    elif len(nfs) == 2:
        nf = pf.add("nfan", nfs, f"F/ {v} {ctx}")
    elif len(nfs) == 3:
        nf = pf.add("nf3an", nfs, f"F/ {v} {ctx}")
    else:
        a = pf.add("nfan", nfs[:2], f"F/ {v} ( {parts[0]} /\\ {parts[1]} )")
        b = pf.add("nfan", nfs[2:], f"F/ {v} ( {parts[2]} /\\ {parts[3]} )")
        nf = pf.add("nfan", [a, b], f"F/ {v} {ctx}")
    return ctx, nf


def mapcl(pf, ctx, v, A):
    """` ( ctx -> A e. NN0 ) ` from ` ( v |-> A ) e. PrimRec ` and
    ` v e. NN0 ` ."""
    n = pf.get(ctx, f"{A} e. NN0")
    if n:
        return n
    l = pf.add("lsetpmptcl", [], f"( ( {PR(v, A)} /\\ {v} e. NN0 ) -> "
               f"{A} e. NN0 )")
    n = pf.add("syl2anc", [pf.need(ctx, PR(v, A)), pf.need(ctx, f"{v} e. NN0"),
                           l], imp(ctx, f"{A} e. NN0"))
    return pf.put(ctx, f"{A} e. NN0", n)


def valctx(pf, ctx, x, i):
    """The context ` ( ctx /\\ ( x e. NN0 /\\ i e. NN0 ) ) ` with facts."""
    V = f"( {ctx} /\\ ( {x} e. NN0 /\\ {i} e. NN0 ) )"
    pf.parent[V] = ctx
    pf.put(V, f"{x} e. NN0", pf.add("simprl", [], imp(V, f"{x} e. NN0")))
    pf.put(V, f"{i} e. NN0", pf.add("simprr", [], imp(V, f"{i} e. NN0")))
    return V


def mapval(pf, V, v, classes):
    """Replacements ` ( ( v |-> A ) ` v ) -> A ` for the cong engine."""
    repl = {}
    for A in classes:
        M = MP(v, A)
        e = pf.add("eqid", [], f"{M} = {M}")
        f = pf.add("fvmpt2", [e], f"( ( {v} e. NN0 /\\ {A} e. NN0 ) -> "
                   f"( {M} ` {v} ) = {A} )")
        s = pf.add("syl2anc", [pf.need(V, f"{v} e. NN0"), mapcl(pf, V, v, A),
                               f], imp(V, f"( {M} ` {v} ) = {A}"))
        repl[("fv", norm(M), v)] = (s, T_(A))
    return repl


def pairval(pf, V, Fm, d, body, x, i, classes, extra=None):
    """` ( V -> ( Fm ` ( x NCPair i ) ) = value ) ` for
    ` Fm = ( d e. NN0 |-> body ) ` , simplifying the components of the pair
    and the values of the mappings of ` classes ` at ` x ` ."""
    pair = ("op", x, "NCPair", i)
    s, b = fvmap(pf, V, Fm, d, body, pair)
    st, b = pairsimp(pf, V, b, [(x, i)])
    chain = [s] + st
    r, b = pf.cong(V, b, mapval(pf, V, x, classes))
    if r:
        chain.append(r)
    if extra:
        r, b = pf.cong(V, b, extra)
        if r:
            chain.append(r)
    return pf.trans(V, chain), b


def cng(pf, ctx, step):
    """Turns ` ( ctx -> ( p <-> q ) ) ` into the equation of the tests."""
    return pf.add("ifbid", [step], imp(ctx, "if ( " + " , 1 , 0 ) = if ( ".join(
        _top(split_imp(pf.F[step])[1], ("<->",))[1]) + " , 1 , 0 )"))


# ===========================================================================
# Cantor pairs of non-numbers, and general forms from paired forms.
# ===========================================================================
def thm_ncrcl():
    pf = Pf()
    Pm = "( x e. NN0 , y e. NN0 |-> ( ( ( ( x + y ) + 1 ) _C 2 ) + y ) )"
    d = pf.add("df-ncpair", [], f"NCPair = {Pm}")
    o = pf.add("ovex", [], "( ( ( ( x + y ) + 1 ) _C 2 ) + y ) e. _V")
    dm = pf.add("dmmpo", [d, o], "dom NCPair = ( NN0 X. NN0 )")
    C = "( A e. NN0 /\\ B e. NN0 )"
    n = pf.add("ndmovg", [], f"( ( dom NCPair = ( NN0 X. NN0 ) /\\ -. {C} ) "
               "-> ( A NCPair B ) = (/) )")
    n = pf.add("mpan", [dm, n], f"( -. {C} -> ( A NCPair B ) = (/) )")
    z = pf.add("nn0cn", [], "( (/) e. NN0 -> (/) e. CC )")
    z = pf.add("mto", ["0ncn", z], "-. (/) e. NN0")
    e = pf.add("eleq1", [], "( ( A NCPair B ) = (/) -> ( ( A NCPair B ) e. NN0 "
               "<-> (/) e. NN0 ) )")
    e = pf.add("mtbiri", [z, e], "( ( A NCPair B ) = (/) -> -. ( A NCPair B ) "
               "e. NN0 )")
    e = pf.add("syl", [n, e], f"( -. {C} -> -. ( A NCPair B ) e. NN0 )")
    concl = f"( ( A NCPair B ) e. NN0 -> {C} )"
    q = pf.add("con4i", [e], concl)
    T("lsetpncrcl", "The components of a Cantor pair that is a nonnegative "
      "integer are nonnegative integers.", concl, done(pf, "", q, concl),
      dv=["$d x y A $.", "$d x y B $."])


thm_ncrcl()

def comps(c, k):
    """The ` k ` components of the right nested Cantor pair ` c ` ."""
    out, cur = [], c
    for _ in range(k - 1):
        out.append(f"( NC1st ` {cur} )")
        cur = f"( NC2nd ` {cur} )"
    return out + [cur]


def nest(cl):
    return cl[0] if len(cl) == 1 else f"( {cl[0]} NCPair {nest(cl[1:])} )"


def primnest(pf, ctx, v, cl):
    """` ( ctx -> ( v |-> nest(cl) ) e. PrimRec ) ` ."""
    if len(cl) == 1:
        return pf.need(ctx, PR(v, cl[0]))
    a, b = pf.need(ctx, PR(v, cl[0])), primnest(pf, ctx, v, cl[1:])
    B = nest(cl[1:])
    pp = pf.add("primrecmptpair", [], f"( ( {PR(v, cl[0])} /\\ {PR(v, B)} )"
                f" -> {PR(v, nest(cl))} )")
    return pf.add("syl2anc", [a, b, pp], imp(ctx, PR(v, nest(cl))))


def gen(label, text, pr_label, body, classes, v="x", dv=(), pre=None):
    """The general mapping form of the paired theorem ` pr_label ` (mapping
    variable ` c ` , parameters paired as ` ( a NCPair ( b NCPair ... ) ) ` )
    by ~ primrecmptsb2 .  ` pre ` is an antecedent of the paired theorem
    (such as ` F e. PrimRec ` ), kept as the first conjunct."""
    pf = Pf()
    ctx, nf = setup(pf, v, classes, [pre] if pre else [])
    k = len(classes)
    A, B = classes[0], nest(classes[1:])
    E = body(*comps("n", k))
    C = body(*classes)
    H = f"( ( {A} e. NN0 /\\ {B} e. NN0 ) /\\ n = ( {A} NCPair {B} ) )"
    pf.put(H, f"{A} e. NN0", pf.add("simpll", [], imp(H, f"{A} e. NN0")))
    pf.put(H, f"{B} e. NN0", pf.add("simplr", [], imp(H, f"{B} e. NN0")))
    eq = pf.add("simpr", [], imp(H, f"n = ( {A} NCPair {B} )"))
    pairs = [(T_(A), T_(B))]
    rest = classes[1:]
    while len(rest) >= 2:
        P, a0, b0 = nest(rest), rest[0], nest(rest[1:])
        r = pf.add("lsetpncrcl", [], f"( {P} e. NN0 -> ( {a0} e. NN0 /\\ "
                   f"{b0} e. NN0 ) )")
        r = pf.add("syl", [pf.need(H, f"{P} e. NN0"), r],
                   imp(H, f"( {a0} e. NN0 /\\ {b0} e. NN0 )"))
        pf.put(H, f"{a0} e. NN0", pf.add("simpld", [r], imp(H, f"{a0} e. NN0")))
        pf.put(H, f"{b0} e. NN0", pf.add("simprd", [r], imp(H, f"{b0} e. NN0")))
        pairs.append((T_(a0), T_(b0)))
        rest = rest[1:]
    s1, b = pf.cong(H, T_(E), {"n": (eq, T_(f"( {A} NCPair {B} )"))})
    st, b = pairsimp(pf, H, b, pairs)
    assert R(b) == norm(C), (R(b), C)
    h = pf.trans(H, [s1] + st)
    l = pf.add("primrecmptsb2", [h], f"( ( {PR('n', E)} /\\ {PR(v, A)} /\\ "
               f"{PR(v, B)} ) -> {PR(v, C)} )")
    if pre:
        pn = pf.add(pr_label, [], imp(pre, PR("n", E)))
        pn = pf.add("syl", [pf.need(ctx, pre), pn], imp(ctx, PR("n", E)))
        j = pf.add("3jca", [pn, pf.need(ctx, PR(v, A)),
                            primnest(pf, ctx, v, classes[1:])],
                   imp(ctx, f"( {PR('n', E)} /\\ {PR(v, A)} /\\ "
                       f"{PR(v, B)} )"))
        q = pf.add("syl", [j, l], imp(ctx, PR(v, C)))
    else:
        l = pf.add("mp3an1", [pf.add(pr_label, [], PR("n", E)), l],
                   f"( ( {PR(v, A)} /\\ {PR(v, B)} ) -> {PR(v, C)} )")
        q = pf.add("syl2anc", [pf.need(ctx, PR(v, A)), primnest(
            pf, ctx, v, classes[1:]), l], imp(ctx, PR(v, C)))
    concl = imp(ctx, PR(v, C))
    T(label, text, concl, done(pf, ctx, q, concl),
      dv=[f"$d n {v} $."] + [f"$d n {c} $." for c in classes
                             if len(c) == 1] + list(dv) +
      ([f"$d n {v} F $."] if pre else []))


def closedT(pf, q, label, text, concl, dv=()):
    """Packs a theorem proved under ` T. ` ."""
    f = split_imp(pf.F[q])[1]
    r = pf.add("mptru", [q], f)
    T(label, text, concl, done(pf, "", r, concl), dv=dv)


# ===========================================================================
# Membership in a coded set.
# ===========================================================================
C1, C2 = "( NC1st ` c )", "( NC2nd ` c )"
C21, C22 = "( NC1st ` ( NC2nd ` c ) )", "( NC2nd ` ( NC2nd ` c ) )"


def thm_elpr():
    pf = Pf()
    ctx = "T."
    nf = pf.add("nftru", [], "F/ c T.")
    body = ("if ( ( NC1st ` ( NC1st ` d ) ) = ( ( NC2nd ` ( NC1st ` d ) ) "
            "NCNth ( NC2nd ` d ) ) , 1 , 0 )")
    Fm = MP("d", body)
    f1 = pf.prim(ctx, "d", body)
    V = valctx(pf, ctx, "c", "i")
    v1, b = pairval(pf, V, Fm, "d", body, "c", "i", [])
    E = f"E. i e. ( 0 ..^ {C2} ) {C1} = ( {C2} NCNth i )"
    assert R(b) == IF(f"{C1} = ( {C2} NCNth i )"), R(b)
    s1 = pf.add("lsetpbex", [nf, f1, pf.prim(ctx, "c", C2), v1],
                imp(ctx, PR("c", IF(E))))
    Z = f"{C1} = 0"
    s2 = pf.prim(ctx, "c", IF(Z))
    s3 = pf.add("lsetpnot", [], f"( {PR('c', IF(Z))} -> "
                f"{PR('c', IF('-. ' + Z))} )")
    s3 = pf.add("syl", [s2, s3], imp(ctx, PR("c", IF("-. " + Z))))
    C = f"( -. {Z} /\\ {E} )"
    s4 = pf.add("lsetpand", [], f"( ( {PR('c', IF('-. ' + Z))} /\\ "
                f"{PR('c', IF(E))} ) -> {PR('c', IF(C))} )")
    s4 = pf.add("syl2anc", [s3, s1, s4], imp(ctx, PR("c", IF(C))))
    Q = f"( {ctx} /\\ c e. NN0 )"
    pf.parent[Q] = ctx
    pf.put(Q, "c e. NN0", pf.add("simpr", [], imp(Q, "c e. NN0")))
    TE = f"{C1} e. ( LSetn ` {C2} )"
    e1 = pf.add("lsetpelb", [], imp(f"{C2} e. NN0", f"( {TE} <-> "
                                    f"( {C1} =/= 0 /\\ {E} ) )"))
    e1 = pf.add("syl", [pf.nn0(Q, C2), e1], imp(
        Q, f"( {TE} <-> ( {C1} =/= 0 /\\ {E} ) )"))
    e2 = pf.add("df-ne", [], f"( {C1} =/= 0 <-> -. {Z} )")
    e2 = pf.add("anbi1i", [e2], f"( ( {C1} =/= 0 /\\ {E} ) <-> {C} )")
    e3 = pf.add("bitr2di", [e1, e2], imp(Q, f"( {C} <-> {TE} )"))
    q = retargetd(pf, ctx, s4, "c", IF(C), IF(TE), cng(pf, Q, e3), nf)
    concl = PR("c", IF(TE))
    closedT(pf, q, "lsetpelpr", "Membership in the finite set coded by a "
            "number is a primitive recursive test, with the element and the "
            "code paired:  ` x ` is in the set coded by ` L ` exactly when it "
            "is nonzero and equals an entry below position ` L ` , by "
            "~ lsetpelb .", concl, dv=["$d c d i n $."])


thm_elpr()
gen("lsetpel", "Membership in the finite set coded by a number is a "
    "primitive recursive test, in mapping form:  ~ lsetpelpr .", "lsetpelpr",
    lambda a, l: IF(f"{a} e. ( LSetn ` {l} )"), ["A", "L"])


# ===========================================================================
# Inclusion of a coded set in a decidable class.
# ===========================================================================
SSHYPS = [("nf", "F/ x ph"), ("h1", "( ph -> F e. PrimRec )"),
          ("h2", "( ph -> K e. PrimRec )"),
          ("h3", "( ( ph /\\ ( x e. NN0 /\\ z e. NN0 ) ) -> "
                 "( F ` ( x NCPair z ) ) = if ( z e. Y , 1 , 0 ) )")]


def thm_ssg():
    pf = Pf(hyps=SSHYPS)
    pf.put("ph", "F e. PrimRec", "h1")
    pf.put("ph", "K e. PrimRec", "h2")
    Q = "( ( K ` ( NC1st ` d ) ) NCNth ( NC2nd ` d ) )"
    body = (f"if ( {Q} = 0 , 1 , ( F ` ( ( NC1st ` d ) NCPair {Q} ) ) )")
    Fm = MP("d", body)
    a = pf.prim("ph", "d", body)
    V = valctx(pf, "ph", "x", "i")
    kx = pf.add("primrecfvcl", [], "( ( K e. PrimRec /\\ x e. NN0 ) -> "
                "( K ` x ) e. NN0 )")
    kx = pf.add("syl2anc", [pf.need(V, "K e. PrimRec"), pf.need(V, "x e. NN0"),
                            kx], imp(V, "( K ` x ) e. NN0"))
    pf.put(V, "( K ` x ) e. NN0", kx)
    v1, b = pairval(pf, V, Fm, "d", body, "x", "i", [])
    Qx = "( ( K ` x ) NCNth i )"
    EQ = lambda z: f"( F ` ( x NCPair {z} ) ) = if ( {z} e. Y , 1 , 0 )"
    h = pf.add("anassrs", ["h3"], imp("( ( ph /\\ x e. NN0 ) /\\ z e. NN0 )",
                                      EQ("z")))
    h = pf.add("ralrimiva", [h], imp("( ph /\\ x e. NN0 )",
                                     f"A. z e. NN0 {EQ('z')}"))
    j = pf.add("jca", [pf.add("simpl", [], imp(V, "ph")),
                       pf.need(V, "x e. NN0")], imp(V, "( ph /\\ x e. NN0 )"))
    h = pf.add("syl", [j, h], imp(V, f"A. z e. NN0 {EQ('z')}"))
    W = f"( {V} /\\ z = {Qx} )"
    w = pf.add("simpr", [], imp(W, f"z = {Qx}"))
    wc, _ = pf.wcong(W, parse(EQ("z"), wff=True), {"z": (w, T_(Qx))})
    r = pf.add("rspcdv", [pf.nn0(V, Qx), wc], imp(
        V, f"( A. z e. NN0 {EQ('z')} -> {EQ(Qx)} )"))
    r = pf.add("mpd", [h, r], imp(V, EQ(Qx)))
    c, b2 = pf.cong(V, b, {T_(f"( F ` ( x NCPair {Qx} ) )"):
                           (r, T_(IF(f"{Qx} e. Y")))})
    PS = f"( {Qx} = 0 \\/ {Qx} e. Y )"
    o = pf.add("ifor", [], f"{IF(PS)} = {R(b2)}")
    v2 = pf.add("eqtr4di", [pf.trans(V, [v1, c]), o],
                imp(V, f"( {Fm} ` ( x NCPair i ) ) = {IF(PS)}"))
    kp = pf.add("primrecmptco", [], f"( ( {PR('x', 'x')} /\\ K e. PrimRec ) "
                f"-> {PR('x', '( K ` x )')} )")
    kp = pf.add("mpan", [pf.add("primrecmptid", [], PR("x", "x")), kp],
                f"( K e. PrimRec -> {PR('x', '( K ` x )')} )")
    kp = pf.add("syl", ["h2", kp], imp("ph", PR("x", "( K ` x )")))
    AL = f"A. i e. ( 0 ..^ ( K ` x ) ) {PS}"
    s = pf.add("lsetpbal", ["nf", a, kp, v2], imp("ph", PR("x", IF(AL))))
    Qq = "( ph /\\ x e. NN0 )"
    pf.parent[Qq] = "ph"
    pf.put(Qq, "x e. NN0", pf.add("simpr", [], imp(Qq, "x e. NN0")))
    kq = pf.add("primrecfvcl", [], "( ( K e. PrimRec /\\ x e. NN0 ) -> "
                "( K ` x ) e. NN0 )")
    kq = pf.add("syl2anc", [pf.need(Qq, "K e. PrimRec"),
                            pf.need(Qq, "x e. NN0"), kq],
                imp(Qq, "( K ` x ) e. NN0"))
    SS = "( LSetn ` ( K ` x ) ) C_ Y"
    e = pf.add("lsetpssb", [], imp("( K ` x ) e. NN0", f"( {SS} <-> {AL} )"))
    e = pf.add("syl", [kq, e], imp(Qq, f"( {SS} <-> {AL} )"))
    e = pf.add("bicomd", [e], imp(Qq, f"( {AL} <-> {SS} )"))
    q = retargetd(pf, "ph", s, "x", IF(AL), IF(SS), cng(pf, Qq, e))
    concl = imp("ph", PR("x", IF(SS)))
    T("lsetpssg", "Inclusion of the finite set coded by the value of a "
      "primitive recursive function ` K ` in a class ` Y ` depending on "
      "the parameter ` x ` is a primitive recursive test, if membership "
      "` z e. Y ` is tested by the primitive recursive function ` F ` at "
      "the pair of ` x ` and ` z ` .  By ~ lsetpssb and ~ lsetpbal .",
      concl, done(pf, "ph", q, concl), hyps=SSHYPS,
      dv=["$d d i n x z F $.", "$d d i n x z K $.", "$d d i n z ph $.",
          "$d d i n z Y $."])


thm_ssg()


def thm_sspr():
    pf = Pf()
    ctx = "T."
    nf = pf.add("nftru", [], "F/ c T.")
    Ad, Ld = "( NC2nd ` d )", "( NC2nd ` ( NC1st ` d ) )"
    body = IF(f"{Ad} e. ( LSetn ` {Ld} )")
    Fm = MP("d", body)
    f = pf.add("lsetpel", [], f"( ( {PR('d', Ad)} /\\ {PR('d', Ld)} ) -> "
               f"{PR('d', body)} )")
    f = pf.add("syl2anc", [pf.prim(ctx, "d", Ad), pf.prim(ctx, "d", Ld), f],
               imp(ctx, PR("d", body)))
    k = pf.a1i(ctx, pf.add("primrec1st", [], "NC1st e. PrimRec"))
    V = valctx(pf, ctx, "c", "z")
    v, b = pairval(pf, V, Fm, "d", body, "c", "z", [])
    assert R(b) == IF(f"z e. ( LSetn ` {C2} )"), R(b)
    q = pf.add("lsetpssg", [nf, f, k, v], imp(ctx, PR(
        "c", IF(f"( LSetn ` {C1} ) C_ ( LSetn ` {C2} )"))))
    closedT(pf, q, "lsetpsspr", "Inclusion between finite sets coded by "
            "numbers is a primitive recursive test, with the two codes "
            "paired.", PR("c", IF(f"( LSetn ` {C1} ) C_ ( LSetn ` {C2} )")),
            dv=["$d c d i n z $."])


thm_sspr()
gen("lsetpss", "Inclusion between finite sets coded by numbers is a "
    "primitive recursive test, in mapping form:  ~ lsetpsspr .", "lsetpsspr",
    lambda a, b: IF(f"( LSetn ` {a} ) C_ ( LSetn ` {b} )"), ["A", "B"])


def thm_eq():
    pf = Pf()
    ctx, nf = setup(pf, "x", ["A", "B"])
    S1 = "( LSetn ` A ) C_ ( LSetn ` B )"
    S2 = "( LSetn ` B ) C_ ( LSetn ` A )"
    pa, pb = pf.need(ctx, PR("x", "A")), pf.need(ctx, PR("x", "B"))
    s1 = pf.add("lsetpss", [], f"( ( {PR('x', 'A')} /\\ {PR('x', 'B')} ) -> "
                f"{PR('x', IF(S1))} )")
    s1 = pf.add("syl2anc", [pa, pb, s1], imp(ctx, PR("x", IF(S1))))
    s2 = pf.add("lsetpss", [], f"( ( {PR('x', 'B')} /\\ {PR('x', 'A')} ) -> "
                f"{PR('x', IF(S2))} )")
    s2 = pf.add("syl2anc", [pb, pa, s2], imp(ctx, PR("x", IF(S2))))
    C = f"( {S1} /\\ {S2} )"
    s3 = pf.add("lsetpand", [], f"( ( {PR('x', IF(S1))} /\\ "
                f"{PR('x', IF(S2))} ) -> {PR('x', IF(C))} )")
    s3 = pf.add("syl2anc", [s1, s2, s3], imp(ctx, PR("x", IF(C))))
    EQ = "( LSetn ` A ) = ( LSetn ` B )"
    e = pf.add("eqss", [], f"( {EQ} <-> {C} )")
    e = pf.add("bicomi", [e], f"( {C} <-> {EQ} )")
    q = retarget(pf, ctx, s3, "x", IF(C), IF(EQ), ifbi(pf, e))
    concl = imp(ctx, PR("x", IF(EQ)))
    T("lsetpeq", "Equality of finite sets coded by numbers is a primitive "
      "recursive test, in mapping form.", concl, done(pf, ctx, q, concl))


thm_eq()


def thm_eqpr():
    pf = Pf()
    EQ = f"( LSetn ` {C1} ) = ( LSetn ` {C2} )"
    s = pf.add("lsetpeq", [], f"( ( {PR('c', C1)} /\\ {PR('c', C2)} ) -> "
               f"{PR('c', IF(EQ))} )")
    s = pf.add("syl2anc", [pf.prim("T.", "c", C1), pf.prim("T.", "c", C2), s],
               imp("T.", PR("c", IF(EQ))))
    closedT(pf, s, "lsetpeqpr", "Equality of finite sets coded by numbers is "
            "a primitive recursive test, with the two codes paired.",
            PR("c", IF(EQ)))


thm_eqpr()


# ===========================================================================
# Membership in unions, singletons and pairs.
# ===========================================================================
def thm_elun():
    pf = Pf()
    P1, P2 = PR("x", IF("A e. U")), PR("x", IF("A e. W"))
    ctx = AND(P1, P2)
    O = "( A e. U \\/ A e. W )"
    s = pf.add("lsetpor", [], f"( ( {P1} /\\ {P2} ) -> {PR('x', IF(O))} )")
    e = pf.add("elun", [], f"( A e. ( U u. W ) <-> {O} )")
    e = pf.add("bicomi", [e], f"( {O} <-> A e. ( U u. W ) )")
    q = retarget(pf, ctx, s, "x", IF(O), IF("A e. ( U u. W )"), ifbi(pf, e))
    concl = imp(ctx, PR("x", IF("A e. ( U u. W )")))
    T("lsetpelun", "Membership in a union is a primitive recursive test if "
      "membership in each part is.", concl, done(pf, ctx, q, concl))


thm_elun()


def thm_elsn(label, text, classes, W, test, elref):
    pf = Pf()
    ctx, nf = setup(pf, "x", classes)
    pf.dep = set(classes)
    if len(classes) == 2:
        s = pf.prim(ctx, "x", IF(test))
    else:
        t1, t2 = _top(test, ("\\/",))[1]
        a, b = pf.prim(ctx, "x", IF(t1)), pf.prim(ctx, "x", IF(t2))
        s = pf.add("lsetpor", [], f"( ( {PR('x', IF(t1))} /\\ "
                   f"{PR('x', IF(t2))} ) -> {PR('x', IF(test))} )")
        s = pf.add("syl2anc", [a, b, s], imp(ctx, PR("x", IF(test))))
    Q = f"( {ctx} /\\ x e. NN0 )"
    pf.parent[Q] = ctx
    pf.put(Q, "x e. NN0", pf.add("simpr", [], imp(Q, "x e. NN0")))
    e = pf.add(elref, [], f"( A e. NN0 -> ( A e. {W} <-> {test} ) )")
    e = pf.add("syl", [mapcl(pf, Q, "x", "A"), e],
               imp(Q, f"( A e. {W} <-> {test} )"))
    e = pf.add("bicomd", [e], imp(Q, f"( {test} <-> A e. {W} )"))
    q = retargetd(pf, ctx, s, "x", IF(test), IF(f"A e. {W}"), cng(pf, Q, e),
                  nf)
    concl = imp(ctx, PR("x", IF(f"A e. {W}")))
    T(label, text, concl, done(pf, ctx, q, concl))


thm_elsn("lsetpelsn", "Membership in a singleton is a primitive recursive "
         "test, in mapping form.", ["A", "B"], "{ B }", "A = B", "elsng")
thm_elsn("lsetpelpair", "Membership in an unordered pair is a primitive "
         "recursive test, in mapping form.", ["A", "B", "C"], "{ B , C }",
         "( A = B \\/ A = C )", "elprg")


def memprim(pf, ctx, v, A, W):
    """` ( ctx -> ( v |-> if ( A e. W , 1 , 0 ) ) e. PrimRec ) ` for a class
    ` W ` built from coded sets, unions, singletons and pairs."""
    W = T_(W) if isinstance(W, str) else W
    A, Ws = R(T_(A)), R(W)
    goal = PR(v, IF(f"{A} e. {Ws}"))
    n = pf.get(ctx, goal)
    if n:
        return n
    P = lambda t: pf.prim(ctx, v, t)
    if W[0] == "fv" and W[1] == "LSetn":
        L = R(W[2])
        l = pf.add("lsetpel", [], f"( ( {PR(v, A)} /\\ {PR(v, L)} ) -> "
                   f"{goal} )")
        n = pf.add("syl2anc", [P(A), P(L), l], imp(ctx, goal))
    elif W[0] == "op" and W[2] == "u.":
        U, V2 = R(W[1]), R(W[3])
        a, b = memprim(pf, ctx, v, A, W[1]), memprim(pf, ctx, v, A, W[3])
        l = pf.add("lsetpelun", [], f"( ( {PR(v, IF(f'{A} e. {U}'))} /\\ "
                   f"{PR(v, IF(f'{A} e. {V2}'))} ) -> {goal} )")
        n = pf.add("syl2anc", [a, b, l], imp(ctx, goal))
    elif W[0] == "sn":
        B = R(W[1])
        l = pf.add("lsetpelsn", [], f"( ( {PR(v, A)} /\\ {PR(v, B)} ) -> "
                   f"{goal} )")
        n = pf.add("syl2anc", [P(A), P(B), l], imp(ctx, goal))
    elif W[0] == "pr":
        B, C = R(W[1]), R(W[2])
        l = pf.add("lsetpelpair", [], f"( ( {PR(v, A)} /\\ {PR(v, B)} /\\ "
                   f"{PR(v, C)} ) -> {goal} )")
        j = pf.add("3jca", [P(A), P(B), P(C)], imp(
            ctx, f"( {PR(v, A)} /\\ {PR(v, B)} /\\ {PR(v, C)} )"))
        n = pf.add("syl", [j, l], imp(ctx, goal))
    elif W[0] == "op" and W[2] == '"' and W[3][1] == "LSetn":
        F, L = R(W[1]), R(W[3][2])
        l = pf.add("lsetpelima", [], f"( ( {F} e. PrimRec /\\ {PR(v, A)} /\\ "
                   f"{PR(v, L)} ) -> {goal} )")
        j = pf.add("3jca", [pf.need(ctx, f"{F} e. PrimRec"), P(A), P(L)], imp(
            ctx, f"( {F} e. PrimRec /\\ {PR(v, A)} /\\ {PR(v, L)} )"))
        n = pf.add("syl", [j, l], imp(ctx, goal))
    else:
        raise ValueError("no membership rule for " + Ws)
    return pf.put(ctx, goal, n)


def subprim(pf, ctx, v, W, Z):
    """` ( ctx -> ( v |-> if ( W C_ Z , 1 , 0 ) ) e. PrimRec ) ` for
    ` Z = ( LSetn ` S ) ` and ` W ` built from coded sets, unions,
    singletons and pairs of sets."""
    W = T_(W) if isinstance(W, str) else W
    Ws = R(W)
    goal = PR(v, IF(f"{Ws} C_ {Z}"))
    if W[0] == "fv" and W[1] == "LSetn":
        L, S = R(W[2]), R(T_(Z)[2])
        l = pf.add("lsetpss", [], f"( ( {PR(v, L)} /\\ {PR(v, S)} ) -> "
                   f"{goal} )")
        return pf.add("syl2anc", [pf.prim(ctx, v, L), pf.prim(ctx, v, S), l],
                      imp(ctx, goal))
    if W[0] == "op" and W[2] == '"' and W[3][1] == "LSetn":
        F, G, S = R(W[1]), R(W[3][2]), R(T_(Z)[2])
        l = pf.add("lsetpimass", [], f"( ( {F} e. PrimRec /\\ {PR(v, G)} /\\ "
                   f"{PR(v, S)} ) -> {goal} )")
        j = pf.add("3jca", [pf.need(ctx, f"{F} e. PrimRec"), pf.prim(ctx, v, G),
                            pf.prim(ctx, v, S)], imp(
            ctx, f"( {F} e. PrimRec /\\ {PR(v, G)} /\\ {PR(v, S)} )"))
        return pf.add("syl", [j, l], imp(ctx, goal))
    if W[0] == "op" and W[2] == "u.":
        U, V2 = R(W[1]), R(W[3])
        C = f"( {U} C_ {Z} /\\ {V2} C_ {Z} )"
        a, b = subprim(pf, ctx, v, W[1], Z), subprim(pf, ctx, v, W[3], Z)
        l = pf.add("lsetpand", [], f"( ( {PR(v, IF(f'{U} C_ {Z}'))} /\\ "
                   f"{PR(v, IF(f'{V2} C_ {Z}'))} ) -> {PR(v, IF(C))} )")
        s = pf.add("syl2anc", [a, b, l], imp(ctx, PR(v, IF(C))))
        e = pf.add("unss", [], f"( {C} <-> {Ws} C_ {Z} )")
    elif W[0] == "sn":
        B = R(W[1])
        C = f"{B} e. {Z}"
        s = memprim(pf, ctx, v, B, Z)
        e = pf.add("snss", [vex(pf, W[1])], f"( {C} <-> {Ws} C_ {Z} )")
    elif W[0] == "pr":
        B, B2 = R(W[1]), R(W[2])
        C = f"( {B} e. {Z} /\\ {B2} e. {Z} )"
        a, b = memprim(pf, ctx, v, B, Z), memprim(pf, ctx, v, B2, Z)
        l = pf.add("lsetpand", [], f"( ( {PR(v, IF(f'{B} e. {Z}'))} /\\ "
                   f"{PR(v, IF(f'{B2} e. {Z}'))} ) -> {PR(v, IF(C))} )")
        s = pf.add("syl2anc", [a, b, l], imp(ctx, PR(v, IF(C))))
        e = pf.add("prss", [vex(pf, W[1]), vex(pf, W[2])],
                   f"( {C} <-> {Ws} C_ {Z} )")
    else:
        raise ValueError("no inclusion rule for " + Ws)
    return retarget(pf, ctx, s, v, IF(C), IF(f"{Ws} C_ {Z}"), ifbi(pf, e))


# ===========================================================================
# The equations used by the rules.
# ===========================================================================
def eqpr(label, text, k, rhs, pre=None):
    """` ( c |-> if ( ( LSetn ` s ) = rhs , 1 , 0 ) ) e. PrimRec ` with the
    ` k ` parameters ` s , ... ` right nested in ` c ` , under the
    antecedent ` pre ` if given."""
    pf = Pf()
    if pre:
        ctx = pre
        pf.put(ctx, ctx, pf.add("id", [], imp(ctx, ctx)))
        nf = pf.add("nfv", [], f"F/ c {ctx}")
    else:
        ctx = "T."
        nf = pf.add("nftru", [], "F/ c T.")
    pc = comps("c", k)
    S, W = pc[0], rhs(*pc[1:])
    Z = f"( LSetn ` {S} )"
    pd = comps("( NC1st ` d )", k)
    Wd = rhs(*pd[1:])
    body = IF(f"( NC2nd ` d ) e. {Wd}")
    f = memprim(pf, ctx, "d", "( NC2nd ` d )", Wd)
    V = valctx(pf, ctx, "c", "z")
    v, b = pairval(pf, V, MP("d", body), "d", body, "c", "z", [])
    assert R(b) == IF(f"z e. {norm(W)}"), R(b)
    kk = pf.a1i(ctx, pf.add("primrec1st", [], "NC1st e. PrimRec"))
    S1 = f"{Z} C_ {norm(W)}"
    S2 = f"{norm(W)} C_ {Z}"
    a = pf.add("lsetpssg", [nf, f, kk, v], imp(ctx, PR("c", IF(S1))))
    b = subprim(pf, ctx, "c", W, Z)
    C = f"( {S1} /\\ {S2} )"
    l = pf.add("lsetpand", [], f"( ( {PR('c', IF(S1))} /\\ "
               f"{PR('c', IF(S2))} ) -> {PR('c', IF(C))} )")
    s = pf.add("syl2anc", [a, b, l], imp(ctx, PR("c", IF(C))))
    EQ = f"{Z} = {norm(W)}"
    e = pf.add("eqss", [], f"( {EQ} <-> {C} )")
    e = pf.add("bicomi", [e], f"( {C} <-> {EQ} )")
    q = retarget(pf, ctx, s, "c", IF(C), IF(EQ), ifbi(pf, e))
    if pre:
        concl = imp(ctx, PR("c", IF(EQ)))
        T(label, text, concl, done(pf, ctx, q, concl),
          dv=["$d c d i n z $.", "$d c d i n z F $."])
    else:
        closedT(pf, q, label, text, PR("c", IF(EQ)), dv=["$d c d i n z $."])


EQS = [
    ("sn", 3, lambda g, x: f"( ( LSetn ` {g} ) u. {{ {x} }} )", "S G X",
     "the union of the set coded by ` g ` and the singleton of ` x ` ",
     "( s NCPair ( g NCPair x ) )"),
    ("prs", 4, lambda g, x, y: f"( ( LSetn ` {g} ) u. {{ {x} , {y} }} )",
     "S G X Y", "the union of the set coded by ` g ` and the pair of ` x ` "
     "and ` y ` ", "( s NCPair ( g NCPair ( x NCPair y ) ) )"),
    ("un", 3, lambda g, h: f"( ( LSetn ` {g} ) u. ( LSetn ` {h} ) )",
     "S G H", "the union of the sets coded by ` g ` and ` h ` ",
     "( s NCPair ( g NCPair h ) )"),
    ("pair", 3, lambda x, y: f"{{ {x} , {y} }}", "S X Y",
     "the pair of ` x ` and ` y ` ", "( s NCPair ( x NCPair y ) )"),
    ("sing", 2, lambda x: f"{{ {x} }}", "S X", "the singleton of ` x ` ",
     "( s NCPair x )"),
]
for nm, k, rhs, cls, words, pairing in EQS:
    eqpr(f"lsetpeq{nm}pr", "The test whether the set coded by ` s ` is "
         f"{words}is primitive recursive, with the parameters paired as "
         f"` c = {pairing} ` .  For use in the checker of coded "
         "derivations.", k, rhs)
    gen(f"lsetpeq{nm}", "The test whether the set coded by ` S ` is "
        f"{words.replace('` g `', '` G `').replace('` h `', '` H `').replace('` x `', '` X `').replace('` y `', '` Y `')}"
        f"is primitive recursive, in mapping form:  ~ lsetpeq{nm}pr .",
        f"lsetpeq{nm}pr",
        lambda s0, *r, rhs=rhs: IF(f"( LSetn ` {s0} ) = {rhs(*r)}"),
        cls.split())


# ===========================================================================
# Inclusion in a decidable set.
# ===========================================================================
def thm_ssdec():
    pf = Pf()
    Dm = "( n e. NN0 |-> if ( n e. A , 1 , 0 ) )"
    ctx = f"{Dm} e. PrimRec"
    pf.put(ctx, ctx, pf.add("id", [], imp(ctx, ctx)))
    nf = pf.add("nfv", [], f"F/ l {ctx}")
    body = f"( {Dm} ` ( NC2nd ` d ) )"
    f = pf.prim(ctx, "d", body)
    k = pf.a1i(ctx, pf.add("primrecid", [], "( _I |` NN0 ) e. PrimRec"))
    V = valctx(pf, ctx, "l", "z")
    v1, b = pairval(pf, V, MP("d", body), "d", body, "l", "z", [])
    v2, b = fvmap(pf, V, Dm, "n", "if ( n e. A , 1 , 0 )", "z")
    v = pf.trans(V, [v1, v2])
    I = "( ( _I |` NN0 ) ` l )"
    S0 = f"( LSetn ` {I} ) C_ A"
    s = pf.add("lsetpssg", [nf, f, k, v], imp(ctx, PR("l", IF(S0))))
    Q = f"( {ctx} /\\ l e. NN0 )"
    i = pf.add("fvresi", [], f"( l e. NN0 -> {I} = l )")
    i = pf.add("syl", [pf.add("simpr", [], imp(Q, "l e. NN0")), i],
               imp(Q, f"{I} = l"))
    S1 = "( LSetn ` l ) C_ A"
    e, b2 = pf.cong(Q, T_(IF(S0)), {T_(I): (i, "l")})
    assert R(b2) == IF(S1)
    q = retargetd(pf, ctx, s, "l", IF(S0), IF(S1), e, nf)
    concl = imp(ctx, PR("l", IF(S1)))
    T("lsetpssdec", "If membership in ` A ` is a primitive recursive test, "
      "then so is the inclusion of the finite set coded by ` l ` in ` A ` .",
      concl, done(pf, ctx, q, concl),
      dv=["$d d i l n z $.", "$d d i l n z A $."])


thm_ssdec()


# ===========================================================================
# Images under a primitive recursive function.
# ===========================================================================
def thm_elimab():
    pf = Pf()
    e = "( L NCNth i )"
    C0 = "( F Fn NN0 /\\ L e. NN0 )"
    pf.put(C0, "F Fn NN0", pf.add("simpl", [], imp(C0, "F Fn NN0")))
    pf.put(C0, "L e. NN0", pf.add("simpr", [], imp(C0, "L e. NN0")))
    LS = "( LSetn ` L )"
    EY = f"E. y e. {LS} ( F ` y ) = A"
    PSI = f"( {e} =/= 0 /\\ ( F ` {e} ) = A )"
    EI = f"E. i e. ( 0 ..^ L ) {PSI}"
    s0 = pf.add("sstri", [pf.add("lsetnss", [], f"{LS} C_ NN"), "nnssnn0"],
                f"{LS} C_ NN0")
    s1 = pf.add("fvelimab", [], f"( ( F Fn NN0 /\\ {LS} C_ NN0 ) -> "
                f"( A e. ( F \" {LS} ) <-> {EY} ) )")
    s1 = pf.add("syl2anc", [pf.need(C0, "F Fn NN0"), pf.a1i(C0, s0), s1],
                imp(C0, f"( A e. ( F \" {LS} ) <-> {EY} )"))
    # (->)
    C1 = pf.ext(C0, f"y e. {LS}")
    D = pf.ext(C1, "( F ` y ) = A")
    EIy = f"E. i e. ( 0 ..^ L ) y = {e}"
    k = pf.add("lsetpelb", [], imp("L e. NN0", f"( y e. {LS} <-> "
                                   f"( y =/= 0 /\\ {EIy} ) )"))
    k = pf.add("syl", [pf.need(D, "L e. NN0"), k],
               imp(D, f"( y e. {LS} <-> ( y =/= 0 /\\ {EIy} ) )"))
    k = pf.add("mpbid", [pf.need(D, f"y e. {LS}"), k],
               imp(D, f"( y =/= 0 /\\ {EIy} )"))
    pf.put(D, "y =/= 0", pf.add("simpld", [k], imp(D, "y =/= 0")))
    ke = pf.add("simprd", [k], imp(D, EIy))
    D2 = pf.ext(pf.ext(D, "i e. ( 0 ..^ L )"), f"y = {e}")
    a = pf.add("eqnetrrd", [pf.need(D2, f"y = {e}"), pf.need(D2, "y =/= 0")],
               imp(D2, f"{e} =/= 0"))
    b = pf.add("fveq2d", [pf.need(D2, f"y = {e}")],
               imp(D2, f"( F ` y ) = ( F ` {e} )"))
    b = pf.add("eqtr3d", [b, pf.need(D2, "( F ` y ) = A")],
               imp(D2, f"( F ` {e} ) = A"))
    ab = pf.add("jca", [a, b], imp(D2, PSI))
    ab = pf.add("ex", [ab], imp(pf.parent[D2], f"( y = {e} -> {PSI} )"))
    ab = pf.add("reximdva", [ab], imp(D, f"( {EIy} -> {EI} )"))
    ab = pf.add("mpd", [ke, ab], imp(D, EI))
    ab = pf.add("ex", [ab], imp(C1, f"( ( F ` y ) = A -> {EI} )"))
    to = pf.add("rexlimdva", [ab], imp(C0, f"( {EY} -> {EI} )"))
    # (<-)
    G = pf.ext(pf.ext(C0, "i e. ( 0 ..^ L )"), PSI)
    ej = "( L NCNth j )"
    EJ = f"E. j e. ( 0 ..^ L ) {e} = {ej}"
    h = pf.add("oveq2", [], f"( j = i -> {ej} = {e} )")
    h = pf.add("eqeq2d", [h], f"( j = i -> ( {e} = {ej} <-> {e} = {e} ) )")
    w = pf.add("rspcev", [h], f"( ( i e. ( 0 ..^ L ) /\\ {e} = {e} ) -> "
               f"{EJ} )")
    w = pf.add("syl2anc", [pf.need(G, "i e. ( 0 ..^ L )"),
                           pf.add("eqidd", [], imp(G, f"{e} = {e}")), w],
               imp(G, EJ))
    n0 = pf.add("simpld", [pf.need(G, PSI)], imp(G, f"{e} =/= 0"))
    fe = pf.add("simprd", [pf.need(G, PSI)], imp(G, f"( F ` {e} ) = A"))
    w = pf.add("jca", [n0, w], imp(G, f"( {e} =/= 0 /\\ {EJ} )"))
    m = pf.add("lsetpelb", [], imp("L e. NN0", f"( {e} e. {LS} <-> "
                                   f"( {e} =/= 0 /\\ {EJ} ) )"))
    m = pf.add("syl", [pf.need(G, "L e. NN0"), m],
               imp(G, f"( {e} e. {LS} <-> ( {e} =/= 0 /\\ {EJ} ) )"))
    m = pf.add("mpbird", [w, m], imp(G, f"{e} e. {LS}"))
    h = pf.add("fveq2", [], f"( y = {e} -> ( F ` y ) = ( F ` {e} ) )")
    h = pf.add("eqeq1d", [h], f"( y = {e} -> ( ( F ` y ) = A <-> "
               f"( F ` {e} ) = A ) )")
    r = pf.add("rspcev", [h], f"( ( {e} e. {LS} /\\ ( F ` {e} ) = A ) -> "
               f"{EY} )")
    r = pf.add("syl2anc", [m, fe, r], imp(G, EY))
    r = pf.add("ex", [r], imp(pf.parent[G], f"( {PSI} -> {EY} )"))
    fro = pf.add("rexlimdva", [r], imp(C0, f"( {EI} -> {EY} )"))
    b = pf.add("impbid", [to, fro], imp(C0, f"( {EY} <-> {EI} )"))
    concl = imp(C0, f"( A e. ( F \" {LS} ) <-> {EI} )")
    q = pf.add("bitrd", [s1, b], concl)
    T("lsetpelimab", "Membership in the image of the finite set coded by "
      "` L ` only needs the entries below position ` L ` .", concl,
      done(pf, "", q, concl), dv=["$d i j y A $.", "$d i j y F $.",
                                  "$d i j y L $."])


thm_elimab()


def thm_elimapr():
    pf = Pf()
    ctx = "F e. PrimRec"
    pf.put(ctx, ctx, pf.add("id", [], imp(ctx, ctx)))
    nf = pf.add("nfv", [], f"F/ c {ctx}")
    ed = "( ( NC2nd ` ( NC1st ` d ) ) NCNth ( NC2nd ` d ) )"
    body = (f"if ( {ed} = 0 , 0 , if ( ( F ` {ed} ) = ( NC1st ` ( NC1st ` "
            "d ) ) , 1 , 0 ) )")
    f = pf.prim(ctx, "d", body)
    V = valctx(pf, ctx, "c", "i")
    v1, b = pairval(pf, V, MP("d", body), "d", body, "c", "i", [])
    e = f"( {C2} NCNth i )"
    Y = IF(f"( F ` {e} ) = {C1}")
    assert R(b) == f"if ( {e} = 0 , 0 , {Y} )", R(b)
    PSI = f"( {e} =/= 0 /\\ ( F ` {e} ) = {C1} )"
    a = pf.add("ifan", [], f"{IF(PSI)} = if ( {e} =/= 0 , {Y} , 0 )")
    bb = ifbi(pf, pf.add("df-ne", [], f"( {e} =/= 0 <-> -. {e} = 0 )"), Y, "0")
    c = pf.add("ifnot", [], f"if ( -. {e} = 0 , {Y} , 0 ) = {R(b)}")
    c = pf.add("3eqtri", [a, bb, c], f"{IF(PSI)} = {R(b)}")
    v2 = pf.add("eqtr4di", [v1, c], imp(V, f"( {MP('d', body)} ` ( c NCPair "
                                        f"i ) ) = {IF(PSI)}"))
    EI = f"E. i e. ( 0 ..^ {C2} ) {PSI}"
    s = pf.add("lsetpbex", [nf, f, pf.prim(ctx, "c", C2), v2],
               imp(ctx, PR("c", IF(EI))))
    Q = f"( {ctx} /\\ c e. NN0 )"
    pf.parent[Q] = ctx
    pf.put(Q, "c e. NN0", pf.add("simpr", [], imp(Q, "c e. NN0")))
    fm = pf.add("primrecf", [], f"( F e. PrimRec -> F : NN0 --> NN0 )")
    fn = pf.add("ffnd", [fm], "( F e. PrimRec -> F Fn NN0 )")
    TE = f"{C1} e. ( F \" ( LSetn ` {C2} ) )"
    m = pf.add("lsetpelimab", [], f"( ( F Fn NN0 /\\ {C2} e. NN0 ) -> "
               f"( {TE} <-> {EI} ) )")
    m = pf.add("syl2anc", [pf.add("adantr", [fn], imp(Q, "F Fn NN0")),
                           pf.nn0(Q, C2), m], imp(Q, f"( {TE} <-> {EI} )"))
    m = pf.add("bicomd", [m], imp(Q, f"( {EI} <-> {TE} )"))
    q = retargetd(pf, ctx, s, "c", IF(EI), IF(TE), cng(pf, Q, m), nf)
    concl = imp(ctx, PR("c", IF(TE)))
    T("lsetpelimapr", "Membership in the image of a finite set coded by a "
      "number under a primitive recursive function ` F ` is a primitive "
      "recursive test, with the element and the code paired.", concl,
      done(pf, ctx, q, concl), dv=["$d c d i n F $."])


thm_elimapr()
gen("lsetpelima", "Membership in the image of a finite set coded by a "
    "number under a primitive recursive function ` F ` is a primitive "
    "recursive test, in mapping form:  ~ lsetpelimapr .", "lsetpelimapr",
    lambda a, l: IF(f"{a} e. ( F \" ( LSetn ` {l} ) )"), ["A", "L"],
    pre="F e. PrimRec")


def thm_imasspr():
    pf = Pf()
    ctx = "F e. PrimRec"
    pf.put(ctx, ctx, pf.add("id", [], imp(ctx, ctx)))
    nf = pf.add("nfv", [], f"F/ c {ctx}")
    Ad, Ld = "( F ` ( NC2nd ` d ) )", "( NC2nd ` ( NC1st ` d ) )"
    body = IF(f"{Ad} e. ( LSetn ` {Ld} )")
    f = pf.add("lsetpel", [], f"( ( {PR('d', Ad)} /\\ {PR('d', Ld)} ) -> "
               f"{PR('d', body)} )")
    f = pf.add("syl2anc", [pf.prim(ctx, "d", Ad), pf.prim(ctx, "d", Ld), f],
               imp(ctx, PR("d", body)))
    k = pf.a1i(ctx, pf.add("primrec1st", [], "NC1st e. PrimRec"))
    fm = pf.add("primrecf", [], "( F e. PrimRec -> F : NN0 --> NN0 )")
    fn = pf.add("ffnd", [fm], "( F e. PrimRec -> F Fn NN0 )")
    V = valctx(pf, ctx, "c", "z")
    v1, b = pairval(pf, V, MP("d", body), "d", body, "c", "z", [])
    LS = f"( LSetn ` {C2} )"
    Y = f"( `' F \" {LS} )"
    assert R(b) == IF(f"( F ` z ) e. {LS}"), R(b)
    p1 = pf.add("elpreima", [], f"( F Fn NN0 -> ( z e. {Y} <-> ( z e. NN0 "
                f"/\\ ( F ` z ) e. {LS} ) ) )")
    p1 = pf.add("adantr", [pf.add("syl", [fn, p1], imp(
        ctx, f"( z e. {Y} <-> ( z e. NN0 /\\ ( F ` z ) e. {LS} ) )"))],
        imp(V, f"( z e. {Y} <-> ( z e. NN0 /\\ ( F ` z ) e. {LS} ) )"))
    p2 = pf.add("ibar", [], f"( z e. NN0 -> ( ( F ` z ) e. {LS} <-> "
                f"( z e. NN0 /\\ ( F ` z ) e. {LS} ) ) )")
    p2 = pf.add("syl", [pf.need(V, "z e. NN0"), p2], imp(
        V, f"( ( F ` z ) e. {LS} <-> ( z e. NN0 /\\ ( F ` z ) e. {LS} ) )"))
    p3 = pf.add("bitr4d", [p2, p1], imp(V, f"( ( F ` z ) e. {LS} <-> "
                                        f"z e. {Y} )"))
    v = pf.trans(V, [v1, cng(pf, V, p3)])
    S0 = f"( LSetn ` {C1} ) C_ {Y}"
    s = pf.add("lsetpssg", [nf, f, k, v], imp(ctx, PR("c", IF(S0))))
    ff = pf.add("syl", [pf.need(ctx, ctx), fm], imp(ctx, "F : NN0 --> NN0"))
    fu = pf.add("ffun", [], "( F : NN0 --> NN0 -> Fun F )")
    fu = pf.add("syl", [ff, fu], imp(ctx, "Fun F"))
    fd = pf.add("fdm", [], "( F : NN0 --> NN0 -> dom F = NN0 )")
    fd = pf.add("syl", [ff, fd], imp(ctx, "dom F = NN0"))
    s0 = pf.add("sstri", [pf.add("lsetnss", [], f"( LSetn ` {C1} ) C_ NN"),
                          "nnssnn0"], f"( LSetn ` {C1} ) C_ NN0")
    sd = pf.add("sseqtrrd", [pf.a1i(ctx, s0), fd],
                imp(ctx, f"( LSetn ` {C1} ) C_ dom F"))
    S1 = f"( F \" ( LSetn ` {C1} ) ) C_ {LS}"
    m = pf.add("funimass3", [], f"( ( Fun F /\\ ( LSetn ` {C1} ) C_ dom F ) "
               f"-> ( {S1} <-> {S0} ) )")
    m = pf.add("syl2anc", [fu, sd, m], imp(ctx, f"( {S1} <-> {S0} )"))
    m = pf.add("bicomd", [m], imp(ctx, f"( {S0} <-> {S1} )"))
    Q = f"( {ctx} /\\ c e. NN0 )"
    pf.parent[Q] = ctx
    m = pf.add("adantr", [m], imp(Q, f"( {S0} <-> {S1} )"))
    q = retargetd(pf, ctx, s, "c", IF(S0), IF(S1), cng(pf, Q, m), nf)
    concl = imp(ctx, PR("c", IF(S1)))
    T("lsetpimasspr", "Inclusion of the image of a finite set coded by a "
      "number under a primitive recursive function ` F ` in another coded "
      "set is a primitive recursive test, with the two codes paired.",
      concl, done(pf, ctx, q, concl), dv=["$d c d i n z F $."])


thm_imasspr()
gen("lsetpimass", "Inclusion of the image of a finite set coded by a "
    "number under a primitive recursive function ` F ` in another coded "
    "set is a primitive recursive test, in mapping form:  ~ lsetpimasspr .",
    "lsetpimasspr",
    lambda g, s0: IF(f"( F \" ( LSetn ` {g} ) ) C_ ( LSetn ` {s0} )"),
    ["G", "S"], pre="F e. PrimRec")

eqpr("lsetpeqimapr", "The test whether the set coded by ` s ` is the union "
     "of the image of the set coded by ` g ` under the primitive recursive "
     "function ` F ` and the singleton of ` x ` is primitive recursive, "
     "with the parameters paired as ` c = ( s NCPair ( g NCPair x ) ) ` .",
     3, lambda g, x: f"( ( F \" ( LSetn ` {g} ) ) u. {{ {x} }} )",
     pre="F e. PrimRec")
gen("lsetpeqima", "The test whether the set coded by ` S ` is the union "
    "of the image of the set coded by ` G ` under the primitive recursive "
    "function ` F ` and the singleton of ` X ` is primitive recursive, in "
    "mapping form:  ~ lsetpeqimapr .", "lsetpeqimapr",
    lambda s0, g, x: IF(f"( LSetn ` {s0} ) = ( ( F \" ( LSetn ` {g} ) ) u. "
                        f"{{ {x} }} )"), ["S", "G", "X"], pre="F e. PrimRec")


# ===========================================================================
# The decoder of derivation steps.
# ===========================================================================
def thm_dconc():
    pf = Pf()
    body = "( NC1st ` if ( m <_ 1 , 0 , ( m - 1 ) ) )"
    Fw = MP("m", body)
    p = pf.prim("T.", "m", body)
    p = pf.add("mptru", [p], f"{Fw} e. PrimRec")
    D = "d e. NN"
    pf.put(D, "d e. NN0", pf.add("nnnn0", [], imp(D, "d e. NN0")))
    v1, b = fvmap(pf, D, Fw, "m", body, "d")
    D1 = f"( {D} /\\ d <_ 1 )"
    o = pf.add("nnle1eq1", [], imp(D, "( d <_ 1 <-> d = 1 )"))
    o = pf.add("biimpa", [o], imp(D1, "d = 1"))
    o = pf.add("oveq1d", [o], imp(D1, "( d - 1 ) = ( 1 - 1 )"))
    o = pf.add("eqtrdi", [o, "1m1e0"], imp(D1, "( d - 1 ) = 0"))
    o = pf.add("eqcomd", [o], imp(D1, "0 = ( d - 1 )"))
    o2 = pf.add("eqidd", [], imp(f"( {D} /\\ -. d <_ 1 )",
                                 "( d - 1 ) = ( d - 1 )"))
    i = pf.add("ifeqda", [o, o2], imp(D, "if ( d <_ 1 , 0 , ( d - 1 ) ) = "
                                      "( d - 1 )"))
    i = pf.add("fveq2d", [i], imp(D, f"{R(b)} = ( NC1st ` ( d - 1 ) )"))
    df = pf.add("df-dconcn", [], "DConcn = ( d e. NN |-> ( NC1st ` ( d - 1 ) "
                ") )")
    c = pf.add("fvmpt2", [df], "( ( d e. NN /\\ ( NC1st ` ( d - 1 ) ) e. _V "
               ") -> ( DConcn ` d ) = ( NC1st ` ( d - 1 ) ) )")
    c = pf.add("mpan2", [pf.add("fvex", [], "( NC1st ` ( d - 1 ) ) e. _V"),
                         c], imp(D, "( DConcn ` d ) = ( NC1st ` ( d - 1 ) )"))
    e = pf.add("eqtr4d", [pf.trans(D, [v1, i]), c],
               imp(D, f"( {Fw} ` d ) = ( DConcn ` d )"))
    e = pf.add("rgen", [e], f"A. d e. NN ( {Fw} ` d ) = ( DConcn ` d )")
    h = pf.add("fveq1", [], f"( f = {Fw} -> ( f ` d ) = ( {Fw} ` d ) )")
    h = pf.add("eqeq1d", [h], f"( f = {Fw} -> ( ( f ` d ) = ( DConcn ` d ) "
               f"<-> ( {Fw} ` d ) = ( DConcn ` d ) ) )")
    h = pf.add("ralbidv", [h], f"( f = {Fw} -> ( A. d e. NN ( f ` d ) = "
               f"( DConcn ` d ) <-> A. d e. NN ( {Fw} ` d ) = "
               "( DConcn ` d ) ) )")
    concl = "E. f e. PrimRec A. d e. NN ( f ` d ) = ( DConcn ` d )"
    q = pf.add("rspcev", [h], f"( ( {Fw} e. PrimRec /\\ A. d e. NN ( {Fw} "
               f"` d ) = ( DConcn ` d ) ) -> {concl} )")
    q = pf.add("mp2an", [p, e, q], concl)
    T("lsetpdconc", "The decoder ` DConcn ` of the conclusions of "
      "derivation steps agrees on positive integers with a primitive "
      "recursive function, namely the first component of ` ( d - 1 ) ` "
      "computed with truncated subtraction ~ primrecmptsub .", concl, done(pf, "", q, concl),
      dv=["$d d f m $."])


thm_dconc()
