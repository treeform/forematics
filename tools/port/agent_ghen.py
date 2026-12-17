"""The Lindenbaum-Henkin construction:  every consistent theory of sentences
` T ` extends to a Henkin set of formulas without bound variables, that is
a set that is deductively closed, consistent, complete and has witnesses
for its existential formulas.  The witnesses are free variables:  the
formula with code ` N ` is processed at step ` N ` , and if it is
` ( E.n `` p ) ` its witness is ` ( FVar `` N ) ` , which is fresh because
a free variable with index at least the code of a formula does not occur in
it.  The construction is a course-of-values recursion over ` NN0 ` with
` frecs ` .  Foundation proves the completeness theorem differently, by
the search tree of the sequent calculus, so the theorems have no Lean
counterpart."""
import re
import textwrap

import agent_glkr as K
import agent_gtcl as GT
import agent_gfsc as GF
from agent_glkr import Pf, Ctx, conj, rr, mp, ex

AUTHOR = "opus"
MOD = None
INFRA = ("This is part of the Lindenbaum-Henkin construction, which has no "
         "counterpart in Foundation (Foundation proves completeness "
         "differently).")

S0 = "( SForm ` 0 )"
S1 = "( SForm ` 1 )"
T0 = "( STerm ` 0 )"
BOUND = ["a", "b", "c", "d", "e", "f", "g", "h", "i", "j", "k", "l", "m",
         "n", "o", "p", "q", "r", "s", "t", "u", "v", "w", "x", "y", "z"]
# Bound variables of the recursion, never distinct from ` D ` .
RECV = ["x", "g", "q", "v", "y"]
RCLS = ["D", "G", "Z"]


def MI(i="I"):
    return K.MI(i)


SH = "( k e. NN0 |-> ( FVar ` ( k + 1 ) ) )"


def FR(A, r):
    return f"( ( FFRewn ` {A} ) ` {r} )"


def TFR(A, r):
    return f"( ( TFRewn ` {r} ) ` {A} )"


def WIT(p, n):
    return f"( 0 ( FSubst ` {p} ) ( FVar ` {n} ) )"


def WS(n):
    """The set of witnesses added at step ` n ` ."""
    return (f"{{ v e. {S0} | E. q e. {S1} ( {n} = ( E.n ` q ) /\\ v = "
            f"{WIT('q', n)} ) }}")


def COND(n, sg):
    return f"( {n} e. {S0} /\\ -. ( T u. ( {sg} u. {{ {n} }} ) ) |-n F.n )"


def VAL(n, sg):
    return f"if ( {COND(n, sg)} , ( {{ {n} }} u. {WS(n)} ) , (/) )"


def VALZ(n, sg):
    return f"if ( {COND(n, sg)} , ( {{ {n} }} u. ( Z ` {n} ) ) , (/) )"


C = VALZ("x", "U. ran g")
ZF = f"( y e. _V |-> {WS('y')} )"
OP = f"( x e. _V , g e. _V |-> {C} )"
HYPS = [("d", "|- D = frecs ( < , NN0 , G )"), ("g", f"|- G = {OP}"),
        ("z", f"|- Z = {ZF}")]
HY = ["d", "g", "z"]


def SG(n):
    """The formulas added before step ` n ` ."""
    return f"U. ( D \" ( 0 ..^ {n} ) )"


HH = "( T u. U. ran D )"


def FRESH(X, i):
    return f"A. w e. {X} {FR('w', MI(i))} = ( FSh ` w )"


# Statements of existing theorems.
LEM = K.LEM


def lem(label):
    return K.lem(label)


def gl(*labels):
    """Registers statements for the ` ap ` of agent_gfsc."""
    for l in labels:
        if l not in GF.LEM:
            GF.LEM[l] = lem(l)


# Trees with binary relations ` ( "br" , a , rel , b ) ` for the
# frameworks of agent_gtcl and agent_gfsc.
_GFR = GF.R


def R2(t):
    if isinstance(t, tuple) and t[0] == "br":
        return f"{R2(t[1])} {t[2]} {R2(t[3])}"
    return _GFR(t)


GF.R = R2
GT.R = R2
GF.WFF = GF.WFF + ("br",)


class St(GF.Steps):
    def cong(self, ctx, t, m):
        if isinstance(t, tuple) and t[0] == "br":
            a, sa = self.cong(ctx, t[1], m)
            b, sb = self.cong(ctx, t[3], m)
            if sa is None and sb is None:
                return t, None
            new = ("br", a, t[2], b)
            sa = sa or self.refl(ctx, t[1])
            sb = sb or self.refl(ctx, t[3])
            return new, self.add("breq12d", f"{sa} {sb}",
                                 self.eqf(ctx, t, new))
        return super().cong(ctx, t, m)


# A parser and congruence prover for the set.mm syntax used here.

INFIX = {"u.", '"', "`", "i^i", "o.", "|`", "X."}
PREFIX = {"U.": "unieqd", "ran": "rneqd", "~P": "pweqd", "dom": "dmeqd"}
RELS = ("e.", "C_", "=", '"', "Fn", "|-n", ":", "<", "<_", "=/=", "e/")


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
    if x in PREFIX:
        j, a = pclass(t, i + 1)
        return j, ("pre", t[i:j], x, a)
    if x == "frecs":
        assert t[i + 1] == "("
        j, a = pclass(t, i + 2)
        assert t[j] == ","
        k, b = pclass(t, j + 1)
        assert t[k] == ","
        l, d = pclass(t, k + 1)
        assert t[l] == ")"
        return l + 1, ("frecs", t[i:l + 1], a, b, d)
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
        if t[i + 2] == "e.":
            j, d = pclass(t, i + 3)
            if t[j] == "|":
                k, b = pwff(t, j + 1)
                assert t[k] == "}"
                return k + 1, ("rab", t[i:k + 1], t[i + 1], d, b)
        j, a = pclass(t, i + 1)
        if t[j] == "}":
            return j + 1, ("sn", t[i:j + 1], a)
        assert t[j] == ","
        k, b = pclass(t, j + 1)
        assert t[k] == "}"
        return k + 1, ("pr", t[i:k + 1], a, b)
    if x == "(":
        if t[i + 2] == "e." and t[i + 1] in BOUND:
            j, d = pclass(t, i + 3)
            if t[j] == "|->":
                k, b = pclass(t, j + 1)
                assert t[k] == ")"
                return k + 1, ("mpt", t[i:k + 1], t[i + 1], d, b)
            if t[j] == "," and t[j + 2] == "e.":
                k, d2 = pclass(t, j + 3)
                assert t[k] == "|->"
                l, b = pclass(t, k + 1)
                assert t[l] == ")"
                return l + 1, ("mpo", t[i:l + 1], t[i + 1], d, t[j + 1], d2,
                               b)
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
    if x in ("A.", "E.") and t[i + 2] == "e.":
        v = t[i + 1]
        j, dom = pclass(t, i + 3)
        k, body = pwff(t, j)
        return k, ("ral" if x == "A." else "rex", t[i:k], v, dom, body)
    if x in ("A.", "E."):
        v = t[i + 1]
        k, body = pwff(t, i + 2)
        return k, ("al" if x == "A." else "ex", t[i:k], v, body)
    if x == "-.":
        j, a = pwff(t, i + 1)
        return j, ("not", t[i:j], a)
    if x == "(":
        e = close(t, i, "(", ")")
        if e + 1 >= len(t) or t[e + 1] not in RELS:
            j, a = pwff(t, i + 1)
            op = t[j]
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


def cparse(text):
    t = text.split()
    j, n = pclass(t, 0)
    assert j == len(t), text
    return n


def txt(n):
    return " ".join(n[1])


K.parse = parse


CEQ = {"u.": "uneq12d", '"': "imaeq12d", "`": "fveq12d", "i^i": "ineq12d",
       "o.": "coeq12d", "|`": "reseq12d", "X.": "xpeq12d"}
WEQ = {"/\\": "anbi12d", "->": "imbi12d", "an3": "3anbi123d",
       "<->": "bibi12d", "\\/": "orbi12d", "or3": "3orbi123d"}
REQ = {"e.": "eleq12d", "C_": "sseq12d", "=": "eqeq12d"}


def occurs(n, m):
    s = " " + txt(n) + " "
    return any(" " + k + " " in s for k in m)


def rw(P, ph, n, m, wff=False):
    """Proves ` ( ph -> old = new ) ` (or ` <-> ` for a wff) where ` m `
    maps texts of subterms to pairs of the new text and a step.  Returns
    the new text and the step, or the old text and None."""
    old = txt(n)
    if old in m:
        return m[old]
    if not occurs(n, m):
        return old, None
    k = n[0]
    sym = "<->" if wff else "="

    def kids(cs, w):
        out = []
        for c, isw in zip(cs, w):
            out.append(rw(P, ph, c, m, isw))
        return out

    def refl(c, isw, r):
        if r[1] is not None:
            return r[1]
        o = txt(c)
        if isw:
            return P.s("biidd", [], f"|- ( {ph} -> ( {o} <-> {o} ) )")
        return P.s("eqidd", [], f"|- ( {ph} -> {o} = {o} )")

    def build(new, ref, cs, w, rs):
        hs = [refl(c, isw, r) for c, isw, r in zip(cs, w, rs)]
        if wff:
            st = f"|- ( {ph} -> ( {old} <-> {new} ) )"
        else:
            st = f"|- ( {ph} -> {old} = {new} )"
        return new, P.s(ref, hs, st)

    def bound(v):
        for key, (val, _) in m.items():
            assert v not in key.split() and v not in val.split(), (v, key)

    if k == "pre":
        (r,) = kids([n[3]], [False])
        return build(f"{n[2]} {r[0]}", PREFIX[n[2]], [n[3]], [False], [r])
    if k == "sn":
        (r,) = kids([n[2]], [False])
        return build(f"{{ {r[0]} }}", "sneqd", [n[2]], [False], [r])
    if k == "pr":
        rs = kids(n[2:4], [False, False])
        return build(f"{{ {rs[0][0]} , {rs[1][0]} }}", "preq12d", n[2:4],
                     [False, False], rs)
    if k == "bin":
        rs = kids([n[3], n[4]], [False, False])
        return build(f"( {rs[0][0]} {n[2]} {rs[1][0]} )", CEQ[n[2]],
                     [n[3], n[4]], [False, False], rs)
    if k == "ov":
        a, o, b = n[2:5]
        rs = kids([o, a, b], [False] * 3)
        return build(f"( {rs[1][0]} {rs[0][0]} {rs[2][0]} )", "oveq123d",
                     [o, a, b], [False] * 3, rs)
    if k == "if":
        rs = kids(n[2:5], [True, False, False])
        return build(f"if ( {rs[0][0]} , {rs[1][0]} , {rs[2][0]} )",
                     "ifbieq12d", n[2:5], [True, False, False], rs)
    if k == "mpt":
        bound(n[2])
        assert not occurs(n[3], m)
        (r,) = kids([n[4]], [False])
        return build(f"( {n[2]} e. {txt(n[3])} |-> {r[0]} )", "mpteq2dv",
                     [n[4]], [False], [r])
    if k in ("mpo", "frecs"):
        raise ValueError("rewriting inside an operation")
    if k == "ab":
        bound(n[2])
        (r,) = kids([n[3]], [True])
        return build(f"{{ {n[2]} | {r[0]} }}", "abbidv", [n[3]], [True], [r])
    if k == "rab":
        bound(n[2])
        rs = kids([n[3], n[4]], [False, True])
        new = f"{{ {n[2]} e. {rs[0][0]} | {rs[1][0]} }}"
        if rs[0][1] is None:
            return build(new, "rabbidv", [n[4]], [True], rs[1:])
        return build(new, "rabeqbidv", [n[3], n[4]], [False, True], rs)
    if k in ("ral", "rex"):
        bound(n[2])
        rs = kids([n[3], n[4]], [False, True])
        new = f"{'A.' if k == 'ral' else 'E.'} {n[2]} e. {rs[0][0]} {rs[1][0]}"
        if rs[0][1] is None:
            return build(new, k + "bidv", [n[4]], [True], rs[1:])
        return build(new, k + "eqbidv", [n[3], n[4]], [False, True], rs)
    if k in ("al", "ex"):
        bound(n[2])
        (r,) = kids([n[3]], [True])
        q = "A." if k == "al" else "E."
        return build(f"{q} {n[2]} {r[0]}", "albidv" if k == "al" else
                     "exbidv", [n[3]], [True], [r])
    if k == "not":
        (r,) = kids([n[2]], [True])
        return build(f"-. {r[0]}", "notbid", [n[2]], [True], [r])
    if k == "rel":
        rs = kids([n[3], n[4]], [False, False])
        new = f"{rs[0][0]} {n[2]} {rs[1][0]}"
        return build(new, REQ.get(n[2], "breq12d"), [n[3], n[4]],
                     [False, False], rs)
    if k == "map":
        rs = kids(n[2:5], [False] * 3)
        new = f"{rs[0][0]} : {rs[1][0]} --> {rs[2][0]}"
        return build(new, "feq123d", n[2:5], [False] * 3, rs)
    if k in ("an3", "or3"):
        rs = kids(n[2:5], [True] * 3)
        o = "/\\" if k == "an3" else "\\/"
        new = f"( {rs[0][0]} {o} {rs[1][0]} {o} {rs[2][0]} )"
        return build(new, WEQ[k], n[2:5], [True] * 3, rs)
    if k in WEQ:
        rs = kids(n[2:4], [True, True])
        new = f"( {rs[0][0]} {k} {rs[1][0]} )"
        return build(new, WEQ[k], n[2:4], [True, True], rs)
    raise ValueError(k)


def rwv(P, var, val, text, wff=True):
    """Proves ` ( var = val -> ( text <-> text' ) ) ` ; returns new, step."""
    ph = f"{var} = {val}"
    i = P.s("id", [], f"|- ( {ph} -> {ph} )")
    n = parse(text) if wff else cparse(text)
    new, st = rw(P, ph, n, {var: (val, i)}, wff)
    if st is None:
        if wff:
            st = P.s("biidd", [], f"|- ( {ph} -> ( {text} <-> {text} ) )")
        else:
            st = P.s("eqidd", [], f"|- ( {ph} -> {text} = {text} )")
    return new, st


def cases(c, cond, fn, goal):
    """Proves ` goal ` under ` c ` by cases on ` cond ` ; ` fn ` gets the
    context and True or False and must prove ` goal ` there."""
    P = c.P
    c1 = c.sub(cond)
    fn(c1, True)
    c2 = c.sub(f"-. {cond}")
    fn(c2, False)
    n = P.s("pm2.61dan", [c1.get(goal), c2.get(goal)],
            f"|- ( {c.s} -> {goal} )")
    c.facts[goal] = n
    return goal


def inst(c, rhs, vals):
    """Instantiates the restricted universal fact ` rhs ` at ` vals ` ,
    which must be known members of the domains."""
    cur = rhs
    for val in vals:
        n = parse(cur)
        assert n[0] == "ral"
        v, dom, body = n[2], txt(n[3]), n[4]
        new, e = rwv(c.P, v, val, txt(body))
        r = c.P.s("rspcv", [e], f"|- ( {val} e. {dom} -> ( {cur} -> {new} ) )")
        c.add("sylc", [f"{val} e. {dom}", cur, r], new)
        cur = new
    return cur


def dvlines(t, nod=()):
    """Distinct variable lines:  the bound variables are distinct from each
    other and from the class variables, except the pairs in ` nod ` ."""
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
            if (b, v) not in nod:
                out.append(f"$d {b} {v} $.")
    return out


ALL = []
NOD = [(b, c) for b in RECV for c in RCLS if (b, c) not in
       [("x", "Z"), ("g", "Z")]]


PAD = ["", "d", "df", "def", "defn", "defin", "define", "defines"]


def hypname(label, base, stmt):
    """A name for the hypothesis whose wrapped lines, as written by
    build.py, stay within 79 characters."""
    for pad in PAD:
        name = base + pad
        lines = textwrap.wrap(f"{label}.{name} $e {stmt} $.", 75,
                              break_long_words=False,
                              break_on_hyphens=False)
        if all(len(x) <= 73 for x in lines[1:]):
            return name
    raise ValueError(label)


def rename(steps, old, new):
    out = []
    for st in steps:
        hs = " ".join(new if h == old else h for h in st[2].split())
        out.append((st[0], st[1], hs) + tuple(st[3:]))
    return out


def thm(label, text, concl, steps, hyps=(), nod=NOD):
    if not concl.startswith("|- "):
        concl = "|- " + concl
    out = []
    for name, stmt in hyps:
        new = hypname(label, name, stmt)
        steps = rename(steps, name, new)
        out.append((new, stmt))
    hyps = out
    t = dict(label=label, lean=None, module=MOD, text=f"{text}  {INFRA}",
             hyps=list(hyps), concl=concl, steps=steps)
    t["dvlines"] = dvlines(t, set(nod))
    ALL.append(t)
    LEM[label] = concl[3:]
    GF.LEM[label] = concl[3:]
    return t


# 1. Freshness of free variables by size.

def ffix(steps):
    """Steps of agent_gfsc use the hypothesis field as a string."""
    out = []
    for s in steps:
        if len(s) > 3:
            out.append((s[0], s[1], s[2], s[3]))
        else:
            out.append(s)
    return out


AGREE = "A. j e. NN0 ( j < B -> ( R ` j ) = ( S ` j ) )"
RS = f"( R : NN0 --> {T0} /\\ S : NN0 --> {T0} )"
AG_TREE = ("ral", "j", "NN0", ("imp", ("br", "j", "<", "B"),
                                ("eq", ("fv", "R", "j"), ("fv", "S", "j"))))


def rbase(S, ph, first, L):
    """Base context of the agreement lemmas."""
    base = GT.Ctx(S, ph)
    base.add("c1", "simp1", "", first)
    base.add("as", "simpld", base.get("c1"), f"A e. ( {L} ` N )")
    base.add("ab", "simprd", base.get("c1"), "A <_ B")
    base.add("c2", "simp2", "", RS)
    base.add("rm", "simpld", base.get("c2"), f"R : NN0 --> {T0}")
    base.add("sm", "simprd", base.get("c2"), f"S : NN0 --> {T0}")
    base.add("c3", "simp3", "", f"( B e. RR /\\ {AGREE} )")
    base.add("br", "simpld", base.get("c3"), "B e. RR")
    base.add("ag", "simprd", base.get("c3"), AGREE)
    gl("rznsmap")
    GF.ap(base, "rznsmap", ["rm"], key="rv", S="R", L="0")
    GF.ap(base, "rznsmap", ["sm"], key="sv", S="S", L="0")
    return base


def below(d, x, x0, y, ylt):
    """From ` ylt : y < x ` and the hypothesis ` h : x <_ B ` , the step
    ` y <_ B ` ; ` x0 ` , ` y0 ` facts of membership in ` NN0 ` ."""
    S = d.S
    yr = S.add("nn0red", d.get(y + "0") if d.has(y + "0") else y + "0",
               f"( {d.s} -> {y} e. RR )")
    xr = S.add("nn0red", x0, f"( {d.s} -> {x} e. RR )")
    lt = S.add("ltletrd", f"{yr} {xr} {d.get('br')} {ylt} {d.get('h')}",
               f"( {d.s} -> {y} < B )")
    return lt, S.add("ltled", f"{yr} {d.get('br')} {lt}",
                     f"( {d.s} -> {y} <_ B )")


def henktrag():
    gl("stermdm", "tfrewnbvar", "tfrewnfvar", "tfrewnzero", "tfrewnone",
       "tfrewnpln", "tfrewnmun", "tcfvargt", "tcfvarcl", "tcplncl",
       "tcmuncl", "tcplngt1", "tcplngt2", "tcmungt1", "tcmungt2")
    S = St()
    first = "( A e. ( STerm ` N ) /\\ A <_ B )"
    ph = f"( {first} /\\ {RS} /\\ ( B e. RR /\\ {AGREE} ) )"
    base = rbase(S, ph, first, "STerm")
    GF.ap(base, "stermdm", ["as"], key="n", A="A", N="N")
    V = "( NN0 ^m NN0 )"
    TR = ("fv", ("fv", "TFRewn", "R"), "t")
    TS = ("fv", ("fv", "TFRewn", "S"), "t")
    P = ("imp", ("br", "t", "<_", "B"), ("eq", TR, TS))

    def px(X):
        return R2(GF.sub(P, {"t": X}))

    def tree(X):
        return GF.sub(P, {"t": X})

    def both(c, lab, keys, **m):
        e1 = GF.ap(c, lab, ["rv"] + keys, S="R", V=V, **m)
        e2 = GF.ap(c, lab, ["sv"] + keys, S="S", V=V, **m)
        return e1, e2

    def bv(c):
        e1, e2 = both(c, "tfrewnbvar", ["a0"], A="a")
        eq = S.add("eqtr4d", f"{e1} {e2}")
        return S.add("a1d", eq, f"( {c.s} -> {px('( BVar ` a )')} )")

    def fv(c):
        X = "( FVar ` a )"

        def body(d):
            g = GF.ap(d, "tcfvargt", ["a0"], A="a")
            x0 = GF.ap(d, "tcfvarcl", ["a0"], A="a")
            lt, _ = below(d, X, x0, "a", g)
            i = GF.Inst(d, AG_TREE, d.get("ag")).ral("a", "a0").imp(lt).st
            e1, e2 = both(d, "tfrewnfvar", ["a0"], A="a")
            return S.add("eqtr4d", f"{S.add('eqtrd', f'{e1} {i}')} {e2}")
        return GF.intro(c, tree(X), body)

    def const(k, X):
        def f(c):
            e1, e2 = both(c, f"tfrewn{k}", [])
            eq = S.add("eqtr4d", f"{e1} {e2}")
            return S.add("a1d", eq, f"( {c.s} -> {px(X)} )")
        return f

    def op(o, k):
        def f(c):
            X = f"( a {o} b )"

            def body(d):
                x0 = GF.ap(d, f"tc{k}cl", ["a0", "b0"], A="a", B="b")
                ih = []
                for v, j in (("a", 1), ("b", 2)):
                    g = GF.ap(d, f"tc{k}gt{j}", ["a0", "b0"], A="a", B="b")
                    _, le = below(d, X, x0, v, g)
                    ih.append(S.add("mpd", f"{le} {d.get('p' + v)}"))
                e1, e2 = both(d, f"tfrewn{k}", ["a0", "b0"], A="a", B="b")
                mid = S.add("oveq12d", " ".join(ih),
                            f"( {d.s} -> ( {TFR('a', 'R')} {o} "
                            f"{TFR('b', 'R')} ) = ( {TFR('a', 'S')} {o} "
                            f"{TFR('b', 'S')} ) )")
                return S.add("eqtr4d", f"{S.add('eqtrd', f'{e1} {mid}')} "
                             f"{e2}")
            return GF.intro(c, tree(X), body)
        return f

    cases_ = dict(bv=bv, fv=fv, zero=const("zero", "0n"),
                  one=const("one", "1n"), pln=op("+n", "pln"),
                  mun=op(".n", "mun"))
    st = GT.induct(S, base, "N", P, cases_, "A", base.get("as"))
    S.add("mpd", f"{base.get('ab')} {st}")
    return thm(
        "henktrag",
        "Two substitutions for free variables that agree on the indices "
        "below ` B ` have the same effect on a semiterm whose code is at "
        "most ` B ` , since a free variable ` ( FVar `` k ) ` in a term has "
        "an index below the code of the term ( ~ tcfvargt ).  Proved by "
        "structural induction with ~ stermind .",
        f"( {ph} -> {TFR('A', 'R')} = {TFR('A', 'S')} )", ffix(S.steps))


henktrag()


LT1 = {"eq": "fceqlt", "ne": "fcnelt", "lt": "fcltlt", "nlt": "fcnltlt",
       "an": "fcanlt", "or": "fcorlt"}


def henkfrag():
    gl("sfnegdm", "ffrewncl", "tfrewncl", "stermelnn0", "fcallt", "fcexlt",
       "ffrewnal0", "ffrewnex0", "ffrewntop", "ffrewnbot", "sformss")
    for k in LT1:
        gl(f"ffrewn{k}", LT1[k] + "1", LT1[k] + "2", f"fc{k}nn0")
    S = St()
    first = "( A e. ( SForm ` N ) /\\ A <_ B )"
    ph = f"( {first} /\\ {RS} /\\ ( B e. RR /\\ {AGREE} ) )"
    base = rbase(S, ph, first, "SForm")
    GF.ap(base, "sfnegdm", ["as"], key="nN", A="A", N="N")
    GF.fnn0(base, "A", "N", "as", "A0")
    P = ("imp", ("br", "y", "<_", "B"),
         ("eq", ("fv", ("fv", "FFRewn", "y"), "R"),
          ("fv", ("fv", "FFRewn", "y"), "S")))
    I = GF.Ind(S, P)

    def tree(X):
        return I.px("n", X)

    def tcl(d, v, r, lvl="n"):
        """Fact ` TFR(v, r) e. NN0 ` ."""
        key = f"t{v}{r}"
        if not d.has(key):
            s = GF.ap(d, "tfrewncl", [["s" + v, r.lower() + "m"]], A=v,
                      N=lvl, S=r)
            d.put(key, f"{TFR(v, r)} e. NN0",
                  GF.ap(d, "stermelnn0", [s], A=TFR(v, r), N=lvl))
        return key

    def fcl(d, v, r, lvl):
        key = f"f{v}{r}"
        if not d.has(key):
            s = GF.ap(d, "ffrewncl", [["f" + v, r.lower() + "m"]], A=v,
                      N=lvl, S=r)
            ss = S.a1(d.s, "sformss", f"( SForm ` {lvl} ) C_ NN0")
            d.put(key, f"{FR(v, r)} e. NN0",
                  S.add("sseldd", f"{ss} {s}",
                        f"( {d.s} -> {FR(v, r)} e. NN0 )"))
        return key

    def atom(c, k, o):
        X = f"( a {o} b )"

        def body(d):
            x0 = GF.ap(d, f"fc{k}nn0", ["a0", "b0"], A="a", B="b")
            eqs = []
            for v, j in (("a", 1), ("b", 2)):
                g = GF.ap(d, f"{LT1[k]}{j}", ["a0", "b0"], A="a", B="b")
                _, le = below(d, X, x0, v, g)
                eqs.append(GF.ap(d, "henktrag", [["s" + v, le], "c2", "c3"],
                                 A=v, N="n"))
            es = []
            for r in "RS":
                es.append(GF.ap(d, f"ffrewn{k}", [r.lower() + "v",
                                                  ["a0", "b0"],
                                                  [tcl(d, "a", r),
                                                   tcl(d, "b", r)]],
                                S=r, A="a", B="b"))
            mid = S.add("oveq12d", " ".join(eqs),
                        f"( {d.s} -> ( {TFR('a', 'R')} {o} {TFR('b', 'R')} "
                        f") = ( {TFR('a', 'S')} {o} {TFR('b', 'S')} ) )")
            return S.add("eqtr4d", f"{S.add('eqtrd', f'{es[0]} {mid}')} "
                         f"{es[1]}")
        return GF.intro(c, tree(X), body)

    def const(c, k, X):
        e1 = GF.ap(c, f"ffrewn{k}", ["rv"], S="R")
        e2 = GF.ap(c, f"ffrewn{k}", ["sv"], S="S")
        eq = S.add("eqtr4d", f"{e1} {e2}")
        return S.add("a1d", eq, f"( {c.s} -> {R2(tree(X))} )")

    def bin_(c, k, o):
        X = f"( a {o} b )"

        def body(d):
            x0 = GF.ap(d, f"fc{k}nn0", ["a0", "b0"], A="a", B="b")
            eqs = []
            for v, j in (("a", 1), ("b", 2)):
                g = GF.ap(d, f"{LT1[k]}{j}", ["a0", "b0"], A="a", B="b")
                _, le = below(d, X, x0, v, g)
                eqs.append(S.add("mpd", f"{le} {d.get('p' + v)}"))
            es = []
            for r in "RS":
                es.append(GF.ap(d, f"ffrewn{k}", [r.lower() + "v",
                                                  ["a0", "b0"],
                                                  [fcl(d, "a", r, "n"),
                                                   fcl(d, "b", r, "n")]],
                                S=r, A="a", B="b"))
            mid = S.add("oveq12d", " ".join(eqs),
                        f"( {d.s} -> ( {FR('a', 'R')} {o} {FR('b', 'R')} "
                        f") = ( {FR('a', 'S')} {o} {FR('b', 'S')} ) )")
            return S.add("eqtr4d", f"{S.add('eqtrd', f'{es[0]} {mid}')} "
                         f"{es[1]}")
        return GF.intro(c, tree(X), body)

    def quant(c, k, q, sk):
        X = f"( {q} ` a )"

        def body(d):
            x0 = GF.ap(d, f"fc{k}nn0", ["a0"], A="a")
            g = GF.ap(d, f"fc{k}lt", ["a0"], A="a")
            _, le = below(d, X, x0, "a", g)
            eq = S.add("mpd", f"{le} {d.get('pa')}")
            es = []
            for r in "RS":
                es.append(GF.ap(d, f"ffrewn{k}0", [r.lower() + "m", "a0",
                                                   fcl(d, "a", r,
                                                       "( n + 1 )")],
                                S=r, A="a"))
            mid = S.add("fveq2d", eq, f"( {d.s} -> ( {q} ` {FR('a', 'R')} "
                        f") = ( {q} ` {FR('a', 'S')} ) )")
            return S.add("eqtr4d", f"{S.add('eqtrd', f'{es[0]} {mid}')} "
                         f"{es[1]}")
        return GF.intro(c, tree(X), body)

    st = I.run(base, dict(atom=atom, const=const, bin=bin_, quant=quant),
               "N", "A", "nN", "as", "A0")
    S.add("mpd", f"{base.get('ab')} {st}")
    return thm(
        "henkfrag",
        "Two substitutions of closed terms for free variables that agree "
        "on the indices below ` B ` have the same effect on a semiformula "
        "whose code is at most ` B ` .  Proved by structural induction with "
        "~ sformind from ~ henktrag .",
        f"( {ph} -> {FR('A', 'R')} = {FR('A', 'S')} )", S.steps)


henkfrag()


def IFM(j, i="I"):
    return f"if ( {j} = {i} , ( FVar ` 0 ) , ( FVar ` ( {j} + 1 ) ) )"


def henkmiv():
    P = Pf()
    parts = ["J e. NN0", "J =/= I"]
    H = conj(parts)
    c = Ctx(P, H, parts=parts)
    _, h = rwv(P, "k", "J", IFM("k"), wff=False)
    q = P.s("eqid", [], f"|- {MI()} = {MI()}")
    f = P.s("fvex", [], f"|- ( FVar ` ( J + 1 ) ) e. _V")
    e1 = f"( {MI()} ` J ) = {IFM('J')}"
    f0 = P.s("fvex", [], "|- ( FVar ` 0 ) e. _V")
    i = P.s("ifex", [f0, f], f"|- {IFM('J')} e. _V")
    c.app("fvmpt", ["J e. NN0"], e1, hyps=[h, q, i])
    c.add("neneqd", ["J =/= I"], "-. J = I")
    e2 = f"{IFM('J')} = ( FVar ` ( J + 1 ) )"
    c.app("iffalse", ["-. J = I"], e2)
    goal = f"( {MI()} ` J ) = ( FVar ` ( J + 1 ) )"
    c.add("eqtrd", [e1, e2], goal)
    return thm(
        "henkmiv",
        "Value of the renaming of free variables used for generalization "
        "on the variable ` I ` ( ~ prvnrwnv ) at an index other than ` I ` "
        ":  it shifts the index.",
        f"( {H} -> {goal} )", P.steps)


def shmap(c):
    """The fact ` SH : NN0 --> ( STerm `` 0 ) ` ."""
    P = c.P
    z = P.s("0nn0", [], "|- 0 e. NN0")
    pk = P.s("peano2nn0", [], "|- ( k e. NN0 -> ( k + 1 ) e. NN0 )")
    sk = P.s("stermfvar", [], f"|- ( ( 0 e. NN0 /\\ ( k + 1 ) e. NN0 ) -> ( "
             f"FVar ` ( k + 1 ) ) e. {T0} )")
    fk = P.s("sylancr", [z, pk, sk], f"|- ( k e. NN0 -> ( FVar ` ( k + 1 ) "
             f") e. {T0} )")
    eq = P.s("eqid", [], f"|- {SH} = {SH}")
    fm = P.s("fmpti", [eq, fk], f"|- {SH} : NN0 --> {T0}")
    return c.add("a1i", [fm], f"{SH} : NN0 --> {T0}")


def henkfresh():
    P = Pf()
    parts = [f"A e. ( SForm ` N )", "I e. NN0", "A <_ I"]
    H = conj(parts)
    c = Ctx(P, H, parts=parts)
    M = K.mimap(c)
    shmap(c)
    c.add("nn0red", ["I e. NN0"], "I e. RR")
    cj = c.sub("j e. NN0")
    cl = cj.sub("j < I")
    cl.add("nn0red", ["j e. NN0"], "j e. RR")
    cl.add("ltned", ["j e. RR", "j < I"], "j =/= I")
    e1 = f"( {M} ` j ) = ( FVar ` ( j + 1 ) )"
    cl.app("henkmiv", ["j e. NN0", "j =/= I"], e1)
    _, h = rwv(P, "k", "j", "( FVar ` ( k + 1 ) )", wff=False)
    q = P.s("eqid", [], f"|- {SH} = {SH}")
    f = P.s("fvex", [], "|- ( FVar ` ( j + 1 ) ) e. _V")
    e2 = f"( {SH} ` j ) = ( FVar ` ( j + 1 ) )"
    cl.app("fvmpt", ["j e. NN0"], e2, hyps=[h, q, f])
    body = f"( {M} ` j ) = ( {SH} ` j )"
    cl.add("eqtr4d", [e1, e2], body)
    im = ex(cl, "j < I", body)
    ag = rr(cj, im, "j", "NN0")
    e3 = f"{FR('A', M)} = {FR('A', SH)}"
    c.app("henkfrag", [[f"A e. ( SForm ` N )", "A <_ I"],
                       [f"{M} : NN0 --> {T0}", f"{SH} : NN0 --> {T0}"],
                       ["I e. RR", ag]], e3)
    e4 = f"( FSh ` A ) = {FR('A', SH)}"
    c.app("ffrewnfsh", [f"A e. ( SForm ` N )"], e4)
    goal = f"{FR('A', M)} = ( FSh ` A )"
    c.add("eqtr4d", [e3, e4], goal)
    return thm(
        "henkfresh",
        "A free variable whose index is at least the code of a formula does "
        "not occur in it:  the renaming that moves ` I ` to 0 and shifts "
        "the other variables acts on the formula as the shift ` FSh ` , the "
        "form of freshness used by ~ prvnrwnv .  By ~ henkfrag and "
        "~ ffrewnfsh .",
        f"( {H} -> {goal} )", P.steps)


henkmiv()
henkfresh()


def henkwfresh():
    P = Pf()
    parts = [f"P e. {S1}", "( J e. NN0 /\\ I e. NN0 )", "( P <_ I /\\ J < I )"]
    H = conj(parts)
    c = Ctx(P, H, parts=parts)
    c.split(parts[1])
    c.split(parts[2])
    M = K.mimap(c)
    RM = f"{M} : NN0 --> {T0}"
    W = WIT("P", "J")
    FJ = "( FVar ` J )"
    c.cl("1nn0", "1 e. NN0")
    c.cl("0nn0", "0 e. NN0")
    c.app("stermfvar", ["1 e. NN0", "J e. NN0"], f"{FJ} e. ( STerm ` 1 )")
    T1 = f"{FJ} e. ( STerm ` 1 )"
    TF = TFR(FJ, M)
    e1 = f"{FR(W, M)} = ( 0 ( FSubst ` {FR('P', M)} ) {TF} )"
    c.app("ffrewnfsb", [f"P e. {S1}", RM, [T1, "0 e. NN0"]], e1)
    e2 = f"{FR('P', M)} = ( FSh ` P )"
    c.app("henkfresh", [f"P e. {S1}", "I e. NN0", "P <_ I"], e2)
    c.app("rznsmap", [RM], f"{M} e. ( NN0 ^m NN0 )")
    e3 = f"{TF} = ( {M} ` J )"
    c.app("tfrewnfvar", [f"{M} e. ( NN0 ^m NN0 )", "J e. NN0"], e3)
    c.add("nn0red", ["J e. NN0"], "J e. RR")
    c.add("ltned", ["J e. RR", "J < I"], "J =/= I")
    F1 = "( FVar ` ( J + 1 ) )"
    e4 = f"( {M} ` J ) = {F1}"
    c.app("henkmiv", ["J e. NN0", "J =/= I"], e4)
    e5 = f"{TF} = {F1}"
    c.add("eqtrd", [e3, e4], e5)
    e6 = f"( FSubst ` {FR('P', M)} ) = ( FSubst ` ( FSh ` P ) )"
    c.add("fveq2d", [e2], e6)
    c.add("eqidd", [], "0 = 0")
    G = f"( 0 ( FSubst ` ( FSh ` P ) ) {F1} )"
    e7 = f"( 0 ( FSubst ` {FR('P', M)} ) {TF} ) = {G}"
    c.add("oveq123d", [e6, "0 = 0", e5], e7)
    l = f"{FR(W, M)} = {G}"
    c.add("eqtrd", [e1, e7], l)
    e8 = f"( FSh ` {W} ) = ( 0 ( FSubst ` ( FSh ` P ) ) ( TSh ` {FJ} ) )"
    c.app("sformopshsubst", [f"P e. {S1}", T1, "0 e. NN0"], e8)
    e9 = f"( TSh ` {FJ} ) = {F1}"
    c.app("tshfvar", ["J e. NN0"], e9)
    e10 = f"( 0 ( FSubst ` ( FSh ` P ) ) ( TSh ` {FJ} ) ) = {G}"
    c.add("oveq2d", [e9], e10)
    r = f"( FSh ` {W} ) = {G}"
    c.add("eqtrd", [e8, e10], r)
    goal = f"{FR(W, M)} = ( FSh ` {W} )"
    c.add("eqtr4d", [l, r], goal)
    return thm(
        "henkwfresh",
        "A free variable ` ( FVar `` I ) ` does not occur in the instance of "
        "a formula ` P ` of level 1 at another free variable "
        "` ( FVar `` J ) ` with ` J < I ` , if ` P <_ I ` .  This makes the "
        "witnesses of the Henkin construction fresh for later steps.",
        f"( {H} -> {goal} )", P.steps)


henkwfresh()


# 2. One step of the construction.

def henkwcl():
    P = Pf()
    parts = [f"P e. {S1}", f"U e. {T0}"]
    H = conj(parts)
    c = Ctx(P, H, parts=parts)
    e = P.s("0p1e1", [], "|- ( 0 + 1 ) = 1")
    f = P.s("fveq2i", [e], f"|- ( SForm ` ( 0 + 1 ) ) = {S1}")
    b = P.s("eleq2i", [f], f"|- ( P e. ( SForm ` ( 0 + 1 ) ) <-> P e. {S1} )")
    b = P.s("biimpri", [b], f"|- ( P e. {S1} -> P e. ( SForm ` ( 0 + 1 ) ) )")
    c.add("syl", [f"P e. {S1}", b], "P e. ( SForm ` ( 0 + 1 ) )")
    goal = f"( 0 ( FSubst ` P ) U ) e. {S0}"
    c.app("sformopsubstlw", ["P e. ( SForm ` ( 0 + 1 ) )", f"U e. {T0}"],
          goal)
    return thm(
        "henkwcl",
        "The instance of a formula of level 1 at a closed term is a formula "
        "of level 0.",
        f"( {H} -> {goal} )", P.steps)


def henkwex():
    P = Pf()
    parts = ["N e. NN0", f"P e. {S1}", "N = ( E.n ` P )"]
    H = conj(parts)
    c = Ctx(P, H, parts=parts)
    W = WIT("P", "N")
    c.cl("0nn0", "0 e. NN0")
    c.app("stermfvar", ["0 e. NN0", "N e. NN0"], f"( FVar ` N ) e. {T0}")
    c.app("henkwcl", [f"P e. {S1}", f"( FVar ` N ) e. {T0}"], f"{W} e. {S0}")
    c.nn0("P", "1")
    cv = c.sub(f"v e. {S0}")
    cq = cv.sub(f"q e. {S1}")
    cq.nn0("q", "1")
    b1 = "( N = ( E.n ` q ) <-> ( E.n ` P ) = ( E.n ` q ) )"
    cq.add("eqeq1d", ["N = ( E.n ` P )"], b1)
    b2 = "( ( E.n ` P ) = ( E.n ` q ) <-> P = q )"
    cq.app("fcexeq", ["P e. NN0", "q e. NN0"], b2)
    b3 = "( P = q <-> q = P )"
    cq.cl("eqcom", b3)
    b4 = "( N = ( E.n ` q ) <-> q = P )"
    cq.add("3bitrd", [b1, b2, b3], b4)
    VW = f"v = {WIT('q', 'N')}"
    b5 = f"( ( N = ( E.n ` q ) /\\ {VW} ) <-> ( q = P /\\ {VW} ) )"
    cq.add("anbi1d", [b4], b5)
    E1 = f"E. q e. {S1} ( N = ( E.n ` q ) /\\ {VW} )"
    E2 = f"E. q e. {S1} ( q = P /\\ {VW} )"
    n = P.s("rexbidva", [cq.get(b5)], f"|- ( {cv.s} -> ( {E1} <-> {E2} ) )")
    cv.facts[f"( {E1} <-> {E2} )"] = n
    _, h = rwv(P, "q", "P", VW)
    b6 = f"( {E2} <-> v = {W} )"
    cv.app("ceqsrexv", [f"P e. {S1}"], b6, hyps=[h])
    b7 = f"( {E1} <-> v = {W} )"
    cv.add("bitrd", [f"( {E1} <-> {E2} )", b6], b7)
    r1 = f"{WS('N')} = {{ v e. {S0} | v = {W} }}"
    c.facts[r1] = P.s("rabbidva", [cv.get(b7)], f"|- ( {c.s} -> {r1} )")
    r2 = f"{{ v e. {S0} | v = {W} }} = {{ {W} }}"
    c.app("rabsn", [f"{W} e. {S0}"], r2)
    goal = f"{WS('N')} = {{ {W} }}"
    c.add("eqtrd", [r1, r2], goal)
    return thm(
        "henkwex",
        "The witness set of the Henkin construction at the code of an "
        "existential formula ` ( E.n `` P ) ` is the instance of ` P ` at "
        "the free variable with that code.",
        f"( {H} -> {goal} )", P.steps)


def henkwno():
    P = Pf()
    E = f"E. r e. {S1} N = ( E.n ` r )"
    Eq = f"E. q e. {S1} N = ( E.n ` q )"
    H = f"-. {E}"
    VW = f"v = {WIT('q', 'N')}"
    A = f"E. q e. {S1} ( N = ( E.n ` q ) /\\ {VW} )"
    r = P.s("r19.40", [], f"|- ( {A} -> ( {Eq} /\\ E. q e. {S1} {VW} ) )")
    s = P.s("simpld", [r], f"|- ( {A} -> {Eq} )")
    _, h = rwv(P, "q", "r", "N = ( E.n ` q )")
    cb = P.s("cbvrexvw", [h], f"|- ( {Eq} <-> {E} )")
    s = P.s("sylib", [s, cb], f"|- ( {A} -> {E} )")
    n = P.s("con3i", [s], f"|- ( {H} -> -. {A} )")
    a = P.s("ralrimivw", [n], f"|- ( {H} -> A. v e. {S0} -. {A} )")
    b = P.s("rabeq0", [], f"|- ( {WS('N')} = (/) <-> A. v e. {S0} -. {A} )")
    P.s("sylibr", [a, b], f"|- ( {H} -> {WS('N')} = (/) )")
    return thm(
        "henkwno",
        "The witness set of the Henkin construction at a code that is not "
        "an existential formula is empty.",
        f"( {H} -> {WS('N')} = (/) )", P.steps)


def henkwfr():
    P = Pf()
    parts = ["N e. NN0", "I e. NN0", "N < I"]
    H = conj(parts)
    c = Ctx(P, H, parts=parts)
    M = MI()
    cw = c.sub(f"w e. {WS('N')}")
    VW = f"v = {WIT('q', 'N')}"
    WW = f"w = {WIT('q', 'N')}"
    PW = f"E. q e. {S1} ( N = ( E.n ` q ) /\\ {WW} )"
    _, h = rwv(P, "v", "w", f"E. q e. {S1} ( N = ( E.n ` q ) /\\ {VW} )")
    b = P.s("elrab", [h], f"|- ( w e. {WS('N')} <-> ( w e. {S0} /\\ {PW} ) )")
    cw.add("sylib", [f"w e. {WS('N')}", b], f"( w e. {S0} /\\ {PW} )")
    cw.split(f"( w e. {S0} /\\ {PW} )")
    WW = f"w = {WIT('r', 'N')}"
    PR = f"E. r e. {S1} ( N = ( E.n ` r ) /\\ {WW} )"
    _, h = rwv(P, "q", "r", f"( N = ( E.n ` q ) /\\ w = {WIT('q', 'N')} )")
    cb = P.s("cbvrexvw", [h], f"|- ( {PW} <-> {PR} )")
    cw.add("sylib", [PW, cb], PR)
    PW = PR
    cq = cw.sub(f"r e. {S1}").sub(f"( N = ( E.n ` r ) /\\ {WW} )")
    cq.split(f"( N = ( E.n ` r ) /\\ {WW} )")
    cq.nn0("r", "1")
    cq.app("fcexlt", ["r e. NN0"], "r < ( E.n ` r )")
    cq.add("eqcomd", ["N = ( E.n ` r )"], "( E.n ` r ) = N")
    cq.add("breqtrd", ["r < ( E.n ` r )", "( E.n ` r ) = N"], "r < N")
    for v in "rNI":
        cq.add("nn0red", [f"{v} e. NN0"], f"{v} e. RR")
    cq.add("lttrd", ["r e. RR", "N e. RR", "I e. RR", "r < N", "N < I"],
           "r < I")
    cq.add("ltled", ["r e. RR", "I e. RR", "r < I"], "r <_ I")
    W = WIT("r", "N")
    e1 = f"{FR(W, M)} = ( FSh ` {W} )"
    cq.app("henkwfresh", [f"r e. {S1}", ["N e. NN0", "I e. NN0"],
                          ["r <_ I", "N < I"]], e1)
    cq.add("fveq2d", [WW], f"( FFRewn ` w ) = ( FFRewn ` {W} )")
    e2 = f"{FR('w', M)} = {FR(W, M)}"
    cq.add("fveq1d", [f"( FFRewn ` w ) = ( FFRewn ` {W} )"], e2)
    e3 = f"( FSh ` w ) = ( FSh ` {W} )"
    cq.add("fveq2d", [WW], e3)
    body = f"{FR('w', M)} = ( FSh ` w )"
    e4 = f"{FR('w', M)} = ( FSh ` {W} )"
    cq.add("eqtrd", [e2, e1], e4)
    cq.add("eqtr4d", [e4, e3], body)
    cw.facts[body] = P.s("r19.29a", [cq.get(body), cw.get(PW)],
                         f"|- ( {cw.s} -> {body} )")
    rr(cw, body, "w", WS("N"))
    goal = FRESH(WS("N"), "I")
    return thm(
        "henkwfr",
        "The witnesses added at step ` N ` of the Henkin construction do not "
        "contain the free variable ` ( FVar `` I ) ` for ` N < I ` , by "
        "~ henkwfresh .",
        f"( {H} -> {goal} )", P.steps)


for _f in [henkwcl, henkwex, henkwno, henkwfr]:
    _f()


FB = "F.n"


def henkstep():
    P = Pf()
    TX = f"( T C_ Sentn /\\ X C_ {S0} )"
    NF = f"( N e. {S0} /\\ {FRESH('X', 'N')} )"
    Y = "( X u. { N } )"
    CON = f"-. ( T u. {Y} ) |-n {FB}"
    parts = [TX, NF, CON]
    H = conj(parts)
    c = Ctx(P, H, parts=parts)
    c.split(TX)
    c.split(NF)
    c.nn0("N")
    K.sentss(c, "T")
    M = MI("N")
    NEW = f"( T u. ( X u. ( {{ N }} u. {WS('N')} ) ) )"
    goal = f"-. {NEW} |-n {FB}"
    E = f"E. r e. {S1} N = ( E.n ` r )"

    def fn(c1, yes):
        if not yes:
            c1.app("henkwno", [f"-. {E}"], f"{WS('N')} = (/)")
            e1 = f"( {{ N }} u. {WS('N')} ) = ( {{ N }} u. (/) )"
            c1.add("uneq2d", [f"{WS('N')} = (/)"], e1)
            c1.cl("un0", "( { N } u. (/) ) = { N }")
            e2 = f"( {{ N }} u. {WS('N')} ) = {{ N }}"
            c1.add("eqtrd", [e1, "( { N } u. (/) ) = { N }"], e2)
            e3 = f"( X u. ( {{ N }} u. {WS('N')} ) ) = {Y}"
            c1.add("uneq2d", [e2], e3)
            e4 = f"{NEW} = ( T u. {Y} )"
            c1.add("uneq2d", [e3], e4)
            b = f"( {NEW} |-n {FB} <-> ( T u. {Y} ) |-n {FB} )"
            c1.add("breq1d", [e4], b)
            nb = f"( {goal} <-> {CON} )"
            c1.add("notbid", [b], nb)
            c1.add("mpbird", [CON, nb], goal)
            return
        cq = c1.parent.sub(f"r e. {S1}").sub("N = ( E.n ` r )")
        W = WIT("r", "N")
        TY = f"( T u. {Y} )"
        cq.app("henkwex", ["N e. NN0", f"r e. {S1}", "N = ( E.n ` r )"],
               f"{WS('N')} = {{ {W} }}")
        e1 = f"( {{ N }} u. {WS('N')} ) = ( {{ N }} u. {{ {W} }} )"
        cq.add("uneq2d", [f"{WS('N')} = {{ {W} }}"], e1)
        e2 = (f"( X u. ( {{ N }} u. {WS('N')} ) ) = ( X u. ( {{ N }} u. "
              f"{{ {W} }} ) )")
        cq.add("uneq2d", [e1], e2)
        e3 = f"( {Y} u. {{ {W} }} ) = ( X u. ( {{ N }} u. {{ {W} }} ) )"
        cq.cl("unass", e3)
        e4 = f"( X u. ( {{ N }} u. {WS('N')} ) ) = ( {Y} u. {{ {W} }} )"
        cq.add("eqtr4d", [e2, e3], e4)
        e5 = f"{NEW} = ( T u. ( {Y} u. {{ {W} }} ) )"
        cq.add("uneq2d", [e4], e5)
        e6 = f"( {TY} u. {{ {W} }} ) = ( T u. ( {Y} u. {{ {W} }} ) )"
        cq.cl("unass", e6)
        e7 = f"{NEW} = ( {TY} u. {{ {W} }} )"
        cq.add("eqtr4d", [e5, e6], e7)
        # The extended set is consistent.
        cq.cl("0nn0", "0 e. NN0")
        cq.cl("1nn0", "1 e. NN0")
        cq.app("stermfvar", ["0 e. NN0", "N e. NN0"], f"( FVar ` N ) e. {T0}")
        cq.app("stermfvar", ["1 e. NN0", "N e. NN0"],
               "( FVar ` N ) e. ( STerm ` 1 )")
        cq.app("henkwcl", [f"r e. {S1}", f"( FVar ` N ) e. {T0}"],
               f"{W} e. {S0}")
        prem = f"( {TY} u. {{ {W} }} ) |-n {FB}"
        cc = cq.sub(prem)
        cc.app("eqthnpraa", [f"{W} e. {S0}", prem], f"{TY} |-n ( FNeg ` {W} )")
        NR = "( FNeg ` r )"
        WN = WIT(NR, "N")
        e8 = f"{WN} = ( FNeg ` {W} )"
        cq.app("sfnegopsubst", [f"r e. {S1}", "( FVar ` N ) e. ( STerm ` 1 )",
                                "0 e. NN0"], e8)
        b1 = f"( {TY} |-n {WN} <-> {TY} |-n ( FNeg ` {W} ) )"
        cq.add("breq2d", [e8], b1)
        cc.add("mpbird", [f"{TY} |-n ( FNeg ` {W} )", b1], f"{TY} |-n {WN}")
        # Freshness of ` N ` for ` Y ` and for the negation of ` r ` .
        cq.add("snssd", [f"N e. {S0}"], f"{{ N }} C_ {S0}")
        cq.add("unssd", [f"X C_ {S0}", f"{{ N }} C_ {S0}"], f"{Y} C_ {S0}")
        cq.add("nn0red", ["N e. NN0"], "N e. RR")
        cq.add("leidd", ["N e. RR"], "N <_ N")
        fN = f"{FR('N', M)} = ( FSh ` N )"
        cq.app("henkfresh", [f"N e. {S0}", "N e. NN0", "N <_ N"], fN)
        AW = f"{FR('w', M)} = ( FSh ` w )"
        _, h = rwv(P, "w", "N", AW)
        b2 = f"( A. w e. {{ N }} {AW} <-> {fN} )"
        cq.app("ralsng", ["N e. NN0"], b2, hyps=[h])
        cq.add("mpbird", [fN, b2], f"A. w e. {{ N }} {AW}")
        b3 = (f"( {FRESH(Y, 'N')} <-> ( {FRESH('X', 'N')} /\\ A. w e. "
              f"{{ N }} {AW} ) )")
        cq.cl("ralunb", b3)
        cq.add("jca", [FRESH("X", "N"), f"A. w e. {{ N }} {AW}"],
               f"( {FRESH('X', 'N')} /\\ A. w e. {{ N }} {AW} )")
        cq.add("mpbird", [f"( {FRESH('X', 'N')} /\\ A. w e. {{ N }} {AW} )",
                          b3], FRESH(Y, "N"))
        cq.nn0("r", "1")
        cq.app("fcexlt", ["r e. NN0"], "r < ( E.n ` r )")
        cq.add("eqcomd", ["N = ( E.n ` r )"], "( E.n ` r ) = N")
        cq.add("breqtrd", ["r < ( E.n ` r )", "( E.n ` r ) = N"], "r < N")
        cq.add("nn0red", ["r e. NN0"], "r e. RR")
        cq.add("ltled", ["r e. RR", "N e. RR", "r < N"], "r <_ N")
        RMN = f"{M} : NN0 --> {T0}"
        K.mimap(cq, "N")
        f1 = f"{FR(NR, M)} = ( FNeg ` {FR('r', M)} )"
        cq.app("ffrewnneg", [f"r e. {S1}", RMN], f1)
        f2 = f"{FR('r', M)} = ( FSh ` r )"
        cq.app("henkfresh", [f"r e. {S1}", "N e. NN0", "r <_ N"], f2)
        f3 = f"( FNeg ` {FR('r', M)} ) = ( FNeg ` ( FSh ` r ) )"
        cq.add("fveq2d", [f2], f3)
        f4 = f"( FSh ` {NR} ) = ( FNeg ` ( FSh ` r ) )"
        cq.app("sfnegopsh", [f"r e. {S1}"], f4)
        f5 = f"{FR(NR, M)} = ( FNeg ` ( FSh ` r ) )"
        cq.add("eqtrd", [f1, f3], f5)
        fr = f"{FR(NR, M)} = ( FSh ` {NR} )"
        cq.add("eqtr4d", [f5, f4], fr)
        cq.app("sfnegcl", [f"r e. {S1}"], f"{NR} e. {S1}")
        AN = f"( A.n ` {NR} )"
        mp(cc, "prvnrwnv", [["T C_ Sentn", f"{Y} C_ {S0}"],
                            [f"{NR} e. {S1}", "N e. NN0"],
                            [FRESH(Y, "N"), fr]],
           [f"{TY} |-n {WN}"], f"{TY} |-n {AN}")
        e9 = f"( FNeg ` ( E.n ` r ) ) = {AN}"
        cq.app("fnegex", ["r e. NN0"], e9)
        e10 = "( FNeg ` N ) = ( FNeg ` ( E.n ` r ) )"
        cq.add("fveq2d", ["N = ( E.n ` r )"], e10)
        e11 = f"( FNeg ` N ) = {AN}"
        cq.add("eqtrd", [e10, e9], e11)
        b4 = f"( {TY} |-n ( FNeg ` N ) <-> {TY} |-n {AN} )"
        cq.add("breq2d", [e11], b4)
        cc.add("mpbird", [f"{TY} |-n {AN}", b4], f"{TY} |-n ( FNeg ` N )")
        cq.add("unssd", [f"T C_ {S0}", f"{Y} C_ {S0}"], f"{TY} C_ {S0}")
        cq.cl("fvex", f"{S0} e. _V")
        cq.add("ssexd", [f"{S0} e. _V", f"{TY} C_ {S0}"], f"{TY} e. _V")
        cq.app("snidg", ["N e. NN0"], "N e. { N }")
        cq.app("elun2", ["N e. { N }"], f"N e. {Y}")
        cq.app("elun2", [f"N e. {Y}"], f"N e. {TY}")
        cq.app("prvnax", [f"{TY} C_ {S0}", f"{TY} e. _V", f"N e. {TY}"],
               f"{TY} |-n N")
        cq.app("sformbot", ["0 e. NN0"], f"{FB} e. {S0}")
        cc.app("prvndcon", [f"{FB} e. {S0}", f"{TY} |-n N",
                            f"{TY} |-n ( FNeg ` N )"], f"{TY} |-n {FB}")
        im = ex(cc, prem, f"{TY} |-n {FB}")
        cq.add("mtod", [CON, im], f"-. {prem}")
        b5 = f"( {NEW} |-n {FB} <-> {prem} )"
        cq.add("breq1d", [e7], b5)
        nb = f"( {goal} <-> -. {prem} )"
        cq.add("notbid", [b5], nb)
        cq.add("mpbird", [f"-. {prem}", nb], goal)
        im = f"( {E} -> {goal} )"
        c.facts[im] = P.s("rexlimdva2", [cq.get(goal)], f"|- ( {c.s} -> {im} )")
        c1.add("mpd", [E, im], goal)

    cases(c, E, fn, goal)
    return thm(
        "henkstep",
        "One step of the Lindenbaum-Henkin construction preserves "
        "consistency:  if ` N ` is consistent with the theory ` T ` of "
        "sentences extended by formulas ` X ` in which ` ( FVar `` N ) ` "
        "does not occur, then adding ` N ` together with its witness set "
        "keeps the theory consistent.  For ` N = ( E.n `` r ) ` the "
        "witness is the instance of ` r ` at ` ( FVar `` N ) ` ; if its "
        "negation were provable, generalization on the new variable "
        "( ~ prvnrwnv ) would refute ` N ` .",
        f"( {H} -> {goal} )", P.steps, nod=NOD + [("q", "X"), ("v", "X")])


henkstep()


# 3. The recursion.

def henkov():
    P = Pf()
    ph = "( x = m /\\ g = f )"
    e1 = P.s("simpl", [], f"|- ( {ph} -> x = m )")
    e2 = P.s("simpr", [], f"|- ( {ph} -> g = f )")
    V1 = VALZ("m", "U. ran f")
    new, h = rw(P, ph, cparse(C), {"x": ("m", e1), "g": ("f", e2)})
    assert new == V1, new
    o = P.s("ovmpoga", [h, "g"], f"|- ( ( m e. _V /\\ f e. _V /\\ {V1} e. "
            f"_V ) -> ( m G f ) = {V1} )")
    v1 = P.s("vex", [], "|- m e. _V")
    v2 = P.s("vex", [], "|- f e. _V")
    sx = P.s("snex", [], "|- { m } e. _V")
    fx = P.s("fvex", [], "|- ( Z ` m ) e. _V")
    ux = P.s("unex", [sx, fx], "|- ( { m } u. ( Z ` m ) ) e. _V")
    zx = P.s("0ex", [], "|- (/) e. _V")
    ix = P.s("ifex", [ux, zx], f"|- {V1} e. _V")
    m = P.s("mp3an", [v1, v2, ix, o], f"|- ( m G f ) = {V1}")
    T = f"( m G f ) = {V1}"
    T1, h1 = rwv(P, "m", "A", T)
    T2, h2 = rwv(P, "f", "B", T1)
    concl = f"( ( A e. V /\\ B e. W ) -> {T2} )"
    P.s("vtocl2g", [h1, h2, m], f"|- {concl}")
    nod = [(b, c) for b in ["x", "g", "q", "v"] for c in "BG"]
    nod += [(b, c) for b in ["x", "g"] for c in "A"]
    return thm(
        "henkov",
        "Value of the operation that defines one step of the Henkin "
        "construction by course-of-values recursion:  ` A ` is the code "
        "processed and ` B ` the function on the earlier codes.",
        concl, P.steps, hyps=[HYPS[1]], nod=nod)


def dfacts(c):
    """Facts ` D Fn NN0 ` and ` D e. _V ` from the hypothesis."""
    P = c.P
    if not c.has("D Fn NN0"):
        c.cl("nn0frecs1", "D Fn NN0", hyps=["d"])
        c.cl("nn0ex", "NN0 e. _V")
        c.app("fnex", ["D Fn NN0", "NN0 e. _V"], "D e. _V")
        c.app("fnfun", ["D Fn NN0"], "Fun D")


def henkval():
    P = Pf()
    H = "N e. NN0"
    c = Ctx(P, H, parts=[H])
    dfacts(c)
    G = "( D |` ( 0 ..^ N ) )"
    e1 = f"( D ` N ) = ( N G {G} )"
    c.app("nn0frecs2", [H], e1, hyps=["d"])
    c.app("resexg", ["D e. _V"], f"{G} e. _V")
    V1 = VALZ("N", f"U. ran {G}")
    e2 = f"( N G {G} ) = {V1}"
    c.app("henkov", [H, f"{G} e. _V"], e2, hyps=["g"])
    i = P.s("df-ima", [], f"|- ( D \" ( 0 ..^ N ) ) = ran {G}")
    i = P.s("eqcomi", [i], f"|- ran {G} = ( D \" ( 0 ..^ N ) )")
    i = c.add("a1i", [i], f"ran {G} = ( D \" ( 0 ..^ N ) )")
    c.app("elex", [H], "N e. _V")
    _, h = rwv(P, "y", "N", WS("y"), wff=False)
    fx = P.s("fvex", [], f"|- {S0} e. _V")
    rx = P.s("rabex", [fx], f"|- {WS('N')} e. _V")
    zn = f"( Z ` N ) = {WS('N')}"
    c.app("fvmpt", ["N e. _V"], zn, hyps=[h, "z", rx])
    new, st = rw(P, c.s, cparse(V1),
                 {f"ran {G}": ("( D \" ( 0 ..^ N ) )", c.get(i)),
                  "( Z ` N )": (WS("N"), c.get(zn))})
    V2 = VAL("N", SG("N"))
    assert new == V2
    c.facts[f"{V1} = {V2}"] = st
    goal = f"( D ` N ) = {V2}"
    c.add("3eqtrd", [e1, e2, f"{V1} = {V2}"], goal)
    return thm(
        "henkval",
        "The value of the Henkin construction at a code ` N ` :  the "
        "formulas added at step ` N ` are ` N ` with its witness set if "
        "` N ` is a formula without bound variables consistent with ` T ` "
        "and the formulas added before, and nothing otherwise.",
        f"( {H} -> {goal} )", P.steps, hyps=HYPS)


def dval(c, n):
    """Fact ` ( D `` n ) = VAL ` under ` c ` , ` n e. NN0 ` known."""
    return c.app("henkval", [f"{n} e. NN0"], f"( D ` {n} ) = {VAL(n, SG(n))}",
                 hyps=HY)


def dcases(c, n, fn, goal):
    """Cases on the condition at step ` n ` with the value of ` D ` ."""
    dval(c, n)
    cond = COND(n, SG(n))
    yes = f"( {{ {n} }} u. {WS(n)} )"

    def g(c1, y):
        V = VAL(n, SG(n))
        if y:
            c1.app("iftrue", [cond], f"{V} = {yes}")
            c1.add("eqtrd", [f"( D ` {n} ) = {V}", f"{V} = {yes}"],
                   f"( D ` {n} ) = {yes}")
        else:
            c1.app("iffalse", [f"-. {cond}"], f"{V} = (/)")
            c1.add("eqtrd", [f"( D ` {n} ) = {V}", f"{V} = (/)"],
                   f"( D ` {n} ) = (/)")
        fn(c1, y)
    return cases(c, cond, g, goal)


def henkdss():
    P = Pf()
    H = "N e. NN0"
    c = Ctx(P, H, parts=[H])
    goal = f"( D ` N ) C_ {S0}"

    def fn(c1, y):
        if y:
            c1.split(COND("N", SG("N")))
            c1.add("snssd", [f"N e. {S0}"], f"{{ N }} C_ {S0}")
            c1.cl("ssrab2", f"{WS('N')} C_ {S0}")
            yes = f"( {{ N }} u. {WS('N')} )"
            c1.add("unssd", [f"{{ N }} C_ {S0}", f"{WS('N')} C_ {S0}"],
                   f"{yes} C_ {S0}")
            c1.add("eqsstrd", [f"( D ` N ) = {yes}", f"{yes} C_ {S0}"],
                   goal)
        else:
            c1.cl("0ss", f"(/) C_ {S0}")
            c1.add("eqsstrd", ["( D ` N ) = (/)", f"(/) C_ {S0}"], goal)
    dcases(c, "N", fn, goal)
    return thm(
        "henkdss",
        "The formulas added at each step of the Henkin construction have no "
        "bound variables.",
        f"( {H} -> {goal} )", P.steps, hyps=HYPS)


def henkdfr():
    P = Pf()
    parts = ["M e. NN0", "I e. NN0", "M < I"]
    H = conj(parts)
    c = Ctx(P, H, parts=parts)
    goal = FRESH("( D ` M )", "I")
    M = MI()
    AW = f"{FR('w', M)} = ( FSh ` w )"

    def fn(c1, y):
        val = f"( {{ M }} u. {WS('M')} )" if y else "(/)"
        if y:
            c1.split(COND("M", SG("M")))
            for v in "MI":
                c1.add("nn0red", [f"{v} e. NN0"], f"{v} e. RR")
            c1.add("ltled", ["M e. RR", "I e. RR", "M < I"], "M <_ I")
            fM = f"{FR('M', M)} = ( FSh ` M )"
            c1.app("henkfresh", [f"M e. {S0}", "I e. NN0", "M <_ I"], fM)
            _, h = rwv(P, "w", "M", AW)
            b2 = f"( A. w e. {{ M }} {AW} <-> {fM} )"
            c1.app("ralsng", ["M e. NN0"], b2, hyps=[h])
            c1.add("mpbird", [fM, b2], f"A. w e. {{ M }} {AW}")
            c1.app("henkwfr", ["M e. NN0", "I e. NN0", "M < I"],
                   FRESH(WS("M"), "I"))
            b3 = (f"( {FRESH(val, 'I')} <-> ( A. w e. {{ M }} {AW} /\\ "
                  f"{FRESH(WS('M'), 'I')} ) )")
            c1.cl("ralunb", b3)
            c1.add("jca", [f"A. w e. {{ M }} {AW}", FRESH(WS("M"), "I")],
                   f"( A. w e. {{ M }} {AW} /\\ {FRESH(WS('M'), 'I')} )")
            c1.add("mpbird", [f"( A. w e. {{ M }} {AW} /\\ "
                              f"{FRESH(WS('M'), 'I')} )", b3],
                   FRESH(val, "I"))
        else:
            c1.cl("ral0", FRESH(val, "I"))
        e = f"( D ` M ) = {val}"
        new, st = rw(P, c1.s, parse(goal), {"( D ` M )": (val, c1.get(e))},
                     True)
        c1.facts[f"( {goal} <-> {new} )"] = st
        c1.add("mpbird", [new, f"( {goal} <-> {new} )"], goal)
    dcases(c, "M", fn, goal)
    return thm(
        "henkdfr",
        "The formulas added at step ` M ` of the Henkin construction do not "
        "contain the free variable ` ( FVar `` I ) ` for ` M < I ` , by "
        "~ henkfresh and ~ henkwfr .",
        f"( {H} -> {goal} )", P.steps, hyps=HYPS)


def henksg0():
    P = Pf()
    a = P.s("fzo0", [], "|- ( 0 ..^ 0 ) = (/)")
    b = P.s("imaeq2i", [a], "|- ( D \" ( 0 ..^ 0 ) ) = ( D \" (/) )")
    d = P.s("ima0", [], "|- ( D \" (/) ) = (/)")
    e = P.s("eqtri", [b, d], "|- ( D \" ( 0 ..^ 0 ) ) = (/)")
    f = P.s("unieqi", [e], f"|- {SG('0')} = U. (/)")
    g = P.s("uni0", [], "|- U. (/) = (/)")
    P.s("eqtri", [f, g], f"|- {SG('0')} = (/)")
    return thm(
        "henksg0",
        "No formulas are added before step 0 of the Henkin construction.",
        f"{SG('0')} = (/)", P.steps)


def henksgp1():
    P = Pf()
    H = "N e. NN0"
    c = Ctx(P, H, parts=[H])
    dfacts(c)
    b = P.s("elnn0uz", [], "|- ( N e. NN0 <-> N e. ( ZZ>= ` 0 ) )")
    c.add("sylib", [H, b], "N e. ( ZZ>= ` 0 )")
    e1 = "( 0 ..^ ( N + 1 ) ) = ( ( 0 ..^ N ) u. { N } )"
    c.app("fzosplitsn", ["N e. ( ZZ>= ` 0 )"], e1)
    e2 = ("( D \" ( 0 ..^ ( N + 1 ) ) ) = ( D \" ( ( 0 ..^ N ) u. { N } ) "
          ")")
    c.add("imaeq2d", [e1], e2)
    e3 = ("( D \" ( ( 0 ..^ N ) u. { N } ) ) = ( ( D \" ( 0 ..^ N ) ) u. ( "
          "D \" { N } ) )")
    c.cl("imaundi", e3)
    e4 = ("( D \" ( 0 ..^ ( N + 1 ) ) ) = ( ( D \" ( 0 ..^ N ) ) u. ( D \" "
          "{ N } ) )")
    c.add("eqtrd", [e2, e3], e4)
    e5 = (f"{SG('( N + 1 )')} = U. ( ( D \" ( 0 ..^ N ) ) u. ( D \" {{ N }} "
          f") )")
    c.add("unieqd", [e4], e5)
    e6 = (f"U. ( ( D \" ( 0 ..^ N ) ) u. ( D \" {{ N }} ) ) = ( {SG('N')} "
          f"u. U. ( D \" {{ N }} ) )")
    c.cl("uniun", e6)
    e7 = "{ ( D ` N ) } = ( D \" { N } )"
    c.app("fnsnfv", ["D Fn NN0", H], e7)
    c.add("eqcomd", [e7], "( D \" { N } ) = { ( D ` N ) }")
    c.add("unieqd", ["( D \" { N } ) = { ( D ` N ) }"],
          "U. ( D \" { N } ) = U. { ( D ` N ) }")
    c.cl("fvex", "( D ` N ) e. _V")
    c.app("unisng", ["( D ` N ) e. _V"], "U. { ( D ` N ) } = ( D ` N )")
    c.add("eqtrd", ["U. ( D \" { N } ) = U. { ( D ` N ) }",
                    "U. { ( D ` N ) } = ( D ` N )"],
          "U. ( D \" { N } ) = ( D ` N )")
    e8 = (f"( {SG('N')} u. U. ( D \" {{ N }} ) ) = ( {SG('N')} u. ( D ` N "
          f") )")
    c.add("uneq2d", ["U. ( D \" { N } ) = ( D ` N )"], e8)
    goal = f"{SG('( N + 1 )')} = ( {SG('N')} u. ( D ` N ) )"
    c.add("3eqtrd", [e5, e6, e8], goal)
    return thm(
        "henksgp1",
        "The formulas added before step ` N + 1 ` of the Henkin "
        "construction are those added before step ` N ` and at step ` N ` .",
        f"( {H} -> {goal} )", P.steps, hyps=HYPS)


def henksgel():
    P = Pf()
    parts = ["M e. NN0", "K e. NN0", "M < K"]
    H = conj(parts)
    c = Ctx(P, H, parts=parts)
    dfacts(c)
    c.app("nn0z", ["K e. NN0"], "K e. ZZ")
    cj = "( M e. NN0 /\\ K e. ZZ /\\ M < K )"
    c.add("3jca", ["M e. NN0", "K e. ZZ", "M < K"], cj)
    b = P.s("elfzo0z", [], f"|- ( M e. ( 0 ..^ K ) <-> {cj} )")
    c.add("sylibr", [cj, b], "M e. ( 0 ..^ K )")
    c.cl("fzo0ssnn0", "( 0 ..^ K ) C_ NN0")
    c.app("fnfvima", ["D Fn NN0", "( 0 ..^ K ) C_ NN0", "M e. ( 0 ..^ K )"],
          "( D ` M ) e. ( D \" ( 0 ..^ K ) )")
    goal = f"( D ` M ) C_ {SG('K')}"
    c.app("elssuni", ["( D ` M ) e. ( D \" ( 0 ..^ K ) )"], goal)
    return thm(
        "henksgel",
        "The formulas added at step ` M ` of the Henkin construction are "
        "among those added before any later step.",
        f"( {H} -> {goal} )", P.steps, hyps=HYPS)


def henkuss():
    P = Pf()
    fn = P.s("nn0frecs1", ["d"], "|- D Fn NN0")
    cm = Ctx(P, "m e. NN0", parts=["m e. NN0"])
    cm.app("henkdss", ["m e. NN0"], f"( D ` m ) C_ {S0}", hyps=HY)
    fx = P.s("fvex", [], "|- ( D ` m ) e. _V")
    b = P.s("elpw", [fx], f"|- ( ( D ` m ) e. ~P {S0} <-> ( D ` m ) C_ {S0} )")
    cm.add("sylibr", [f"( D ` m ) C_ {S0}", b], f"( D ` m ) e. ~P {S0}")
    r = P.s("rgen", [cm.get(f"( D ` m ) e. ~P {S0}")],
            f"|- A. m e. NN0 ( D ` m ) e. ~P {S0}")
    b2 = P.s("ffnfv", [], f"|- ( D : NN0 --> ~P {S0} <-> ( D Fn NN0 /\\ "
             f"A. m e. NN0 ( D ` m ) e. ~P {S0} ) )")
    f = P.s("mpbir2an", [fn, r, b2], f"|- D : NN0 --> ~P {S0}")
    r = P.s("frn", [], f"|- ( D : NN0 --> ~P {S0} -> ran D C_ ~P {S0} )")
    g = P.s("ax-mp", [f, r], f"|- ran D C_ ~P {S0}")
    b3 = P.s("sspwuni", [], f"|- ( ran D C_ ~P {S0} <-> U. ran D C_ {S0} )")
    P.s("mpbi", [g, b3], f"|- U. ran D C_ {S0}")
    return thm(
        "henkuss",
        "All formulas added in the Henkin construction have no bound "
        "variables.",
        f"U. ran D C_ {S0}", P.steps, hyps=HYPS)


def henksgss():
    P = Pf()
    a = P.s("imassrn", [], "|- ( D \" ( 0 ..^ N ) ) C_ ran D")
    b = P.s("uniss", [], f"|- ( ( D \" ( 0 ..^ N ) ) C_ ran D -> {SG('N')} "
            "C_ U. ran D )")
    P.s("ax-mp", [a, b], f"|- {SG('N')} C_ U. ran D")
    return thm(
        "henksgss",
        "The formulas added before a step of the Henkin construction are "
        "among all formulas added.",
        f"{SG('N')} C_ U. ran D", P.steps)


def henksgfr():
    P = Pf()
    parts = ["N e. NN0", "I e. NN0", "N <_ I"]
    H = conj(parts)
    c = Ctx(P, H, parts=parts)
    dfacts(c)
    M = MI()
    AW = f"{FR('w', M)} = ( FSh ` w )"
    cw = c.sub(f"w e. {SG('N')}")
    E = "E. m e. ( 0 ..^ N ) w e. ( D ` m )"
    b = f"( w e. {SG('N')} <-> {E} )"
    cw.app("eluniima", ["Fun D"], b)
    cw.add("mpbid", [f"w e. {SG('N')}", b], E)
    cm = cw.sub("m e. ( 0 ..^ N )").sub("w e. ( D ` m )")
    cm.app("elfzonn0", ["m e. ( 0 ..^ N )"], "m e. NN0")
    cm.app("elfzolt2", ["m e. ( 0 ..^ N )"], "m < N")
    for v in "mNI":
        cm.add("nn0red", [f"{v} e. NN0"], f"{v} e. RR")
    cm.add("ltletrd", ["m e. RR", "N e. RR", "I e. RR", "m < N", "N <_ I"],
           "m < I")
    cm.app("henkdfr", ["m e. NN0", "I e. NN0", "m < I"],
           FRESH("( D ` m )", "I"), hyps=HY)
    im = f"( w e. ( D ` m ) -> {AW} )"
    cm.app("rsp", [FRESH("( D ` m )", "I")], im)
    cm.add("mpd", ["w e. ( D ` m )", im], AW)
    cw.facts[AW] = P.s("r19.29a", [cm.get(AW), cw.get(E)],
                       f"|- ( {cw.s} -> {AW} )")
    rr(cw, AW, "w", SG("N"))
    goal = FRESH(SG("N"), "I")
    return thm(
        "henksgfr",
        "The formulas added before step ` N ` of the Henkin construction do "
        "not contain the free variable ` ( FVar `` I ) ` for ` N <_ I ` .",
        f"( {H} -> {goal} )", P.steps, hyps=HYPS)


for _f in [henkov, henkval, henkdss, henkdfr, henksg0, henksgp1, henksgel,
           henkuss, henksgss, henksgfr]:
    _f()


# 4. Consistency and compactness.

PH = f"( T C_ Sentn /\\ -. T |-n {FB} )"


def sgss(c, n):
    """Fact ` SG(n) C_ ( SForm `` 0 ) ` ."""
    c.cl("henksgss", f"{SG(n)} C_ U. ran D")
    c.cl("henkuss", f"U. ran D C_ {S0}", hyps=HY)
    return c.add("sstrd", [f"{SG(n)} C_ U. ran D", f"U. ran D C_ {S0}"],
                 f"{SG(n)} C_ {S0}")


def henkcon():
    P = Pf()

    def mot(v):
        return f"-. ( T u. {SG(v)} ) |-n {FB}"
    hs = [rwv(P, "m", v, mot("m"))[1] for v in ("0", "n", "( n + 1 )", "N")]
    c0 = Ctx(P, PH, parts=["T C_ Sentn", f"-. T |-n {FB}"])
    c0.cl("henksg0", f"{SG('0')} = (/)")
    c0.add("uneq2d", [f"{SG('0')} = (/)"], f"( T u. {SG('0')} ) = ( T u. (/) )")
    c0.cl("un0", "( T u. (/) ) = T")
    c0.add("eqtrd", [f"( T u. {SG('0')} ) = ( T u. (/) )", "( T u. (/) ) = T"],
           f"( T u. {SG('0')} ) = T")
    b = f"( ( T u. {SG('0')} ) |-n {FB} <-> T |-n {FB} )"
    c0.add("breq1d", [f"( T u. {SG('0')} ) = T"], b)
    nb = f"( {mot('0')} <-> -. T |-n {FB} )"
    c0.add("notbid", [b], nb)
    c0.add("mpbird", [f"-. T |-n {FB}", nb], mot("0"))
    cn = c0.sub("n e. NN0")
    ch = cn.sub(mot("n"))
    goal = mot("( n + 1 )")
    N1 = SG("( n + 1 )")
    ch.app("henksgp1", ["n e. NN0"], f"{N1} = ( {SG('n')} u. ( D ` n ) )",
           hyps=HY)
    sgss(ch, "n")
    K.sentss(ch, "T")

    def fn(c1, y):
        val = f"( {{ n }} u. {WS('n')} )" if y else "(/)"
        e1 = f"( {SG('n')} u. ( D ` n ) ) = ( {SG('n')} u. {val} )"
        c1.add("uneq2d", [f"( D ` n ) = {val}"], e1)
        e2 = f"{N1} = ( {SG('n')} u. {val} )"
        c1.add("eqtrd", [f"{N1} = ( {SG('n')} u. ( D ` n ) )", e1], e2)
        if y:
            new = f"( T u. ( {SG('n')} u. {val} ) )"
            cond = COND("n", SG("n"))
            c1.split(cond)
            c1.add("nn0red", ["n e. NN0"], "n e. RR")
            c1.add("leidd", ["n e. RR"], "n <_ n")
            c1.app("henksgfr", ["n e. NN0", "n e. NN0", "n <_ n"],
                   FRESH(SG("n"), "n"), hyps=HY)
            c1.app("henkstep", [["T C_ Sentn", f"{SG('n')} C_ {S0}"],
                                [f"n e. {S0}", FRESH(SG("n"), "n")],
                                f"-. ( T u. ( {SG('n')} u. {{ n }} ) ) |-n "
                                f"{FB}"], f"-. {new} |-n {FB}")
            have = f"-. {new} |-n {FB}"
        else:
            c1.cl("un0", f"( {SG('n')} u. (/) ) = {SG('n')}")
            c1.add("eqtrd", [e2, f"( {SG('n')} u. (/) ) = {SG('n')}"],
                   f"{N1} = {SG('n')}")
            e2 = f"{N1} = {SG('n')}"
            new = f"( T u. {SG('n')} )"
            have = mot("n")
        e3 = f"( T u. {N1} ) = {new}"
        c1.add("uneq2d", [e2], e3)
        b = f"( ( T u. {N1} ) |-n {FB} <-> {new} |-n {FB} )"
        c1.add("breq1d", [e3], b)
        nb = f"( {goal} <-> {have} )"
        c1.add("notbid", [b], nb)
        c1.add("mpbird", [have, nb], goal)
    dcases(ch, "n", fn, goal)
    concl = f"( ( {PH} /\\ N e. NN0 ) -> {mot('N')} )"
    P.s("nn0indd", hs + [c0.get(mot("0")), ch.get(goal)], f"|- {concl}")
    return thm(
        "henkcon",
        "The theory ` T ` together with the formulas added before any step "
        "of the Henkin construction is consistent, by induction with "
        "~ henkstep .",
        concl, P.steps, hyps=HYPS)


def henkfin():
    P = Pf()
    parts = ["T C_ Sentn", f"{HH} |-n A"]
    H = conj(parts)
    c = Ctx(P, H, parts=parts)
    dfacts(c)
    K.sentss(c, "T")
    c1, exq, Q = K.unprv(c, HH, "A")
    PHk = "n e. ( T u. U. ( D \" ( 0 ..^ k ) ) )"
    AK = f"A. k e. ( ZZ>= ` j ) {PHk}"
    EJ = f"E. j e. ZZ {AK}"
    cn = c1.sub("n e. s")
    cn.add("sseldd", [f"s C_ {HH}", "n e. s"], f"n e. {HH}")
    b = P.s("elun", [], f"|- ( n e. {HH} <-> ( n e. T \\/ n e. U. ran D ) )")
    cn.add("sylib", [f"n e. {HH}", b], "( n e. T \\/ n e. U. ran D )")
    ct = cn.sub("n e. T")
    ck = ct.sub("k e. ( ZZ>= ` 0 )")
    ck.app("elun1", ["n e. T"], PHk)
    a0 = rr(ck, PHk, "k", "( ZZ>= ` 0 )")
    _, h = rwv(P, "j", "0", AK)
    ct.cl("0z", "0 e. ZZ")
    ct.app("rspcev", ["0 e. ZZ", a0], EJ, hyps=[h])
    cu = cn.sub("n e. U. ran D")
    cu.app("fnima", ["D Fn NN0"], "( D \" NN0 ) = ran D")
    cu.add("unieqd", ["( D \" NN0 ) = ran D"], "U. ( D \" NN0 ) = U. ran D")
    cu.add("eqcomd", ["U. ( D \" NN0 ) = U. ran D"],
           "U. ran D = U. ( D \" NN0 )")
    cu.add("eleqtrd", ["n e. U. ran D", "U. ran D = U. ( D \" NN0 )"],
           "n e. U. ( D \" NN0 )")
    E = "E. m e. NN0 n e. ( D ` m )"
    b = f"( n e. U. ( D \" NN0 ) <-> {E} )"
    cu.app("eluniima", ["Fun D"], b)
    cu.add("mpbid", ["n e. U. ( D \" NN0 )", b], E)
    cm = cu.sub("m e. NN0").sub("n e. ( D ` m )")
    cm.app("peano2nn0", ["m e. NN0"], "( m + 1 ) e. NN0")
    cm.app("nn0z", ["( m + 1 ) e. NN0"], "( m + 1 ) e. ZZ")
    ck = cm.sub("k e. ( ZZ>= ` ( m + 1 ) )")
    ck.app("eluznn0", ["( m + 1 ) e. NN0", "k e. ( ZZ>= ` ( m + 1 ) )"],
           "k e. NN0")
    ck.app("eluzle", ["k e. ( ZZ>= ` ( m + 1 ) )"], "( m + 1 ) <_ k")
    b = "( m < k <-> ( m + 1 ) <_ k )"
    ck.app("nn0ltp1le", ["m e. NN0", "k e. NN0"], b)
    ck.add("mpbird", ["( m + 1 ) <_ k", b], "m < k")
    ck.app("henksgel", ["m e. NN0", "k e. NN0", "m < k"],
           f"( D ` m ) C_ {SG('k')}", hyps=HY)
    ck.add("sseldd", [f"( D ` m ) C_ {SG('k')}", "n e. ( D ` m )"],
           f"n e. {SG('k')}")
    ck.app("elun2", [f"n e. {SG('k')}"], PHk)
    a1 = rr(ck, PHk, "k", "( ZZ>= ` ( m + 1 ) )")
    _, h = rwv(P, "j", "( m + 1 )", AK)
    cm.app("rspcev", ["( m + 1 ) e. ZZ", a1], EJ, hyps=[h])
    cu.facts[EJ] = P.s("r19.29a", [cm.get(EJ), cu.get(E)],
                       f"|- ( {cu.s} -> {EJ} )")
    cn.add("mpjaodan", [ct.get(EJ), cu.get(EJ),
                        "( n e. T \\/ n e. U. ran D )"], EJ)
    al = rr(cn, EJ, "n", "s")
    AN = f"A. n e. s {PHk}"
    EA = f"E. j e. ZZ A. k e. ( ZZ>= ` j ) {AN}"
    b = f"( {EA} <-> {al} )"
    c1.app("rexfiuz", ["s e. Fin"], b)
    c1.add("mpbird", [al, b], EA)
    cj = c1.sub("j e. ZZ").sub(f"A. k e. ( ZZ>= ` j ) {AN}")
    J = "( abs ` j )"
    cj.app("nn0abscl", ["j e. ZZ"], f"{J} e. NN0")
    cj.app("nn0z", [f"{J} e. NN0"], f"{J} e. ZZ")
    cj.add("zred", ["j e. ZZ"], "j e. RR")
    cj.app("leabs", ["j e. RR"], f"j <_ {J}")
    b = f"( {J} e. ( ZZ>= ` j ) <-> j <_ {J} )"
    cj.app("eluz", ["j e. ZZ", f"{J} e. ZZ"], b)
    cj.add("mpbird", [f"j <_ {J}", b], f"{J} e. ( ZZ>= ` j )")
    al2 = inst(cj, f"A. k e. ( ZZ>= ` j ) {AN}", [J])
    TJ = f"( T u. {SG(J)} )"
    b = P.s("dfss3", [], f"|- ( s C_ {TJ} <-> {al2} )")
    cj.add("sylibr", [al2, b], f"s C_ {TJ}")
    sgss(cj, J)
    cj.add("unssd", [f"T C_ {S0}", f"{SG(J)} C_ {S0}"], f"{TJ} C_ {S0}")
    cj.cl("fvex", f"{S0} e. _V")
    cj.add("ssexd", [f"{S0} e. _V", f"{TJ} C_ {S0}"], f"{TJ} e. _V")
    cj.fpw("s", TJ)
    PI = f"( ~P {TJ} i^i Fin )"
    Q2 = f"E. s e. {PI} {Q}"
    cj.app("rspe", [f"s e. {PI}", Q], Q2)
    b = f"( {TJ} |-n A <-> {Q2} )"
    cj.app("prvnbr", [f"{TJ} e. _V", "A e. _V"], b)
    cj.add("mpbird", [Q2, b], f"{TJ} |-n A")
    goal = f"E. m e. NN0 ( T u. {SG('m')} ) |-n A"
    _, h = rwv(P, "m", J, f"( T u. {SG('m')} ) |-n A")
    cj.app("rspcev", [f"{J} e. NN0", f"{TJ} |-n A"], goal, hyps=[h])
    c1.facts[goal] = P.s("r19.29a", [cj.get(goal), c1.get(EA)],
                         f"|- ( {c1.s} -> {goal} )")
    c.facts[goal] = P.s("r19.29a", [c1.get(goal), c.get(exq)],
                        f"|- ( {c.s} -> {goal} )")
    return thm(
        "henkfin",
        "Whatever the Henkin set proves is provable from ` T ` and the "
        "formulas added before some step:  a derivation uses finitely many "
        "members ( ~ prvnbr ), and finitely many steps bound them "
        "( ~ rexfiuz ).",
        f"( {H} -> {goal} )", P.steps, hyps=HYPS)


for _f in [henkcon, henkfin]:
    _f()


# 5. The Henkin set.

def hfacts(c):
    """Facts ` HH C_ ( SForm `` 0 ) ` and ` HH e. _V ` ."""
    if c.has(f"{HH} e. _V"):
        return
    K.sentss(c, "T")
    c.cl("henkuss", f"U. ran D C_ {S0}", hyps=HY)
    c.add("unssd", [f"T C_ {S0}", f"U. ran D C_ {S0}"], f"{HH} C_ {S0}")
    c.cl("fvex", f"{S0} e. _V")
    c.add("ssexd", [f"{S0} e. _V", f"{HH} C_ {S0}"], f"{HH} e. _V")


def henkhcon():
    P = Pf()
    c = Ctx(P, PH, parts=["T C_ Sentn", f"-. T |-n {FB}"])
    prem = f"{HH} |-n {FB}"
    cc = c.sub(prem)
    E = f"E. m e. NN0 ( T u. {SG('m')} ) |-n {FB}"
    cc.app("henkfin", ["T C_ Sentn", prem], E, hyps=HY)
    cm = cc.sub("m e. NN0").sub(f"( T u. {SG('m')} ) |-n {FB}")
    cm.add("jca", ["T C_ Sentn", f"-. T |-n {FB}"], PH)
    cm.app("henkcon", [PH, "m e. NN0"], f"-. ( T u. {SG('m')} ) |-n {FB}",
           hyps=HY)
    goal = f"-. {prem}"
    cm.add("pm2.21dd", [f"( T u. {SG('m')} ) |-n {FB}",
                        f"-. ( T u. {SG('m')} ) |-n {FB}"], goal)
    cc.facts[goal] = P.s("r19.29a", [cm.get(goal), cc.get(E)],
                         f"|- ( {cc.s} -> {goal} )")
    im = ex(cc, prem, goal)
    c.add("pm2.01d", [im], goal)
    return thm(
        "henkhcon",
        "The Henkin set built from a consistent theory of sentences is "
        "consistent, by ~ henkfin and ~ henkcon .",
        f"( {PH} -> {goal} )", P.steps, hyps=HYPS)


def henkkey():
    P = Pf()
    parts = [PH, f"{HH} |-n Q"]
    H = conj(parts)
    c = Ctx(P, H, parts=parts)
    c.split(PH)
    hfacts(c)
    c.app("prvnsf", [f"{HH} |-n Q"], f"Q e. {S0}")
    c.nn0("Q")
    c.app("henkhcon", [PH], f"-. {HH} |-n {FB}", hyps=HY)
    TS = f"( T u. {SG('Q')} )"
    prem = f"( T u. ( {SG('Q')} u. {{ Q }} ) ) |-n {FB}"
    cc = c.sub(prem)
    e = f"( {TS} u. {{ Q }} ) = ( T u. ( {SG('Q')} u. {{ Q }} ) )"
    c.cl("unass", e)
    b = f"( ( {TS} u. {{ Q }} ) |-n {FB} <-> {prem} )"
    c.add("breq1d", [e], b)
    cc.add("mpbird", [prem, b], f"( {TS} u. {{ Q }} ) |-n {FB}")
    cc.app("eqthnpraa", [f"Q e. {S0}", f"( {TS} u. {{ Q }} ) |-n {FB}"],
           f"{TS} |-n ( FNeg ` Q )")
    c.cl("henksgss", f"{SG('Q')} C_ U. ran D")
    c.app("unss2", [f"{SG('Q')} C_ U. ran D"], f"{TS} C_ {HH}")
    cc.app("prvnss", [f"{TS} C_ {HH}", f"{HH} e. _V",
                      f"{TS} |-n ( FNeg ` Q )"], f"{HH} |-n ( FNeg ` Q )")
    c.cl("0nn0", "0 e. NN0")
    c.app("sformbot", ["0 e. NN0"], f"{FB} e. {S0}")
    cc.app("prvndcon", [f"{FB} e. {S0}", f"{HH} |-n Q",
                        f"{HH} |-n ( FNeg ` Q )"], f"{HH} |-n {FB}")
    im = ex(cc, prem, f"{HH} |-n {FB}")
    c.add("mtod", [f"-. {HH} |-n {FB}", im], f"-. {prem}")
    cond = COND("Q", SG("Q"))
    c.add("jca", [f"Q e. {S0}", f"-. {prem}"], cond)
    dval(c, "Q")
    V = VAL("Q", SG("Q"))
    yes = f"( {{ Q }} u. {WS('Q')} )"
    c.app("iftrue", [cond], f"{V} = {yes}")
    goal = f"( D ` Q ) = {yes}"
    c.add("eqtrd", [f"( D ` Q ) = {V}", f"{V} = {yes}"], goal)
    return thm(
        "henkkey",
        "If the Henkin set proves ` Q ` , then ` Q ` was consistent with the "
        "formulas added before step ` Q ` , so ` Q ` and its witness set "
        "were added at step ` Q ` .",
        f"( {H} -> {goal} )", P.steps, hyps=HYPS)


def inhh(c, x, n):
    """Fact ` x e. HH ` from the fact ` x e. ( D `` n ) ` , ` n e. NN0 ` ."""
    dfacts(c)
    c.app("fnfvelrn", ["D Fn NN0", f"{n} e. NN0"], f"( D ` {n} ) e. ran D")
    c.app("elunii", [f"{x} e. ( D ` {n} )", f"( D ` {n} ) e. ran D"],
          f"{x} e. U. ran D")
    return c.app("elun2", [f"{x} e. U. ran D"], f"{x} e. {HH}")


def henkdin():
    P = Pf()
    parts = [PH, f"{HH} |-n Q"]
    H = conj(parts)
    c = Ctx(P, H, parts=parts)
    yes = f"( {{ Q }} u. {WS('Q')} )"
    c.app("henkkey", [PH, f"{HH} |-n Q"], f"( D ` Q ) = {yes}", hyps=HY)
    c.app("prvnsf", [f"{HH} |-n Q"], f"Q e. {S0}")
    c.nn0("Q")
    c.app("snidg", ["Q e. NN0"], "Q e. { Q }")
    c.app("elun1", ["Q e. { Q }"], f"Q e. {yes}")
    c.add("eleqtrrd", [f"Q e. {yes}", f"( D ` Q ) = {yes}"],
          "Q e. ( D ` Q )")
    goal = inhh(c, "Q", "Q")
    return thm(
        "henkdin",
        "The Henkin set is deductively closed.",
        f"( {H} -> {goal} )", P.steps, hyps=HYPS)


for _f in [henkhcon, henkkey, henkdin]:
    _f()


def PSI(h):
    return (f"( T C_ {h} /\\ ( ( {h} C_ {S0} /\\ A. p e. {S0} ( {h} |-n p -> "
            f"p e. {h} ) /\\ -. {FB} e. {h} ) /\\ ( A. p e. {S0} ( p e. {h} "
            f"\\/ ( FNeg ` p ) e. {h} ) /\\ A. p e. {S1} ( ( E.n ` p ) e. "
            f"{h} -> E. u e. {T0} ( 0 ( FSubst ` p ) u ) e. {h} ) ) ) )")


def henkmain():
    P = Pf()
    c = Ctx(P, PH, parts=["T C_ Sentn", f"-. T |-n {FB}"])
    c.cj(["T C_ Sentn", f"-. T |-n {FB}"])
    hfacts(c)
    c.cl("ssun1", f"T C_ {HH}")
    c.app("henkhcon", [PH], f"-. {HH} |-n {FB}", hyps=HY)
    c.cl("0nn0", "0 e. NN0")
    # Deductive closure.
    cp = c.sub(f"p e. {S0}")
    cq = cp.sub(f"{HH} |-n p")
    cq.app("henkdin", [PH, f"{HH} |-n p"], f"p e. {HH}", hyps=HY)
    im = ex(cq, f"{HH} |-n p", f"p e. {HH}")
    clo = rr(cp, im, "p", S0)
    # Consistency.
    cf = c.sub(f"{FB} e. {HH}")
    cf.app("prvnax", [f"{HH} C_ {S0}", f"{HH} e. _V", f"{FB} e. {HH}"],
           f"{HH} |-n {FB}")
    im = ex(cf, f"{FB} e. {HH}", f"{HH} |-n {FB}")
    c.add("mtod", [f"-. {HH} |-n {FB}", im], f"-. {FB} e. {HH}")
    # Completeness.
    cp = c.sub(f"p e. {S0}")
    cp.nn0("p")
    goal = f"( p e. {HH} \\/ ( FNeg ` p ) e. {HH} )"

    def fn(c1, y):
        if y:
            yes = f"( {{ p }} u. {WS('p')} )"
            c1.app("snidg", ["p e. NN0"], "p e. { p }")
            c1.app("elun1", ["p e. { p }"], f"p e. {yes}")
            c1.add("eleqtrrd", [f"p e. {yes}", f"( D ` p ) = {yes}"],
                   "p e. ( D ` p )")
            inhh(c1, "p", "p")
            c1.add("orcd", [f"p e. {HH}"], goal)
            return
        TP = f"( T u. ( {SG('p')} u. {{ p }} ) )"
        TS = f"( T u. {SG('p')} )"
        cond = COND("p", SG("p"))
        imp = f"( p e. {S0} -> {TP} |-n {FB} )"
        b = P.s("iman", [], f"|- ( {imp} <-> -. {cond} )")
        c1.add("sylibr", [f"-. {cond}", b], imp)
        c1.add("mpd", [f"p e. {S0}", imp], f"{TP} |-n {FB}")
        e = f"( {TS} u. {{ p }} ) = {TP}"
        c1.cl("unass", e)
        b = f"( ( {TS} u. {{ p }} ) |-n {FB} <-> {TP} |-n {FB} )"
        c1.add("breq1d", [e], b)
        c1.add("mpbird", [f"{TP} |-n {FB}", b], f"( {TS} u. {{ p }} ) |-n {FB}")
        c1.app("eqthnpraa", [f"p e. {S0}", f"( {TS} u. {{ p }} ) |-n {FB}"],
               f"{TS} |-n ( FNeg ` p )")
        c1.cl("henksgss", f"{SG('p')} C_ U. ran D")
        c1.app("unss2", [f"{SG('p')} C_ U. ran D"], f"{TS} C_ {HH}")
        c1.app("prvnss", [f"{TS} C_ {HH}", f"{HH} e. _V",
                          f"{TS} |-n ( FNeg ` p )"], f"{HH} |-n ( FNeg ` p )")
        c1.app("henkdin", [PH, f"{HH} |-n ( FNeg ` p )"],
               f"( FNeg ` p ) e. {HH}", hyps=HY)
        c1.add("olcd", [f"( FNeg ` p ) e. {HH}"], goal)
    dcases(cp, "p", fn, goal)
    com = rr(cp, goal, "p", S0)
    # Witnesses.
    cp = c.sub(f"p e. {S1}")
    EP = "( E.n ` p )"
    ce = cp.sub(f"{EP} e. {HH}")
    ce.nn0("p", "1")
    ce.app("fcexnn0", ["p e. NN0"], f"{EP} e. NN0")
    ce.app("prvnax", [f"{HH} C_ {S0}", f"{HH} e. _V", f"{EP} e. {HH}"],
           f"{HH} |-n {EP}")
    yes = f"( {{ {EP} }} u. {WS(EP)} )"
    ce.app("henkkey", [PH, f"{HH} |-n {EP}"], f"( D ` {EP} ) = {yes}",
           hyps=HY)
    ce.add("eqidd", [], f"{EP} = {EP}")
    W = WIT("p", EP)
    ce.app("henkwex", [f"{EP} e. NN0", f"p e. {S1}", f"{EP} = {EP}"],
           f"{WS(EP)} = {{ {W} }}")
    ce.cl("ovex", f"{W} e. _V")
    ce.app("snidg", [f"{W} e. _V"], f"{W} e. {{ {W} }}")
    ce.add("eleqtrrd", [f"{W} e. {{ {W} }}", f"{WS(EP)} = {{ {W} }}"],
           f"{W} e. {WS(EP)}")
    ce.app("elun2", [f"{W} e. {WS(EP)}"], f"{W} e. {yes}")
    ce.add("eleqtrrd", [f"{W} e. {yes}", f"( D ` {EP} ) = {yes}"],
           f"{W} e. ( D ` {EP} )")
    inhh(ce, W, EP)
    ce.app("stermfvar", ["0 e. NN0", f"{EP} e. NN0"], f"( FVar ` {EP} ) e. {T0}")
    G = f"E. u e. {T0} ( 0 ( FSubst ` p ) u ) e. {HH}"
    _, h = rwv(P, "u", f"( FVar ` {EP} )", f"( 0 ( FSubst ` p ) u ) e. {HH}")
    ce.app("rspcev", [f"( FVar ` {EP} ) e. {T0}", f"{W} e. {HH}"], G,
           hyps=[h])
    im = ex(ce, f"{EP} e. {HH}", G)
    wit = rr(cp, im, "p", S1)
    goal = PSI(HH)
    c.cj([f"T C_ {HH}", [[f"{HH} C_ {S0}", clo, f"-. {FB} e. {HH}"],
                         [com, wit]]])
    return thm(
        "henkmain",
        "The Lindenbaum-Henkin construction, with the recursion given by a "
        "hypothesis:  ` T ` together with all formulas added is a Henkin "
        "set extending ` T ` .  The hypothesis is removed in the final "
        "statement of the Lindenbaum-Henkin lemma.",
        f"( {PH} -> {goal} )", P.steps, hyps=HYPS)


def henkin():
    P = Pf()
    OPF = " ".join(ZF if w == "Z" else w for w in OP.split())
    FREC = f"frecs ( < , NN0 , {OPF} )"
    HF = f"( T u. U. ran {FREC} )"
    eqs = [P.s("eqid", [], f"|- {X} = {X}") for X in (FREC, OPF, ZF)]
    c = Ctx(P, PH, parts=["T C_ Sentn", f"-. T |-n {FB}"])
    m = P.s("henkmain", eqs, f"|- ( {PH} -> {PSI(HF)} )")
    c.facts[PSI(HF)] = m
    a, rest = c.split(PSI(HF))
    x, y = c.split(rest)
    c.split(x)
    c.cl("fvex", f"{S0} e. _V")
    c.add("ssexd", [f"{S0} e. _V", f"{HF} C_ {S0}"], f"{HF} e. _V")
    _, h = rwv(P, "h", HF, PSI("h"))
    goal = f"E. h {PSI('h')}"
    im = f"( {PSI(HF)} -> {goal} )"
    c.app("spcegv", [f"{HF} e. _V"], im, hyps=[h])
    c.add("mpd", [PSI(HF), im], goal)
    return thm(
        "henkin",
        "The Lindenbaum-Henkin lemma:  every consistent theory ` T ` of "
        "sentences is contained in a Henkin set ` h ` , a set of formulas "
        "without bound variables that is deductively closed, consistent and "
        "complete, and contains a witness ` ( 0 ( FSubst `` p ) u ) ` with a "
        "closed term ` u ` for each of its existential formulas "
        "` ( E.n `` p ) ` .  The witnesses are free variables, fresh "
        "because a free variable whose index is at least the code of a "
        "formula does not occur in it.  This is half of the completeness "
        "theorem; Foundation proves completeness differently, so there is "
        "no corresponding Lean theorem.",
        f"( {PH} -> {goal} )", P.steps, nod=())


for _f in [henkmain, henkin]:
    _f()
