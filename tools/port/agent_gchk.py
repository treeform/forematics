"""The derivation checker is primitive recursive, and Goedel's first
incompleteness theorem without auxiliary hypotheses.

The characteristic function of ` Drvn ` is computed by course-of-values
recursion ~ primreccov2 on the code:  by ~ drvnirec a positive integer is a
code of a derivation exactly when one of eight computed cases holds.  Each
case ` k ` is decided by a closed primitive recursive test ` Gk ` (a mapping
in ` y ` ) evaluated at the pair of the code and the history; the test reads
membership of components in ` Drvn ` from the history (lookups of ~ covlook
at smaller codes, by ~ drvnidlt and ~ drvnilt ), membership in ` SForm ` and
` STerm ` from ~ prsynfsfpr and ~ prsynstermpr , and the equations between
coded sets from the paired tests of agent_glset.py.  Negation, shift and
substitution are replaced by their guarded primitive recursive versions,
which agree with them under the memberships tested before.

The proof engine of agent_gpr1.py / agent_gpr2.py (parse, Pf, cong, prim) is
imported; it is extended with singletons, pairs, unions, images and
inclusions, and with a layer of conjunctions and disjunctions."""
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import agent_gpr2 as g2  # noqa: E402
import agent_gpr1 as g  # noqa: E402
from agent_gpr1 import norm, imp, split_imp, done  # noqa: E402

AUTHOR = "opus"
LIBRARY = "the Foundation library for Lean"
MOD = "Foundation.FirstOrder.Incompleteness.First"

# ---------------------------------------------------------------------------
# Statements from the snapshot (all labels before the anchor).
# ---------------------------------------------------------------------------
HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(os.path.dirname(HERE))
SRCFILE = os.environ.get("SRC", os.path.join(REPO, "mm", "set.mm"))


def _load_all():
    text = open(SRCFILE, encoding="utf-8").read()
    k = text.find(" prvncefirst $p ")
    k = text.find("$.", k)
    text = re.sub(r"\$\(.*?\$\)", " ", text[:k + 2], flags=re.S)
    out = {}
    for m in re.finditer(r"(\S+)\s+\$([pae])\s+\|-(.*?)\$[=.]", text,
                         flags=re.S):
        out[m.group(1)] = " ".join(m.group(3).split())
    return out


del g.ALL[:]
_OLD = dict(g.OWN)
g.OWN.clear()
g._STMTS = _load_all()
# Labels of agent_gpr2.py not yet in the snapshot (development only).
for _k, _v in _OLD.items():
    if _k not in g._STMTS:
        g._STMTS[_k] = _v
ALL = g.ALL
stmt = g.stmt
R, T_ = g.R, g.T_

# ---------------------------------------------------------------------------
# Engine extensions:  singletons and pairs of classes, unions, images,
# inclusions.
# ---------------------------------------------------------------------------
_parse0 = g.parse


def parse(s, wff=False):
    """As ~ parse of agent_gpr1.py, also with ` { A } ` and ` { A , B } `
    (nodes ('sn', A) and ('pr', A, B))."""
    s = norm(s)
    for m in sorted(g.MAC, key=lambda m: -len(g.MAC[m])):
        s = s.replace(g.MAC[m], m)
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


_R0 = g.R


def R2(t):
    if isinstance(t, tuple) and t[0] == "sn":
        return f"{{ {R2(t[1])} }}"
    if isinstance(t, tuple) and t[0] == "pr":
        return f"{{ {R2(t[1])} , {R2(t[2])} }}"
    if isinstance(t, tuple) and t[0] in ("fv", "op", "if", "rel", "not"):
        k = t[0]
        if k == "fv":
            return f"( {R2(t[1])} ` {R2(t[2])} )"
        if k == "op":
            return f"( {R2(t[1])} {R2(t[2])} {R2(t[3])} )"
        if k == "if":
            return f"if ( {R2(t[1])} , {R2(t[2])} , {R2(t[3])} )"
        if k == "rel":
            return f"{R2(t[2])} {t[1]} {R2(t[3])}"
        return f"-. {R2(t[1])}"
    return _R0(t)


g.R = R2
R = R2
g.parse = parse


def T_(t):
    return parse(t) if isinstance(t, str) else t


g.T_ = T_

CLASSOPS = {"u.": ("uneq1d", "uneq2d", "uneq12d"),
            '"': ("imaeq1d", "imaeq2d", "imaeq12d")}


class Pf(g2.Pf):
    def cong(self, ctx, t, repl):
        if t in repl:
            return repl[t]
        if isinstance(t, tuple) and t[0] == "sn":
            a, A2 = self.cong(ctx, t[1], repl)
            if a is None:
                return None, t
            new = ("sn", A2)
            return self.add("sneqd", [a], imp(ctx, f"{R(t)} = {R(new)}")), new
        if isinstance(t, tuple) and t[0] == "pr":
            (a, A2), (b, B2) = self.cong(ctx, t[1], repl), \
                self.cong(ctx, t[2], repl)
            if a is None and b is None:
                return None, t
            new = ("pr", A2, B2)
            f = imp(ctx, f"{R(t)} = {R(new)}")
            if a is None:
                return self.add("preq2d", [b], f), new
            if b is None:
                return self.add("preq1d", [a], f), new
            return self.add("preq12d", [a, b], f), new
        if isinstance(t, tuple) and t[0] == "op" and t[2] in CLASSOPS:
            (a, A2), (b, B2) = self.cong(ctx, t[1], repl), \
                self.cong(ctx, t[3], repl)
            if a is None and b is None:
                return None, t
            new = ("op", A2, t[2], B2)
            f = imp(ctx, f"{R(t)} = {R(new)}")
            r1, r2, r12 = CLASSOPS[t[2]]
            if a is None:
                return self.add(r2, [b], f), new
            if b is None:
                return self.add(r1, [a], f), new
            return self.add(r12, [a, b], f), new
        return super().cong(ctx, t, repl)

    def wcong(self, ctx, c, repl):
        if c[0] == "rel" and c[1] == "C_":
            (a, X2), (b, Y2) = self.cong(ctx, c[2], repl), \
                self.cong(ctx, c[3], repl)
            if a is None and b is None:
                return None, c
            new = ("rel", "C_", X2, Y2)
            f = imp(ctx, f"( {R(c)} <-> {R(new)} )")
            if b is None:
                return self.add("sseq1d", [a], f), new
            if a is None:
                return self.add("sseq2d", [b], f), new
            return self.add("sseq12d", [a, b], f), new
        return super().wcong(ctx, c, repl)

    def _prim(self, ctx, v, t):
        # the lookup of ~ primreccovlook in any mapping variable
        if isinstance(t, tuple) and t[0] == "if":
            c, a, b = t[1], t[2], t[3]
            n1p, n2p = ("fv", "NC1st", v), ("fv", "NC2nd", v)
            if (c[0] == "rel" and c[1] == "<" and c[3] == n1p and b == "0"
                    and a == ("op", n2p, "NCNth",
                              ("op", ("op", n1p, "-", "1"), "-", c[2]))):
                return self.use(ctx, "primreccovlook",
                                [self.prim(ctx, v, c[2])], J=R(c[2]), p=v)
        return super()._prim(ctx, v, t)


g.Pf = Pf


def T(label, text, concl, steps, dv=(), hyps=(), lean=None):
    th = g.T(label, text, concl, steps, dv=dv, hyps=hyps)
    th["module"] = MOD
    th["lean"] = lean
    return th


# ---------------------------------------------------------------------------
# Wffs:  ('and', [..]) , ('or', [..]) with 2 or 3 members, leaves are
# conditions of the engine.
# ---------------------------------------------------------------------------
def RW(w):
    if w[0] in ("and", "or"):
        op = " /\\ " if w[0] == "and" else " \\/ "
        return "( " + op.join(RW(x) for x in w[1]) + " )"
    return R(w)


def wtoks(s):
    return s.split()


def wparse(s):
    """Parses a wff of conjunctions and disjunctions with atomic leaves
    (kept as strings)."""
    t = s.split()

    def close(i):
        d = 0
        for j in range(i, len(t)):
            if t[j] == "(":
                d += 1
            elif t[j] == ")":
                d -= 1
                if d == 0:
                    return j
        raise ValueError("unbalanced")

    def rec(i, j):
        """Tokens t[i:j]."""
        if t[i] == "(" and close(i) == j - 1:
            # top-level connectives inside
            parts, ops, k, start = [], set(), i + 1, i + 1
            while k < j - 1:
                if t[k] == "(":
                    k = close(k) + 1
                    continue
                if t[k] in ("/\\", "\\/"):
                    ops.add(t[k])
                    parts.append((start, k))
                    start = k + 1
                k += 1
            if ops:
                parts.append((start, j - 1))
                assert len(ops) == 1, s
                kind = "and" if ops == {"/\\"} else "or"
                return (kind, [rec(a, b) for a, b in parts])
        return " ".join(t[i:j])

    return rec(0, len(t))


def RWS(w):
    """Renders a wff with string leaves."""
    if isinstance(w, tuple) and w[0] in ("and", "or"):
        op = " /\\ " if w[0] == "and" else " \\/ "
        return "( " + op.join(RWS(x) for x in w[1]) + " )"
    return w if isinstance(w, str) else R(w)


# ---------------------------------------------------------------------------
# Small helpers.
# ---------------------------------------------------------------------------
def PR(v, b):
    return f"( {v} e. NN0 |-> {norm(b)} ) e. PrimRec"


def IF(w):
    return f"if ( {w} , 1 , 0 )"


def ctxv(pf, vs):
    """Context ` ( v1 e. NN0 /\\ ... ) ` for 1 to 4 classes, registered."""
    if len(vs) <= 3:
        return g.ctx_vars(pf, vs)
    a, b = vs[:2], vs[2:]
    A = "( " + " /\\ ".join(f"{v} e. NN0" for v in a) + " )"
    B = "( " + " /\\ ".join(f"{v} e. NN0" for v in b) + " )"
    C0 = f"( {A} /\\ {B} )"
    for v, r in zip(vs, ["simpll", "simplr", "simprl", "simprr"]):
        pf.put(C0, f"{v} e. NN0", pf.add(r, [], imp(C0, f"{v} e. NN0")))
    return C0


def bichain(pf, ctx, steps):
    """Chains biconditionals ` ( ctx -> ( a <-> b ) ) ` , ` ( b <-> c ) ` ...
    (all in the context)."""
    def sides(n):
        c, e = split_imp(pf.F[n])
        r = g._top(e, ("<->",))
        return r[1]
    a, b = sides(steps[0])
    cur = steps[0]
    for n in steps[1:]:
        x, y = sides(n)
        if x == b:
            cur = pf.add("bitrd", [cur, n], imp(ctx, f"( {a} <-> {y} )"))
            b = y
        elif y == b:
            cur = pf.add("bitr4d", [cur, n], imp(ctx, f"( {a} <-> {x} )"))
            b = x
        elif x == a:
            cur = pf.add("bitr3d", [cur, n], imp(ctx, f"( {b} <-> {y} )"))
            a, b = b, y
        else:
            raise ValueError(f"cannot chain {a} <-> {b} with {x} <-> {y}")
    return cur


def nest(cl):
    return cl[0] if len(cl) == 1 else f"( {cl[0]} NCPair {nest(cl[1:])} )"


def nestpairs(cl):
    """The pairs ` ( a , rest ) ` of a right nested pair, outermost first."""
    out = []
    while len(cl) > 1:
        out.append((T_(cl[0]), T_(nest(cl[1:]))))
        cl = cl[1:]
    return out


def mapof(label):
    """The mapping of a closed theorem ` M e. PrimRec ` ."""
    s = stmt(label)
    assert s.endswith(" e. PrimRec"), s
    return s[:-len(" e. PrimRec")]


def body_of(M):
    """Variable and body of the mapping ` ( v e. NN0 |-> body ) ` ."""
    t = M.split()
    assert t[0] == "(" and t[2] == "e." and t[3] == "NN0" and t[4] == "|->"
    return t[1], " ".join(t[5:-1])


# ---------------------------------------------------------------------------
# 3-ary connectives of tests.
# ---------------------------------------------------------------------------
def thm_conn3(label, kind):
    o = "/\\" if kind == "and" else "\\/"
    lab2 = "lsetpand" if kind == "and" else "lsetpor"
    df = "df-3an" if kind == "and" else "df-3or"
    pf = Pf()
    P = [PR("x", IF(w)) for w in ("ph", "ps", "ch")]
    C0 = f"( {P[0]} /\\ {P[1]} /\\ {P[2]} )"
    a = [pf.add(r, [], imp(C0, p)) for r, p in
         zip(["simp1", "simp2", "simp3"], P)]
    w12 = f"( ph {o} ps )"
    s = pf.use(C0, lab2, [a[0], a[1]], x="x", ph="ph", ps="ps")
    s = pf.use(C0, lab2, [s, a[2]], x="x", ph=w12, ps="ch")
    W3, W2 = f"( ph {o} ps {o} ch )", f"( {w12} {o} ch )"
    d = pf.lem(df, ph="ph", ps="ps", ch="ch")
    e = pf.add("ifbi", [], f"( ( {W3} <-> {W2} ) -> {IF(W3)} = {IF(W2)} )")
    e = pf.add("ax-mp", [d, e], f"{IF(W3)} = {IF(W2)}")
    m = pf.add("mpteq2i", [e], f"( x e. NN0 |-> {IF(W3)} ) = "
               f"( x e. NN0 |-> {IF(W2)} )")
    e2 = pf.add("eleq1i", [m], f"( {PR('x', IF(W3))} <-> {PR('x', IF(W2))} )")
    q = pf.add("sylibr", [s, e2], imp(C0, PR("x", IF(W3))))
    concl = imp(C0, PR("x", IF(W3)))
    w = "conjunction" if kind == "and" else "disjunction"
    T(label, f"The {w} of three primitive recursive tests (value 1 for true "
      f"and 0 for false) is a primitive recursive test, from ~ {lab2} .",
      concl, done(pf, C0, q, concl))


thm_conn3("drvnchkan3", "and")
thm_conn3("drvnchkor3", "or")


# ---------------------------------------------------------------------------
# Truncated predecessor and the conclusion of a derivation step.
# ---------------------------------------------------------------------------
DMX = "if ( N <_ 1 , 0 , ( N - 1 ) )"


def thm_dm():
    pf = Pf()
    D = "N e. NN"
    D1 = f"( {D} /\\ N <_ 1 )"
    o = pf.add("nnle1eq1", [], imp(D, "( N <_ 1 <-> N = 1 )"))
    o = pf.add("biimpa", [o], imp(D1, "N = 1"))
    o = pf.add("oveq1d", [o], imp(D1, "( N - 1 ) = ( 1 - 1 )"))
    o = pf.add("eqtrdi", [o, "1m1e0"], imp(D1, "( N - 1 ) = 0"))
    o = pf.add("eqcomd", [o], imp(D1, "0 = ( N - 1 )"))
    o2 = pf.add("eqidd", [], imp(f"( {D} /\\ -. N <_ 1 )",
                                 "( N - 1 ) = ( N - 1 )"))
    q = pf.add("ifeqda", [o, o2], imp(D, f"{DMX} = ( N - 1 )"))
    concl = imp(D, f"{DMX} = ( N - 1 )")
    T("drvnchkdm", "The truncated predecessor of a positive integer is its "
      "predecessor.  The checker of derivations computes ` ( N - 1 ) ` in "
      "this form, which is primitive recursive by ~ primrecmptsub .", concl,
      done(pf, D, q, concl))


thm_dm()


def thm_dc():
    pf = Pf()
    D = "N e. NN"
    a = pf.add("drvnchkdm", [], imp(D, f"{DMX} = ( N - 1 )"))
    a = pf.add("fveq2d", [a], imp(D, f"( NC1st ` {DMX} ) = "
                                     "( NC1st ` ( N - 1 ) )"))
    b = pf.lem("drvnicon", D="N")
    q = pf.add("eqtr4d", [a, b], imp(D, f"( NC1st ` {DMX} ) = "
                                        "( DConcn ` N )"))
    concl = imp(D, f"( NC1st ` {DMX} ) = ( DConcn ` N )")
    T("drvnchkdc", "The conclusion ` ( DConcn `` N ) ` of a derivation step "
      "with a positive code ` N ` is the first component of the truncated "
      "predecessor, see ~ drvnicon and ~ drvnchkdm .", concl,
      done(pf, D, q, concl))


thm_dc()


# ---------------------------------------------------------------------------
# The tests used by the checker.
# ---------------------------------------------------------------------------
SF0 = "( SForm ` 0 )"
SFF, STF = g.MAC["@SFF"], g.MAC["@STF"]
NEGF, SHF, SUBF = g.MAC["@NEGF"], g.MAC["@SHF"], g.MAC["@SUBF"]
SSD = f"( l e. NN0 |-> if ( ( LSetn ` l ) C_ {SF0} , 1 , 0 ) )"
SF0T = f"( n e. NN0 |-> if ( n e. {SF0} , 1 , 0 ) )"


def thm_sf0():
    pf = Pf()
    p = pf.prim("T.", "n", "( @SFF ` ( 0 NCPair n ) )")
    p = pf.add("mptru", [p], PR("n", f"( {SFF} ` ( 0 NCPair n ) )"))
    X = "n e. NN0"
    pf.put(X, X, pf.add("id", [], imp(X, X)))
    e = pf.add("eqid", [], f"{SFF} = {SFF}")
    v = pf.use(X, "prsynfsfpv", [pf.nn0(X, "0"), pf.nn0(X, "n")], hyps=[e],
               F=SFF, A="0", B="n")
    m = pf.add("mpteq2ia", [v], f"( n e. NN0 |-> ( {SFF} ` ( 0 NCPair n ) ) )"
               f" = {SF0T}")
    e2 = pf.add("eleq1i", [m], f"( {PR('n', f'( {SFF} ` ( 0 NCPair n ) )')} "
                f"<-> {SF0T} e. PrimRec )")
    q = pf.add("mpbi", [p, e2], f"{SF0T} e. PrimRec")
    T("drvnchksf0", "The test whether a number is the code of a formula "
      "(without free bound variables) is primitive recursive, from the "
      "semiformula test ~ prsynfsfpr at level ` 0 ` .", f"{SF0T} e. PrimRec",
      done(pf, "", q, f"{SF0T} e. PrimRec"), dv=["$d c n $."])


thm_sf0()


def thm_ssd():
    pf = Pf()
    a = pf.lem("drvnchksf0")
    b = pf.lem("lsetpssdec", A=SF0)
    q = pf.add("ax-mp", [a, b], f"{SSD} e. PrimRec")
    T("drvnchkssd", "The test whether the finite set coded by ` l ` consists "
      "of codes of formulas is primitive recursive, by ~ lsetpssdec and "
      "~ drvnchksf0 .", f"{SSD} e. PrimRec", done(pf, "", q,
                                                   f"{SSD} e. PrimRec"),
      dv=["$d l n $."])


thm_ssd()
SHB = "if ( c e. ( SForm ` c ) , ( FSh ` c ) , 0 )"
SHF3 = "( e e. NN0 |-> if ( e e. ( SForm ` e ) , ( FSh ` e ) , 0 ) )"
g.MAC["@SHF3"] = SHF3


def thm_shpr():
    pf = Pf()
    X = "c = e"
    i = pf.add("id", [], imp(X, X))
    h, bd = pf.cong(X, T_(SHB), {"c": (i, "e")})
    c = pf.add("cbvmptv", [h], f"{SHF} = {SHF3}")
    q = pf.add("eqeltrri", [c, pf.lem("prsynfshpr")], f"{SHF3} e. PrimRec")
    T("drvnchkshpr", "Version of ~ prsynfshpr with another bound variable, "
      "for use with ~ lsetpeqimapr .", f"{SHF3} e. PrimRec",
      done(pf, "", q, f"{SHF3} e. PrimRec"), dv=["$d c e $."])
    pf = Pf()
    i = pf.add("id", [], imp(X, X))
    h, bd = pf.cong(X, T_(SHB), {"c": (i, "e")})
    c = pf.add("cbvmptv", [h], f"{SHF} = {SHF3}")
    f = pf.add("fveq1i", [c], f"( {SHF} ` A ) = ( {SHF3} ` A )")
    v = pf.lem("prsynfshval", A="A", N="N")
    C0 = "A e. ( SForm ` N )"
    q = pf.add("eqtr3id", [f, v], imp(C0, f"( {SHF3} ` A ) = ( FSh ` A )"))
    concl = imp(C0, f"( {SHF3} ` A ) = ( FSh ` A )")
    T("drvnchkshval", "Version of ~ prsynfshval with another bound "
      "variable.", concl, done(pf, C0, q, concl),
      dv=["$d c e $.", "$d e A $.", "$d c A $.", "$d c N $."])


thm_shpr()
EQIMA = norm(stmt("lsetpeqimapr").split(" -> ", 1)[1][:-len(
    " e. PrimRec )")].replace("( F \"", f"( {SHF3} \""))


def thm_impr():
    pf = Pf()
    a = pf.lem("drvnchkshpr")
    b = pf.lem("lsetpeqimapr", F=SHF3)
    q = pf.add("ax-mp", [a, b], f"{EQIMA} e. PrimRec")
    T("drvnchkimpr", "The test whether the set coded by ` s ` is the union "
      "of the image of the set coded by ` g ` under the guarded shift "
      "~ drvnchkshpr and the singleton of ` x ` is primitive recursive, with "
      "the parameters paired as ` c = ( s NCPair ( g NCPair x ) ) ` , by "
      "~ lsetpeqimapr .", f"{EQIMA} e. PrimRec",
      done(pf, "", q, f"{EQIMA} e. PrimRec"), dv=["$d c e $."])


thm_impr()

# name -> (closed label, classes, rhs of the condition with the classes)
TESTS = {
    "sn": ("lsetpeqsnpr", ["S", "G", "X"],
           "( LSetn ` S ) = ( ( LSetn ` G ) u. { X } )"),
    "prs": ("lsetpeqprspr", ["S", "G", "X", "Y"],
            "( LSetn ` S ) = ( ( LSetn ` G ) u. { X , Y } )"),
    "un": ("lsetpequnpr", ["S", "G", "H"],
           "( LSetn ` S ) = ( ( LSetn ` G ) u. ( LSetn ` H ) )"),
    "pair": ("lsetpeqpairpr", ["S", "X", "Y"],
             "( LSetn ` S ) = { X , Y }"),
    "sing": ("lsetpeqsingpr", ["S", "X"], "( LSetn ` S ) = { X }"),
    "ss": ("lsetpsspr", ["A", "B"], "( LSetn ` A ) C_ ( LSetn ` B )"),
    "ima": ("drvnchkimpr", ["S", "G", "X"],
            f"( LSetn ` S ) = ( ( {SHF3} \" ( LSetn ` G ) ) u. {{ X }} )"),
    "ssd": ("drvnchkssd", ["A"], f"( LSetn ` A ) C_ {SF0}"),
}
TMAP = {}
for _k, (_lab, _cl, _rhs) in TESTS.items():
    _M = norm(mapof(_lab))
    TMAP[_k] = _M
    g.MAC["@T" + _k.upper()] = _M
    g.FNS[_M] = _lab


def vlemma(k):
    lab, cl, rhs = TESTS[k]
    M = TMAP[k]
    v, body = body_of(M)
    pf = Pf()
    C0 = ctxv(pf, cl)
    arg = nest(cl)
    s1, b2 = g.fvmap(pf, C0, M, v, body, arg)
    st, b3 = g.pairsimp(pf, C0, b2, nestpairs(cl))
    assert R(b3) == norm(IF(rhs)), (R(b3), IF(rhs))
    e = pf.trans(C0, [s1] + st)
    e1 = pf.add("eqeq1d", [e], imp(C0, f"( ( {M} ` {arg} ) = 1 <-> "
                                       f"{IF(rhs)} = 1 )"))
    e2 = pf.a1i(C0, pf.lem("prsynif10", ph=rhs))
    q = pf.add("bitrd", [e1, e2], imp(C0, f"( ( {M} ` {arg} ) = 1 <-> "
                                          f"{norm(rhs)} )"))
    concl = imp(C0, f"( ( {M} ` {arg} ) = 1 <-> {norm(rhs)} )")
    T(f"drvnchkv{k}", f"Value of the primitive recursive test ~ {lab} at "
      "the paired parameters:  it is ` 1 ` exactly when the condition "
      "holds.", concl, done(pf, C0, q, concl),
      dv=[f"$d {v} {c} $." for c in cl] + (["$d c e $."] if k == "ima"
                                            else []))


for _k in TESTS:
    vlemma(_k)


def vlemma_sf(lab, pv, M, cls):
    pf = Pf()
    C0 = ctxv(pf, ["K", "X"])
    e = pf.add("eqid", [], f"{M} = {M}")
    v = pf.use(C0, pv, [pf.need(C0, "K e. NN0"), pf.need(C0, "X e. NN0")],
               hyps=[e], F=M, A="K", B="X")
    rhs = f"X e. ( {cls} ` K )"
    e1 = pf.add("eqeq1d", [v], imp(C0, f"( ( {M} ` ( K NCPair X ) ) = 1 <-> "
                                       f"{IF(rhs)} = 1 )"))
    e2 = pf.a1i(C0, pf.lem("prsynif10", ph=rhs))
    q = pf.add("bitrd", [e1, e2], imp(C0, f"( ( {M} ` ( K NCPair X ) ) = 1 "
                                          f"<-> {rhs} )"))
    concl = imp(C0, f"( ( {M} ` ( K NCPair X ) ) = 1 <-> {rhs} )")
    w = "semiformula" if cls == "SForm" else "semiterm"
    T(lab, f"The {w} test is ` 1 ` at the pair of ` K ` and ` X ` exactly "
      f"when ` X ` is in ` ( {cls} `` K ) ` , by ~ {pv} .", concl,
      done(pf, C0, q, concl), dv=["$d c K $.", "$d c X $."])


vlemma_sf("drvnchkvsf", "prsynfsfpv", SFF, "SForm")
vlemma_sf("drvnchkvst", "prsynstval", STF, "STerm")


def thm_ima():
    """The guarded shift has the same image as ` FSh ` on formulas."""
    pf = Pf()
    L = "( LSetn ` G )"
    C0 = f"{L} C_ {SF0}"
    h = pf.add("id", [], imp(C0, C0))
    f1 = pf.add("ax-mp", [pf.lem("drvnchkshpr"), pf.lem("primrecf", F=SHF3)],
                f"{SHF3} : NN0 --> NN0")
    f1 = pf.add("ax-mp", [f1, pf.lem("ffn", F=SHF3, A="NN0", B="NN0")],
                f"{SHF3} Fn NN0")
    j = pf.add("pm3.2i", [f1, pf.lem("fshfn")],
               f"( {SHF3} Fn NN0 /\\ FSh Fn NN0 )")
    j = pf.a1i(C0, j)
    s = pf.add("sstrdi", [h, pf.lem("sformss", N="0")], imp(C0, f"{L} C_ NN0"))
    j = pf.add("jca", [j, s], imp(C0, f"( ( {SHF3} Fn NN0 /\\ FSh Fn NN0 ) /\\"
                                      f" {L} C_ NN0 )"))
    K = f"( {C0} /\\ b e. {L} )"
    m = pf.add("sselda", [h], imp(K, f"b e. {SF0}"))
    v = pf.add("syl", [m, pf.lem("drvnchkshval", A="b", N="0")],
               imp(K, f"( {SHF3} ` b ) = ( FSh ` b )"))
    r = pf.add("ralrimiva", [v], imp(C0, f"A. b e. {L} ( {SHF3} ` b ) = "
                                         "( FSh ` b )"))
    fr = pf.lem("fvreseq", F=SHF3, G="FSh", A="NN0", B=L, x="b")
    e = pf.add("biimpar", [pf.add("syl", [j, fr], imp(C0, split_imp(
        pf.F[fr])[1]))], imp(f"( {C0} /\\ A. b e. {L} ( {SHF3} ` b ) = "
                             "( FSh ` b ) )", f"( {SHF3} |` {L} ) = "
                             f"( FSh |` {L} )"))
    e = pf.add("mpdan", [r, e], imp(C0, f"( {SHF3} |` {L} ) = "
                                        f"( FSh |` {L} )"))
    e = pf.add("rneqd", [e], imp(C0, f"ran ( {SHF3} |` {L} ) = "
                                     f"ran ( FSh |` {L} )"))
    q = pf.add("3eqtr4g", [e, pf.lem("df-ima", A=SHF3, B=L),
                           pf.lem("df-ima", A="FSh", B=L)],
               imp(C0, f"( {SHF3} \" {L} ) = ( FSh \" {L} )"))
    concl = imp(C0, f"( {SHF3} \" {L} ) = ( FSh \" {L} )")
    T("drvnchkima", "On a coded set of formulas, the guarded shift "
      "~ drvnchkshpr has the same image as ` FSh ` .", concl,
      done(pf, C0, q, concl), dv=["$d b G $.", "$d b e $."])


thm_ima()


def thm_vima2():
    pf = Pf()
    L = "( LSetn ` G )"
    A = "( S e. NN0 /\\ G e. NN0 /\\ X e. NN0 )"
    C0 = f"( {A} /\\ {L} C_ {SF0} )"
    a = pf.add("simpl", [], imp(C0, A))
    v = pf.add("syl", [a, pf.lem("drvnchkvima")], imp(C0, split_imp(
        stmt("drvnchkvima"))[1]))
    i = pf.add("simpr", [], imp(C0, f"{L} C_ {SF0}"))
    i = pf.add("syl", [i, pf.lem("drvnchkima")], imp(
        C0, f"( {SHF3} \" {L} ) = ( FSh \" {L} )"))
    i = pf.add("uneq1d", [i], imp(C0, f"( ( {SHF3} \" {L} ) u. {{ X }} ) = "
                                      f"( ( FSh \" {L} ) u. {{ X }} )"))
    i = pf.add("eqeq2d", [i], imp(C0, f"( ( LSetn ` S ) = ( ( {SHF3} \" {L} )"
                                      f" u. {{ X }} ) <-> ( LSetn ` S ) = "
                                      f"( ( FSh \" {L} ) u. {{ X }} ) )"))
    q = pf.add("bitrd", [v, i], imp(C0, f"( ( {TMAP['ima']} ` "
                                        "( S NCPair ( G NCPair X ) ) ) = 1 "
                                        f"<-> ( LSetn ` S ) = ( ( FSh \" {L} )"
                                        " u. { X } ) )"))
    concl = split_imp(pf.F[q])
    concl = imp(concl[0], concl[1])
    T("drvnchkvima2", "Value of the test ~ drvnchkimpr on a coded set of "
      "formulas:  the guarded shift may be replaced by ` FSh ` , by "
      "~ drvnchkima .", concl, done(pf, C0, q, concl),
      dv=["$d c S $.", "$d c G $.", "$d c X $.", "$d c e $."])


thm_vima2()

# ---------------------------------------------------------------------------
# The characteristic function and its history.
# ---------------------------------------------------------------------------
FDB = "if ( x e. Drvn , 1 , 0 )"
FD = f"( x e. NN0 |-> {FDB} )"
FH = ("f", f"F = {FD}")
g.fmap_thm("drvnchkf", "Lemma for ~ drvnchkpr :  the characteristic "
           "function of ` Drvn ` maps ` NN0 ` to ` NN0 ` .", FD, FDB, v="x")
ALL[-1]["dvlines"] = []
HSFN = "( @HSF ` N )"
LOOKN = f"if ( J < N , ( {HSFN} NCNth ( ( N - 1 ) - J ) ) , 0 )"


def thm_lk():
    pf = Pf(hyps=[FH])
    C0 = "( N e. NN0 /\\ J e. NN0 /\\ J < N )"
    for v, r in [("N e. NN0", "simp1"), ("J e. NN0", "simp2"),
                 ("J < N", "simp3")]:
        pf.put(C0, v, pf.add(r, [], imp(C0, v)))
    ff = pf.a1i(C0, pf.add("drvnchkf", ["f"], "F : NN0 --> NN0"))
    pf.put(C0, "F : NN0 --> NN0", ff)
    a = pf.use(C0, "covlookf", [ff, pf.need(C0, "N e. NN0"),
                                pf.need(C0, "J e. NN0"),
                                pf.need(C0, "J < N")], F="F", N="N", J="J")
    b, _ = g.fvmap(pf, C0, FD, "x", FDB, "J", Fn="F", hyp="f")
    e = pf.trans(C0, [a, b])
    L = R(T_(LOOKN))
    e1 = pf.add("eqeq1d", [e], imp(C0, f"( {L} = 1 <-> "
                                       "if ( J e. Drvn , 1 , 0 ) = 1 )"))
    e2 = pf.a1i(C0, pf.lem("prsynif10", ph="J e. Drvn"))
    q = pf.add("bitrd", [e1, e2], imp(C0, f"( {L} = 1 <-> J e. Drvn )"))
    concl = imp(C0, f"( {L} = 1 <-> J e. Drvn )")
    T("drvnchklk", "Lemma for ~ drvnchkpr :  the lookup ~ covlook in the "
      "history of the characteristic function ` F ` of ` Drvn ` at a "
      "smaller argument ` J ` is ` 1 ` exactly when ` J ` is a code of a "
      "derivation.", concl, done(pf, C0, q, concl), hyps=[FH],
      dv=["$d u v F $.", "$d u v J $.", "$d u v N $.", "$d x J $."])


thm_lk()


# ---------------------------------------------------------------------------
# The eight cases of ~ drvnirec , their computed tests, and the walk proving
# that a test is ` 1 ` exactly when the case holds.
# ---------------------------------------------------------------------------
def _cases():
    s = stmt("drvnirec").split()
    inner = " ".join(s[s.index("<->") + 1:-2])
    w = wparse(inner)
    assert RWS(w) == inner
    out = []
    for grp in w[1]:
        out += grp[1]
    return w, out


DISJW, CASES = _cases()
DD = ("op", "D", "-", "1")
N1Y, N2Y = ("fv", "NC1st", "y"), ("fv", "NC2nd", "y")
HNN = ("fv", "@HSF", "n")
MODES = {
    "n": dict(N="n", DM=("op", "n", "-", "1"), H=HNN),
    "y": dict(N=N1Y, DM=("if", ("rel", "<_", N1Y, "1"), "0",
                         ("op", N1Y, "-", "1")), H=N2Y),
}


def msub(t, mode):
    m = MODES[mode]
    t = g.sub(t, DD, m["DM"])
    for a, b in (("D", m["N"]), ("@N", m["N"]), ("@H", m["H"])):
        t = g.sub(t, a, b)
    return t


def DCX(X):
    return ("fv", "NC1st", ("if", ("rel", "<_", X, "1"), "0",
                            ("op", X, "-", "1")))


def trterm(t):
    """The computed version of a term (D-form)."""
    if not isinstance(t, tuple):
        return t
    if t[0] == "fv" and t[1] == "DConcn":
        if t[2] == "D":
            return ("fv", "NC1st", DD)
        return DCX(t[2])
    if t[0] == "fv" and t[1] == "FNeg":
        return ("fv", "@NEGF", t[2])
    if t[0] == "op" and t[1] == "0" and isinstance(t[2], tuple) and \
            t[2][0] == "fv" and t[2][1] == "FSubst":
        a, u = t[2][2], t[3]
        if isinstance(a, tuple) and a[0] == "fv" and a[1] == "FSh":
            a = ("fv", "@SHF", a[2])
        return ("fv", "@SUBF", ("op", "0", "NCPair",
                                ("op", ("op", "0", "NCPair", u), "NCPair",
                                 a)))
    return tuple(trterm(x) if isinstance(x, tuple) else x for x in t)


def LOOK(X):
    return ("if", ("rel", "<", X, "@N"),
            ("op", "@H", "NCNth", ("op", ("op", "@N", "-", "1"), "-", X)),
            "0")


def classify(L):
    """Kind and original arguments of a leaf (D-form tree)."""
    r, A, B = L[1], L[2], L[3]
    if r == "e." and B == "Drvn":
        return "lk", [A]
    if r == "e." and B == ("fv", "SForm", "0"):
        return "sf0", [A]
    if r == "e." and B == ("fv", "SForm", "1"):
        return "sf1", [A]
    if r == "e." and B == ("fv", "STerm", "0"):
        return "st0", [A]
    if r == "C_" and B == ("fv", "SForm", "0"):
        return "ssd", [A[2]]
    if r == "C_":
        return "ss", [A[2], B[2]]
    if r == "=" and isinstance(A, tuple) and A[1] == "LSetn":
        S = A[2]
        if B[0] == "pr":
            return "pair", [S, B[1], B[2]]
        if B[0] == "sn":
            return "sing", [S, B[1]]
        P, Q = B[1], B[3]
        if P[0] == "op" and P[2] == '"':
            return "ima", [S, P[3][2], Q[1]]
        G = P[2]
        if Q[0] == "sn":
            return "sn", [S, G, Q[1]]
        if Q[0] == "pr":
            return "prs", [S, G, Q[1], Q[2]]
        return "un", [S, G, Q[2]]
    return "id", []


def trleaf(L):
    """The computed leaf (D-form)."""
    k, args = classify(L)
    if k == "id":
        return L
    if k == "lk":
        return ("rel", "=", LOOK(args[0]), "1")
    if k in ("sf0", "sf1", "st0"):
        F = "@STF" if k == "st0" else "@SFF"
        return ("rel", "=", ("fv", F, ("op", k[2], "NCPair", args[0])), "1")
    tr = [trterm(a) for a in args]
    return ("rel", "=", ("fv", "@T" + k.upper(), T_(nest([R(a) for a in tr]))),
            "1")


def wmap(w, f):
    if isinstance(w, tuple) and w[0] in ("and", "or"):
        return (w[0], [wmap(x, f) for x in w[1]])
    return f(w)


def leaves_d(k):
    return wmap(CASES[k], lambda s: parse(s, wff=True))


def psi(k, mode):
    return wmap(leaves_d(k), lambda L: msub(trleaf(L), mode))


def corig(k):
    return wmap(leaves_d(k), lambda L: msub(L, "n"))


def GK(k):
    return f"( y e. NN0 |-> {IF(RW(psi(k, 'y')))} )"


# --- primitive recursiveness of a wff test ---------------------------------
def primw(pf, ctx, v, w):
    if w[0] in ("and", "or"):
        ps = [primw(pf, ctx, v, x) for x in w[1]]
        names = ["ph", "ps", "ch"]
        subs = {n: RW(x) for n, x in zip(names, w[1])}
        if len(ps) == 2:
            lab = "lsetpand" if w[0] == "and" else "lsetpor"
        else:
            lab = "drvnchkan3" if w[0] == "and" else "drvnchkor3"
        return pf.use(ctx, lab, ps, x=v, **subs)
    return pf.prim(ctx, v, ("if", w, "1", "0"))


def thm_pk(k):
    pf = Pf()
    w = psi(k, "y")
    p = primw(pf, "T.", "y", w)
    concl = f"{GK(k)} e. PrimRec"
    q = pf.add("mptru", [p], concl)
    T(f"drvnchkp{k}", f"Lemma for ~ drvnchkpr :  the test of case {k} of "
      "~ drvnirec (the " + WHAT[k] + " rule) is primitive recursive.  It "
      "reads the components of the code ` ( NC1st `` y ) ` of a derivation "
      "step, looks up their membership in ` Drvn ` in the history "
      "` ( NC2nd `` y ) ` with ~ primreccovlook , and tests formulas, terms "
      "and the equations between coded sets with ~ prsynfsfpr , "
      "~ prsynstermpr and the paired tests of ~ lsetpeqsnpr and its "
      "relatives.", concl, done(pf, "", q, concl), dv=PKDV)


PKDV = ["$d c e l q w y z $."]
WHAT = ["identity", "verum", "weakening", "disjunction", "conjunction",
        "universal quantifier", "existential quantifier", "cut"]


# --- wff congruence --------------------------------------------------------
def wcongw(pf, ctx, w, repl):
    if w[0] in ("and", "or"):
        res = [wcongw(pf, ctx, x, repl) for x in w[1]]
        if all(s is None for s, _ in res):
            return None, w
        new = (w[0], [n for _, n in res])
        st = [s if s is not None else pf.add(
            "biidd", [], imp(ctx, f"( {RW(x)} <-> {RW(x)} )"))
            for (s, _), x in zip(res, w[1])]
        lab = {("and", 2): "anbi12d", ("and", 3): "3anbi123d",
               ("or", 2): "orbi12d", ("or", 3): "3orbi123d"}[
            (w[0], len(w[1]))]
        return pf.add(lab, st, imp(ctx, f"( {RW(w)} <-> {RW(new)} )")), new
    return pf.wcong(ctx, w, repl)


# --- the walk from the computed test to the case --------------------------
K0 = "n e. NN"
PN = ("op", "n", "NCPair", HNN)


def comp_lt(pf, ctx, X):
    """` ( ctx -> X < n ) ` for a component ` X ` of ` ( n - 1 ) ` ."""
    f = f"{R(X)} < n"
    s = pf.get(ctx, f)
    if s:
        return s
    if X == ("op", "n", "-", "1"):
        raise ValueError("base bound not registered")
    assert X[0] == "fv" and X[1] in ("NC1st", "NC2nd"), X
    A = X[2]
    lt = comp_lt(pf, ctx, A)
    b = pf.use(ctx, "drvnilt", [pf.need(ctx, "n e. NN"), pf.nn0(ctx, A), lt],
               D="n", A=R(A))
    if X[1] == "NC1st":
        s = pf.add("simpld", [b], imp(ctx, f))
    else:
        s = pf.add("simprd", [b], imp(ctx, f))
    return pf.put(ctx, f, s)


def facts(pf, ctx, w, step):
    """Registers the leaves of the conjunct ` w ` proved by ` step ` ."""
    if w[0] == "and":
        refs = (["simpld", "simprd"] if len(w[1]) == 2 else
                ["simp1d", "simp2d", "simp3d"])
        for r, x in zip(refs, w[1]):
            facts(pf, ctx, x, pf.add(r, [step], imp(ctx, RW(x))))
        return
    if w[0] == "or":
        return
    pf.put(ctx, RW(w), step)
    if w[0] == "rel" and w[1] == "e." and w[3] == "Drvn":
        X = R(w[2])
        nn = pf.add("syl", [step, pf.lem("drvnnn", D=X)],
                    imp(ctx, f"{X} e. NN"))
        pf.put(ctx, f"{X} e. NN", nn)
        pf.put(ctx, f"( {X} - 1 ) e. NN0",
               pf.add("syl", [nn, pf.lem("nnm1nn0", N=X)],
                      imp(ctx, f"( {X} - 1 ) e. NN0")))


def ext(pf, ctx, w):
    new = pf.ext(ctx, RW(w))
    facts(pf, new, w, pf.need(new, RW(w)))
    return new


def sflevel(pf, ctx, X):
    for k in ("0", "1"):
        if pf.get(ctx, f"{R(X)} e. ( SForm ` {k} )"):
            return k
    raise ValueError(f"no level for {R(X)}")


def tstep(pf, ctx, aD):
    """(step ` ( ctx -> a' = a ) ` , a' , a) for an argument in D-form, or
    (None, a, a) when it is unchanged."""
    a = msub(aD, "n")
    a2 = msub(trterm(aD), "n")
    if a2 == a:
        return None, a2, a
    f = imp(ctx, f"{R(a2)} = {R(a)}")
    if aD == ("fv", "DConcn", "D"):
        s = pf.add("syl", [pf.need(ctx, "n e. NN"), pf.lem("drvnicon", D="n")],
                   imp(ctx, f"{R(a)} = {R(a2)}"))
        return pf.add("eqcomd", [s], f), a2, a
    if aD[0] == "fv" and aD[1] == "DConcn":
        X = R(a[2])
        s = pf.add("syl", [pf.need(ctx, f"{X} e. NN"),
                           pf.lem("drvnchkdc", N=X)], f)
        return s, a2, a
    if aD[0] == "fv" and aD[1] == "FNeg":
        X = a[2]
        k = sflevel(pf, ctx, X)
        s = pf.add("syl", [pf.need(ctx, f"{R(X)} e. ( SForm ` {k} )"),
                           pf.lem("prsynfnegval", A=R(X), N=k)], f)
        return s, a2, a
    if aD[0] == "op" and aD[2][0] == "fv" and aD[2][1] == "FSubst":
        P, U = a[2][2], a[3]
        pf.put(ctx, "0 e. NN0", pf.a1i(ctx, pf.lem("0nn0")))
        steps = []
        if P[0] == "fv" and P[1] == "FSh":
            A = P[2]
            sh = pf.add("syl", [pf.need(ctx, f"{R(A)} e. ( SForm ` 1 )"),
                                pf.lem("prsynfshval", A=R(A), N="1")],
                        imp(ctx, f"( {SHF} ` {R(A)} ) = ( FSh ` {R(A)} )"))
            c, new = pf.cong(ctx, a2, {("fv", "@SHF", A): (sh, P)})
            steps.append(c)
            pm = pf.add("syl", [pf.need(ctx, f"{R(A)} e. ( SForm ` 1 )"),
                                pf.lem("sformopshcl", A=R(A), N="1")],
                        imp(ctx, f"{R(P)} e. ( SForm ` 1 )"))
            um = pf.use(ctx, "stermfvar", [pf.nn0(ctx, "1"), pf.nn0(ctx, "0")],
                        N="1", A="0")
        else:
            pm = pf.need(ctx, f"{R(P)} e. ( SForm ` 1 )")
            t0 = pf.need(ctx, f"{R(U)} e. ( STerm ` 0 )")
            z1 = pf.add("eleqtri", [pf.lem("1nn0"), pf.lem("nn0uz")],
                        "1 e. ( ZZ>= ` 0 )")
            mono = pf.add("stermmono", [], inst_mono())
            mono = pf.add("mp2an", [pf.lem("0nn0"), z1, mono],
                          "( STerm ` 0 ) C_ ( STerm ` 1 )")
            um = pf.add("sseli", [mono],
                        f"( {R(U)} e. ( STerm ` 0 ) -> {R(U)} e. "
                        "( STerm ` 1 ) )")
            um = pf.add("syl", [t0, um], imp(ctx, f"{R(U)} e. ( STerm ` 1 )"))
        v = pf.use(ctx, "prsynfsubval", [pf.need(ctx, "0 e. NN0"), um, pm],
                   K="0", U=R(U), N="1", A=R(P))
        s = pf.trans(ctx, steps + [v])
        return s, a2, a
    raise ValueError(f"no translation step for {R(a)}")


def inst_mono():
    return g.inst("stermmono", {"N": "0", "M": "1"})


VLAB = {"sn": "drvnchkvsn", "prs": "drvnchkvprs", "un": "drvnchkvun",
        "pair": "drvnchkvpair", "sing": "drvnchkvsing", "ss": "drvnchkvss",
        "ima": "drvnchkvima2", "ssd": "drvnchkvssd"}


def leafproof(pf, ctx, LD):
    """` ( ctx -> ( L' <-> L ) ) ` for a leaf in D-form, or None."""
    k, argsD = classify(LD)
    L = msub(LD, "n")
    L2 = msub(trleaf(LD), "n")
    if k == "id":
        return None
    concl = imp(ctx, f"( {R(L2)} <-> {R(L)} )")
    if k == "lk":
        X = msub(argsD[0], "n")
        s = pf.use(ctx, "drvnchklk", [pf.nn0(ctx, "n"), pf.nn0(ctx, X),
                                      comp_lt(pf, ctx, X)],
                   hyps=["f"], N="n", J=R(X))
        assert pf.F[s] == norm(concl), (pf.F[s], concl)
        return s
    if k in ("sf0", "sf1", "st0"):
        X = msub(argsD[0], "n")
        lab = "drvnchkvst" if k == "st0" else "drvnchkvsf"
        s = pf.use(ctx, lab, [pf.nn0(ctx, k[2]), pf.nn0(ctx, X)], K=k[2],
                   X=R(X))
        assert pf.F[s] == norm(concl), (pf.F[s], concl)
        return s
    _, cl, _ = TESTS[k]
    trs = [tstep(pf, ctx, aD) for aD in argsD]
    nests2 = T_(nest([R(a2) for _, a2, _ in trs]))
    nests = T_(nest([R(a) for _, _, a in trs]))
    repl = {}
    for s, a2, a in trs:
        if s is not None:
            repl[a2] = (s, a)
            pf.put(ctx, f"{R(a)} e. NN0", pf.add(
                "eqeltrrd", [s, pf.nn0(ctx, a2)],
                imp(ctx, f"{R(a)} e. NN0")))
    M = "@T" + k.upper()
    steps = []
    if repl:
        c, new = pf.cong(ctx, nests2, repl)
        assert new == nests, (R(new), R(nests))
        c = pf.add("fveq2d", [c], imp(ctx, f"( {R(M)} ` {R(nests2)} ) = "
                                           f"( {R(M)} ` {R(nests)} )"))
        steps.append(pf.add("eqeq1d", [c], imp(
            ctx, f"( ( {R(M)} ` {R(nests2)} ) = 1 <-> ( {R(M)} ` "
            f"{R(nests)} ) = 1 )")))
    args = [pf.nn0(ctx, a) for _, _, a in trs]
    subs = {c: R(a) for c, (_, _, a) in zip(cl, trs)}
    if k == "ima":
        G = trs[1][2]
        args = args + [pf.need(ctx, f"( LSetn ` {R(G)} ) C_ {SF0}")]
    v = pf.use(ctx, VLAB[k], args, **subs)
    steps.append(v)
    s = bichain(pf, ctx, steps)
    assert pf.F[s] == norm(concl), (pf.F[s], concl)
    return s


def walk(pf, ctx, wD):
    """` ( ctx -> ( psi <-> case ) ) ` along the wff ` wD ` (leaves in
    D-form), or None when nothing changes."""
    W2 = wmap(wD, lambda L: msub(trleaf(L), "n"))
    W = wmap(wD, lambda L: msub(L, "n"))
    if wD[0] == "or":
        st = [walk(pf, ctx, x) for x in wD[1]]
        if all(s is None for s in st):
            return None
        st = [s if s is not None else pf.add(
            "biidd", [], imp(ctx, f"( {RW(wmap(x, lambda L: msub(L, 'n')))} "
                             f"<-> {RW(wmap(x, lambda L: msub(L, 'n')))} )"))
            for s, x in zip(st, wD[1])]
        lab = "orbi12d" if len(st) == 2 else "3orbi123d"
        return pf.add(lab, st, imp(ctx, f"( {RW(W2)} <-> {RW(W)} )"))
    if wD[0] == "and":
        if len(wD[1]) == 3:
            A, B, C = wD[1]
            w2 = ("and", [A, ("and", [B, C])])
            s = walk(pf, ctx, w2)
            if s is None:
                return None
            nw2 = wmap(w2, lambda L: msub(trleaf(L), "n"))
            nw = wmap(w2, lambda L: msub(L, "n"))
            a1 = pf.a1i(ctx, pf.lem("3anass", ph=RW(W2[1][0]),
                                    ps=RW(W2[1][1]), ch=RW(W2[1][2])))
            a2 = pf.a1i(ctx, pf.lem("3anass", ph=RW(W[1][0]),
                                    ps=RW(W[1][1]), ch=RW(W[1][2])))
            return bichain(pf, ctx, [a1, s, a2])
        A, B = wD[1]
        s1 = walk(pf, ctx, A)
        ctx2 = ext(pf, ctx, wmap(A, lambda L: msub(L, "n")))
        s2 = walk(pf, ctx2, B)
        A2 = RW(wmap(A, lambda L: msub(trleaf(L), "n")))
        A1 = RW(wmap(A, lambda L: msub(L, "n")))
        B2 = RW(wmap(B, lambda L: msub(trleaf(L), "n")))
        B1 = RW(wmap(B, lambda L: msub(L, "n")))
        steps = []
        if s1 is not None:
            steps.append(pf.add("anbi1d", [s1], imp(
                ctx, f"( ( {A2} /\\ {B2} ) <-> ( {A1} /\\ {B2} ) )")))
        if s2 is not None:
            steps.append(pf.add("pm5.32da", [s2], imp(
                ctx, f"( ( {A1} /\\ {B2} ) <-> ( {A1} /\\ {B1} ) )")))
        if not steps:
            return None
        return bichain(pf, ctx, steps)
    return leafproof(pf, ctx, wD)


def setup_k0(pf):
    ctx = K0
    pf.put(ctx, ctx, pf.add("id", [], imp(ctx, ctx)))
    pf.put(ctx, "n e. NN0", pf.add("nnnn0", [], imp(ctx, "n e. NN0")))
    pf.put(ctx, "( n - 1 ) e. NN0", pf.add("nnm1nn0", [],
                                           imp(ctx, "( n - 1 ) e. NN0")))
    r = pf.add("nnred", [pf.need(ctx, ctx)], imp(ctx, "n e. RR"))
    pf.put(ctx, "( n - 1 ) < n", pf.add("ltm1d", [r],
                                        imp(ctx, "( n - 1 ) < n")))
    pf.put(ctx, "F : NN0 --> NN0", pf.a1i(ctx, pf.add(
        "drvnchkf", ["f"], "F : NN0 --> NN0")))
    return ctx


CKDV = ["$d c e l n q u v w y z $.", "$d u v y F $.", "$d n x $."]


def thm_ck(k):
    pf = Pf(hyps=[FH])
    ctx = setup_k0(pf)
    G = GK(k)
    wy, wn = psi(k, "y"), psi(k, "n")
    Pn = R(PN)
    K1 = pf.ext(ctx, f"y = {Pn}")
    e0 = pf.need(K1, f"y = {Pn}")
    ab = pf.add("jca", [pf.nn0(K1, "n"), pf.nn0(K1, HNN)],
                imp(K1, f"( n e. NN0 /\\ {R(HNN)} e. NN0 )"))
    e1 = pf.trans(K1, [pf.add("fveq2d", [e0], imp(K1, f"( NC1st ` y ) = "
                                                      f"( NC1st ` {Pn} )")),
                       pf.use(K1, "nc1stpair", [ab], A="n", B=R(HNN))])
    e2 = pf.trans(K1, [pf.add("fveq2d", [e0], imp(K1, f"( NC2nd ` y ) = "
                                                      f"( NC2nd ` {Pn} )")),
                       pf.use(K1, "nc2ndpair", [ab], A="n", B=R(HNN))])
    DMY = MODES["y"]["DM"]
    c, new = pf.cong(K1, DMY, {N1Y: (e1, "n")})
    d = pf.add("syl", [pf.need(K1, "n e. NN"), pf.lem("drvnchkdm", N="n")],
               imp(K1, f"{R(new)} = ( n - 1 )"))
    ds = pf.trans(K1, [c, d])
    wc, neww = wcongw(pf, K1, wy, {DMY: (ds, ("op", "n", "-", "1")),
                                   N1Y: (e1, "n"), N2Y: (e2, HNN)})
    assert neww == wn
    ib = pf.add("ifbid", [wc], imp(K1, f"{IF(RW(wy))} = {IF(RW(wn))}"))
    fv = pf.add("fvmptd", [pf.add("eqidd", [], imp(ctx, f"{G} = {G}")), ib,
                           pf.nn0(ctx, PN), pf.a1i(ctx, pf.add(
                               "ifex", [pf.add("1ex", [], "1 e. _V"),
                                        pf.add("c0ex", [], "0 e. _V")],
                               f"{IF(RW(wn))} e. _V"))],
                imp(ctx, f"( {G} ` {Pn} ) = {IF(RW(wn))}"))
    e = pf.add("eqeq1d", [fv], imp(ctx, f"( ( {G} ` {Pn} ) = 1 <-> "
                                        f"{IF(RW(wn))} = 1 )"))
    e = pf.add("bitrd", [e, pf.a1i(ctx, pf.lem("prsynif10", ph=RW(wn)))],
               imp(ctx, f"( ( {G} ` {Pn} ) = 1 <-> {RW(wn)} )"))
    wk = walk(pf, ctx, leaves_d(k))
    Cn = RW(corig(k))
    assert Cn == norm(" ".join("n" if t == "D" else t
                               for t in RWS(CASES[k]).split()))
    q = pf.add("bitrd", [e, wk], imp(ctx, f"( ( {G} ` {Pn} ) = 1 <-> "
                                         f"{Cn} )"))
    concl = imp(ctx, f"( ( {G} ` {Pn} ) = 1 <-> {Cn} )")
    T(f"drvnchkc{k}", f"Lemma for ~ drvnchkpr :  at the pair of a positive "
      "integer ` n ` and the history of the characteristic function ` F ` "
      f"of ` Drvn ` , the test ~ drvnchkp{k} is ` 1 ` exactly when case "
      f"{k} of ~ drvnirec (the {WHAT[k]} rule) holds.", concl,
      done(pf, ctx, q, concl), hyps=[FH], dv=CKDV)


for _k in range(8):
    thm_pk(_k)
for _k in range(8):
    thm_ck(_k)


# ---------------------------------------------------------------------------
# Assembly by course-of-values recursion.
# ---------------------------------------------------------------------------
for _k in range(8):
    g.MAC[f"@G{_k}"] = norm(GK(_k))
    g.FNS[norm(GK(_k))] = f"drvnchkp{_k}"

GROUPS = [[0, 1, 2], [3, 4], [5, 6, 7]]


def disj_of(f):
    return ("or", [("or", [f(k) for k in grp]) for grp in GROUPS])


def BWof(P):
    """The condition of the recursion at the argument ` P ` (a tree)."""
    return ("and", [("rel", "<", "0", ("fv", "NC1st", P)),
                    disj_of(lambda k: ("rel", "=", ("fv", f"@G{k}", P),
                                       "1"))])


def thm_cov():
    pf = Pf(hyps=[FH])
    ph = "F : NN0 --> NN0"
    fs_ = pf.add("drvnchkf", ["f"], ph)
    i = pf.add("id", [], imp(ph, ph))
    pf.put(ph, ph, i)
    Bw, Cw = BWof("p"), BWof(PN)
    B, C = IF(RW(Bw)), IF(RW(Cw))
    gq = primw(pf, ph, "p", Bw)
    # substitution
    PNH = f"p = {R(PN)}"
    S0 = f"( {PNH} /\\ ( {ph} /\\ n e. NN0 ) )"
    e0 = pf.add("simpl", [], imp(S0, PNH))
    wc, new = wcongw(pf, S0, Bw, {"p": (e0, PN)})
    assert new == Cw
    s = pf.add("ifbid", [wc], imp(S0, f"{B} = {C}"))
    # the recursion equation
    E0 = f"( {ph} /\\ n e. NN0 )"
    pf.put(E0, ph, pf.add("simpl", [], imp(E0, ph)))
    pf.put(E0, "n e. NN0", pf.add("simpr", [], imp(E0, "n e. NN0")))
    v1, _ = g.fvmap(pf, E0, FD, "x", FDB, "n", Fn="F", hyp="f")
    ab = pf.add("jca", [pf.nn0(E0, "n"), pf.nn0(E0, HNN)],
                imp(E0, f"( n e. NN0 /\\ {R(HNN)} e. NN0 )"))
    a = pf.use(E0, "nc1stpair", [ab], A="n", B=R(HNN))
    b = pf.add("breq2d", [a], imp(E0, f"( 0 < ( NC1st ` {R(PN)} ) <-> "
                                      "0 < n )"))
    DP = RW(Cw[1][1])
    c = pf.add("anbi1d", [b], imp(E0, f"( {RW(Cw)} <-> ( 0 < n /\\ {DP} ) )"))
    nn = pf.a1i(E0, pf.lem("elnnnn0b", N="n"))
    ib = pf.add("ibar", [], imp("n e. NN0", "( 0 < n <-> ( n e. NN0 /\\ "
                                            "0 < n ) )"))
    ib = pf.add("syl", [pf.need(E0, "n e. NN0"), ib],
                imp(E0, "( 0 < n <-> ( n e. NN0 /\\ 0 < n ) )"))
    d = pf.add("bitr4d", [nn, ib], imp(E0, "( n e. NN <-> 0 < n )"))
    d = pf.add("anbi1d", [d], imp(E0, f"( ( n e. NN /\\ {DP} ) <-> "
                                      f"( 0 < n /\\ {DP} ) )"))
    # ( ( n e. NN /\ DP ) <-> n e. Drvn ) from the cases and ~ drvnirec
    setup_k0(pf)
    Pn = R(PN)
    cs = [pf.add(f"drvnchkc{k}", ["f"],
                 imp(K0, f"( {R(('fv', f'@G{k}', PN))} = 1 <-> "
                         f"{RW(corig(k))} )")) for k in range(8)]
    tops = []
    for grp in GROUPS:
        lab = "3orbi123d" if len(grp) == 3 else "orbi12d"
        L = RW(("or", [("rel", "=", ("fv", f"@G{k}", PN), "1")
                       for k in grp]))
        Rr = RW(("or", [corig(k) for k in grp]))
        tops.append(pf.add(lab, [cs[k] for k in grp],
                           imp(K0, f"( {L} <-> {Rr} )")))
    DN = RW(disj_of(corig))
    top = pf.add("3orbi123d", tops, imp(K0, f"( {DP} <-> {DN} )"))
    rec = pf.lem("drvnirec", D="n")
    assert pf.F[rec] == imp(K0, f"( n e. Drvn <-> {DN} )"), pf.F[rec]
    x = pf.add("bitr4d", [top, rec], imp(K0, f"( {DP} <-> n e. Drvn )"))
    y = pf.add("pm5.32i", [x], f"( ( {K0} /\\ {DP} ) <-> ( {K0} /\\ "
               "n e. Drvn ) )")
    z = pf.add("pm4.71ri", [pf.lem("drvnnn", D="n")],
               f"( n e. Drvn <-> ( {K0} /\\ n e. Drvn ) )")
    w = pf.add("bitr4i", [y, z], f"( ( {K0} /\\ {DP} ) <-> n e. Drvn )")
    w = pf.a1i(E0, w)
    ch = bichain(pf, E0, [c, d, w])
    ifb = pf.add("ifbid", [ch], imp(E0, f"{C} = {IF('n e. Drvn')}"))
    e = pf.trans(E0, [v1, ifb])
    r = pf.add("primreccov2", [i, gq, s, e], imp(ph, "F e. PrimRec"))
    qd = pf.add("ax-mp", [fs_, r], "F e. PrimRec")
    T("drvnchkcov", "Lemma for ~ drvnchkpr :  the characteristic function "
      "` F ` of ` Drvn ` is primitive recursive, by course-of-values "
      "recursion ~ primreccov2 :  at ` n ` its value is ` 1 ` exactly when "
      "` n ` is positive and one of the tests ~ drvnchkp0 to ~ drvnchkp7 "
      "is ` 1 ` at the pair of ` n ` and the history, which by "
      "~ drvnchkc0 to ~ drvnchkc7 and ~ drvnirec happens exactly when "
      "` n ` is a code of a derivation.", "F e. PrimRec",
      done(pf, "", qd, "F e. PrimRec"), hyps=[FH],
      dv=["$d c e l n p q u v w y z $.", "$d n p u v y F $.", "$d n x $."])


thm_cov()


def thm_pr():
    pf = Pf()
    e = pf.add("eqid", [], f"{FD} = {FD}")
    q = pf.add("drvnchkcov", [e], f"{FD} e. PrimRec")
    T("drvnchkpr", "The characteristic function of the set ` Drvn ` of codes "
      "of derivations is primitive recursive:  the checker of derivations "
      "of Goedel's first incompleteness theorem.  Foundation proves the "
      "analogous fact (the derivability relation is Delta-1 definable) in "
      "Foundation/FirstOrder/Incompleteness/First.lean.",
      f"{FD} e. PrimRec", done(pf, "", q, f"{FD} e. PrimRec"),
      dv=["$d c e l n p q u v w x y z $."])


thm_pr()
K1S = "E. c e. PrimRec A. d e. NN0 ( c ` d ) = if ( d e. Drvn , 1 , 0 )"


def thm_k1():
    pf = Pf()
    X = "d e. NN0"
    pf.put(X, X, pf.add("id", [], imp(X, X)))
    v, _ = g.fvmap(pf, X, FD, "x", FDB, "d")
    body = f"( {FD} ` d ) = if ( d e. Drvn , 1 , 0 )"
    rg = pf.add("rgen", [v], f"A. d e. NN0 {body}")
    Y = f"c = {FD}"
    h = pf.add("fveq1", [], imp(Y, f"( c ` d ) = ( {FD} ` d )"))
    h = pf.add("eqeq1d", [h], imp(Y, "( ( c ` d ) = if ( d e. Drvn , 1 , 0 )"
                                     f" <-> {body} )"))
    h = pf.add("ralbidv", [h], imp(Y, "( A. d e. NN0 ( c ` d ) = if ( d e. "
                                      f"Drvn , 1 , 0 ) <-> A. d e. NN0 "
                                      f"{body} )"))
    r = pf.add("rspcev", [h], f"( ( {FD} e. PrimRec /\\ A. d e. NN0 {body} )"
               f" -> {K1S} )")
    q = pf.add("mp2an", [pf.lem("drvnchkpr"), rg, r], K1S)
    T("drvnchk", "The checker of derivations:  there is a primitive "
      "recursive function deciding whether a number is the code of a "
      "derivation, namely ~ drvnchkpr .  This is the hypothesis on "
      "derivations of ~ prvncece and ~ prvncefirst .", K1S,
      done(pf, "", q, K1S), dv=["$d c d x $."])


thm_k1()


# ---------------------------------------------------------------------------
# Goedel's first incompleteness theorem.
# ---------------------------------------------------------------------------
def _first_parts():
    ant, goal = split_imp(stmt("prvncefirst"))
    ht, ks, hh = g._top(ant, ("/\\",))[1]
    k1, k2, k3 = g._top(ks, ("/\\",))[1]
    h2, h3 = g._top(hh, ("/\\",))[1]
    return dict(HT=ht, KS=ks, HH=hh, K1=k1, K2=k2, K3=k3, H2=h2, H3=h3,
                GOAL=goal)


FP = _first_parts()


def thm_godel1():
    pf = Pf()
    HT, K3, GOAL = FP["HT"], FP["K3"], FP["GOAL"]
    C0 = f"( {HT} /\\ {K3} )"
    ht = pf.add("simpl", [], imp(C0, HT))
    k3 = pf.add("simpr", [], imp(C0, K3))
    k1 = pf.lem("drvnchk")
    assert pf.F[k1] == FP["K1"]
    k1 = pf.a1i(C0, k1)
    # K2 from ~ prsynfnegex at level 0
    A0 = "A. p e. ( SForm ` n ) ( f ` p ) = ( FNeg ` p )"
    A1 = "A. p e. ( SForm ` 0 ) ( f ` p ) = ( FNeg ` p )"
    X = "n = 0"
    s = pf.add("fveq2", [], imp(X, "( SForm ` n ) = ( SForm ` 0 )"))
    s = pf.add("raleqdv", [s], imp(X, f"( {A0} <-> {A1} )"))
    s = pf.add("rspcv", [s], f"( 0 e. NN0 -> ( A. n e. NN0 {A0} -> {A1} ) )")
    s = pf.add("ax-mp", [pf.lem("0nn0"), s], f"( A. n e. NN0 {A0} -> {A1} )")
    s = pf.add("reximi", [s], f"( E. f e. PrimRec A. n e. NN0 {A0} -> "
               f"E. f e. PrimRec {A1} )")
    s = pf.add("ax-mp", [pf.lem("prsynfnegex"), s], f"E. f e. PrimRec {A1}")
    Y = "f = h"
    r = pf.add("fveq1", [], imp(Y, "( f ` p ) = ( h ` p )"))
    r = pf.add("eqeq1d", [r], imp(Y, "( ( f ` p ) = ( FNeg ` p ) <-> "
                                     "( h ` p ) = ( FNeg ` p ) )"))
    A1h = A1.replace("( f ` p )", "( h ` p )")
    r = pf.add("ralbidv", [r], imp(Y, f"( {A1} <-> {A1h} )"))
    r = pf.add("cbvrexvw", [r], f"( E. f e. PrimRec {A1} <-> "
               f"E. h e. PrimRec {A1h} )")
    k2 = pf.add("mpbi", [s, r], f"E. h e. PrimRec {A1h}")
    assert pf.F[k2] == FP["K2"], (pf.F[k2], FP["K2"])
    k2 = pf.a1i(C0, k2)
    ks = pf.add("3jca", [k1, k2, k3], imp(C0, FP["KS"]))
    # H2 from ~ prsynfdiag , H3 is ~ prsynfsent
    D = pf.lem("prsynfdiag")
    Db = " ".join(pf.F[D].split()[4:])
    Dh = Db.replace("( g ` n )", "( h ` n )")
    Y = "g = h"
    r = pf.add("fveq1", [], imp(Y, "( g ` n ) = ( h ` n )"))
    rhs = "( FNeg ` ( 0 ( FSubst ` n ) ( Numn ` n ) ) )"
    r = pf.add("eqeq1d", [r], imp(Y, f"( ( g ` n ) = {rhs} <-> "
                                     f"( h ` n ) = {rhs} )"))
    r = pf.add("ralbidv", [r], imp(Y, f"( {Db} <-> {Dh} )"))
    r = pf.add("cbvrexvw", [r], f"( E. g e. PrimRec {Db} <-> "
               f"E. h e. PrimRec {Dh} )")
    h2 = pf.add("mpbi", [D, r], f"E. h e. PrimRec {Dh}")
    assert pf.F[h2] == FP["H2"], (pf.F[h2], FP["H2"])
    h3 = pf.lem("prsynfsent")
    assert pf.F[h3] == FP["H3"]
    hh = pf.a1i(C0, pf.add("pm3.2i", [h2, h3], FP["HH"]))
    j = pf.add("3jca", [ht, ks, hh], imp(C0, f"( {HT} /\\ {FP['KS']} /\\ "
                                             f"{FP['HH']} )"))
    q = pf.add("syl", [j, pf.lem("prvncefirst", T="T")], imp(C0, GOAL))
    concl = imp(C0, GOAL)
    vs = ["a", "c", "d", "f", "g", "h", "n", "p", "t"]
    T("godel1", "Goedel's first incompleteness theorem:  a theory ` T ` "
      "(a set of codes of formulas) that contains the axioms ` R0n ` of "
      "Cobham's theory R0, is Sigma-1 sound for the standard model "
      "and is decidable (has a primitive recursive characteristic "
      "function) is incomplete:  some sentence ` g ` is neither provable "
      "nor refutable in ` T ` .  This is ~ prvncefirst with all auxiliary "
      "hypotheses discharged:  the derivation checker ~ drvnchk , negation "
      "~ prsynfnegex , the diagonal function ~ prsynfdiag and the sentence "
      "test ~ prsynfsent .  The Lean theorem assumes a Delta-1 definable "
      "theory, R0 weaker than ` T ` (rather than contained in it) and "
      "soundness on Sigma-1 sentences.", concl, done(pf, C0, q, concl),
      dv=["$d " + " ".join(vs) + " $."] + [f"$d {v} T $." for v in vs],
      lean="incomplete")


thm_godel1()


def thm_godel1r0():
    pf = Pf()
    sub = {"T": "R0n"}
    HT = g.inst("godel1", sub)
    ant, goal = split_imp(HT)
    ht, k3 = g._top(ant, ("/\\",))[1]
    a1 = pf.lem("ssid", A="R0n")
    a2 = pf.lem("rznss")
    snd = g._top(ht, ("/\\",))[1][2]
    body = snd.split(" ", 2)[2]          # after ` A. a `
    s = pf.lem("rznmsnd", A="a")
    pre = split_imp(body)[0]
    pre1 = g._top(pre, ("/\\",))[1][0]
    s = pf.add("adantl", [s], imp(f"( {pre1} /\\ R0n |-n a )",
                                  "( CCfld |`s NN0 ) |=n a"))
    s = pf.add("ax-gen", [s], snd)
    h = pf.add("3pm3.2i", [a1, a2, s], ht)
    l = pf.lem("godel1", T="R0n")
    q = pf.add("mpan", [h, l], imp(k3, goal))
    concl = imp(k3, goal)
    T("godel1r0", "Goedel's first incompleteness theorem for Robinson's "
      "arithmetic R0:  if the set ` R0n ` of its axioms has a primitive "
      "recursive characteristic function, then R0 is incomplete.  R0 is "
      "sound for the standard model by ~ rznmsnd , so this is ~ godel1 "
      "with ` T = R0n ` .", concl, done(pf, k3, q, concl),
      dv=["$d a c d f g h n p t $."])


thm_godel1r0()

# Added by the coordinator:  the R0 corollary with its hypothesis discharged.
_DEC = ("E. t e. PrimRec A. p e. NN0 ( t ` p ) = if ( p e. R0n , 1 , 0 )")
_INC = "E. g e. Sentn ( -. R0n |-n g /\\ -. R0n |-n ( FNeg ` g ) )"
ALL.append(dict(
    label="godel1rz", lean=None,
    module="Foundation.FirstOrder.Incompleteness.First",
    text=("Goedel's first incompleteness theorem for Cobham's theory R0:  "
          "some sentence is neither provable nor refutable from the axioms "
          "` R0n ` .  This is ~ godel1r0 with the decidability of the "
          "axiom set, ~ rzndecex , discharged."),
    hyps=[], concl="|- " + _INC,
    dvlines=["$d g p t $."],
    steps=[
        ("dec", "rzndecex", "", "|- " + _DEC),
        ("imp", "godel1r0", "", "|- ( " + _DEC + " -> " + _INC + " )"),
        ("fin", "ax-mp", "dec imp"),
    ],
))
