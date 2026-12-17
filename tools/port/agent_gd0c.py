"""Completeness of Cobham's theory ` R0n ` for bounded formulas:  for every
bounded formula ` A ` (of any level) without free variables and every
assignment ` e ` of natural numbers to its bound variables, if the standard
model satisfies ` A ` under ` e ` then ` R0n ` proves the numeral instance
of ` A ` , and otherwise ` R0n ` refutes it.  This is the core of Sigma-1
completeness in the Foundation library for Lean.  Proved by the rule
induction ~ delta0nind2 , with one lemma for each rule; the bounded
quantifiers use the bounded quantifier rule ~ rznsbql of ` R0n ` and the
Leibniz rule ~ prvnlerwp ."""
import re

import agent_gs1p as S1
import agent_ghi as GH
from agent_glk import Pf
from agent_gr0p import LEM, split_top, conj, chain, eq
from agent_gr0p import split_eq as R_split_eq
from agent_gs1p import C, W, M, D, BV, emap, stdmap, gr, rw, val, lift_

AUTHOR = "opus"

S0 = "( SForm ` 0 )"
S0T = "( STerm ` 0 )"
SETV = ["a", "b", "e", "f", "g", "i", "j", "m", "n", "p", "q", "t", "x",
        "y"]
NE = "( Numn o. E )"
FV0 = "( FVar ` 0 )"

ALL = []


def ne_(e):
    return f"( Numn o. {e} )"


def SAT(b, a, f):
    return f"{b} ( ( Satn ` {W} ) ` {a} ) {f}"


def INST(a, e):
    return f"( ( FRewn ` {a} ) ` {ne_(e)} )"


def TP(a, e, g):
    return f"( {SAT(e, a, g)} -> R0n |-n {INST(a, e)} )"


def FP(a, e, g):
    return f"( -. {SAT(e, a, g)} -> R0n |-n ( FNeg ` {INST(a, e)} ) )"


def DB(a, e="e", g="g"):
    return f"( {TP(a, e, g)} /\\ {FP(a, e, g)} )"


def ALLD(a, e="e", g="g"):
    return f"A. {e} e. {M} A. {g} e. {M} {DB(a, e, g)}"


def DD(a):
    return f"( ( FSh ` {a} ) = {a} -> {ALLD(a)} )"


RD = f"{{ <. m , f >. | {DD('f')} }}"
G = f"( {RD} i^i Delta0n )"


def QAL(a, p):
    return f"( A.n ` ( ( {BV} -.<n ( TBSh ` {a} ) ) \\/n {p} ) )"


def QEX(a, p):
    return f"( E.n ` ( ( {BV} <n ( TBSh ` {a} ) ) /\\n {p} ) )"


# Parsing and substitution of equals, for instantiating quantifiers.

class PE(Exception):
    pass


NOCL = {")", "`", "-.", "A.", "E.", "->", "<->", "/\\", "\\/", "e.", "=",
        "o.", "|", ","}
CONN = {"->": "imbi12d", "/\\": "anbi12d", "\\/": "orbi12d",
        "<->": "bibi12d"}
SPECIAL = {"=": "eqeq12d", "e.": "eleq12d", "C_": "sseq12d",
           "=/=": "neeq12d"}


def pcl(t, i):
    x = t[i]
    if x == "(":
        j, a = pcl(t, i + 1)
        if t[j] == "`":
            k, b = pcl(t, j + 1)
            if t[k] != ")":
                raise PE()
            return k + 1, ("fv", a, b)
        if t[j] == "o.":
            k, b = pcl(t, j + 1)
            if t[k] != ")":
                raise PE()
            return k + 1, ("co", a, b)
        k, o = pcl(t, j)
        l, b = pcl(t, k)
        if t[l] != ")":
            raise PE()
        return l + 1, ("ov", a, o, b)
    if x == "{":
        e = GH.close(t, i, "{", "}")
        return e + 1, ("raw", " ".join(t[i:e + 1]))
    if x in NOCL:
        raise PE()
    return i + 1, ("atom", x)


def pwf(t, i):
    x = t[i]
    if x == "-.":
        j, a = pwf(t, i + 1)
        return j, ("not", a)
    if x in ("A.", "E.") and t[i + 2] == "e.":
        j, dom = pcl(t, i + 3)
        k, body = pwf(t, j)
        return k, ("ral" if x == "A." else "rex", t[i + 1], dom, body)
    if x == "(":
        try:
            j, a = pwf(t, i + 1)
            op = t[j]
            if op in CONN:
                k, b = pwf(t, j + 1)
                if op == "/\\" and t[k] == "/\\":
                    l, c = pwf(t, k + 1)
                    if t[l] == ")":
                        return l + 1, ("an3", a, b, c)
                if t[k] == ")":
                    return k + 1, (op, a, b)
        except (PE, IndexError):
            pass
    j, a = pcl(t, i)
    r = t[j]
    if r in SPECIAL:
        k, b = pcl(t, j + 1)
        return k, (r, a, b)
    k, rel = pcl(t, j)
    l, b = pcl(t, k)
    return l, ("br", a, rel, b)


def pw(s):
    t = s.split()
    j, n = pwf(t, 0)
    assert j == len(t), s
    return n


WFFK = {"not", "ral", "rex", "an3", "br"} | set(CONN) | set(SPECIAL)


def rd(n):
    k = n[0]
    if k in ("atom", "raw"):
        return n[1]
    if k == "fv":
        return f"( {rd(n[1])} ` {rd(n[2])} )"
    if k == "co":
        return f"( {rd(n[1])} o. {rd(n[2])} )"
    if k == "ov":
        return f"( {rd(n[1])} {rd(n[2])} {rd(n[3])} )"
    if k == "not":
        return f"-. {rd(n[1])}"
    if k in ("ral", "rex"):
        q = "A." if k == "ral" else "E."
        return f"{q} {n[1]} e. {rd(n[2])} {rd(n[3])}"
    if k == "an3":
        return f"( {rd(n[1])} /\\ {rd(n[2])} /\\ {rd(n[3])} )"
    if k in CONN:
        return f"( {rd(n[1])} {k} {rd(n[2])} )"
    if k in SPECIAL:
        return f"{rd(n[1])} {k} {rd(n[2])}"
    return f"{rd(n[1])} {rd(n[2])} {rd(n[3])}"


def cong(P, ph, n, m):
    """Proves ` ( ph -> n = n' ) ` (or ` <-> ` ) where the atoms that are keys
    of ` m ` are replaced by ` m[x] ` , with ` ph ` being ` x = m[x] ` ;
    returns ( n' , step ) , step None if nothing changes."""
    old = rd(n)
    if not set(m) & set(old.split()):
        return n, None
    k = n[0]
    if k == "atom":
        v = m[n[1]]
        return ("raw", v), P.s("id", [], f"|- ( {ph} -> {n[1]} = {v} )")
    if k in ("ral", "rex"):
        assert n[1] not in m
        nd, sd = cong(P, ph, n[2], m)
        nb, sb = cong(P, ph, n[3], m)
        new = (k, n[1], nd, nb)
        stmt = f"|- ( {ph} -> ( {old} <-> {rd(new)} ) )"
        if sb is None:
            sb = P.s("biidd", [], f"|- ( {ph} -> ( {rd(n[3])} <-> "
                     f"{rd(n[3])} ) )")
        if sd is None:
            return new, P.s("ralbidv" if k == "ral" else "rexbidv", [sb],
                            stmt)
        return new, P.s("raleqbidv" if k == "ral" else "rexeqbidv",
                        [sd, sb], stmt)
    kids = list(n[1:])
    res = [cong(P, ph, x, m) for x in kids]
    new = (k,) + tuple(r[0] for r in res)
    wff = k in WFFK
    stmt = (f"|- ( {ph} -> ( {old} <-> {rd(new)} ) )" if wff
            else f"|- ( {ph} -> {old} = {rd(new)} )")

    def fill(x, r):
        if r[1] is not None:
            return r[1]
        if x[0] in WFFK:
            return P.s("biidd", [], f"|- ( {ph} -> ( {rd(x)} <-> "
                       f"{rd(x)} ) )")
        return P.s("eqidd", [], f"|- ( {ph} -> {rd(x)} = {rd(x)} )")

    ch = [r[1] is not None for r in res]
    if k == "not":
        return new, P.s("notbid", [res[0][1]], stmt)
    if k == "fv":
        if ch == [False, True]:
            return new, P.s("fveq2d", [res[1][1]], stmt)
        if ch == [True, False]:
            return new, P.s("fveq1d", [res[0][1]], stmt)
        return new, P.s("fveq12d", [res[0][1], res[1][1]], stmt)
    if k == "co":
        if ch == [False, True]:
            return new, P.s("coeq2d", [res[1][1]], stmt)
        if ch == [True, False]:
            return new, P.s("coeq1d", [res[0][1]], stmt)
        return new, P.s("coeq12d", [res[0][1], res[1][1]], stmt)
    if k in ("ov", "br"):
        a, o, b = kids
        if not ch[1]:
            ref = "oveq12d" if k == "ov" else "breq12d"
            return new, P.s(ref, [fill(a, res[0]), fill(b, res[2])], stmt)
        if k == "ov":
            return new, P.s("oveq123d", [fill(o, res[1]), fill(a, res[0]),
                                         fill(b, res[2])], stmt)
        return new, P.s("breq123d", [fill(a, res[0]), fill(o, res[1]),
                                     fill(b, res[2])], stmt)
    if k == "an3":
        return new, P.s("3anbi123d", [fill(x, r) for x, r in
                                      zip(kids, res)], stmt)
    ref = CONN.get(k) or SPECIAL[k]
    return new, P.s(ref, [fill(x, r) for x, r in zip(kids, res)], stmt)


def subeq(P, text, var, v):
    """Proves ` ( var = v -> ( text <-> text' ) ) ` ; returns ( text' ,
    step )."""
    n, s = cong(P, f"{var} = {v}", pw(text), {var: v})
    return rd(n), s


def spec2(c, fact, v1, v2):
    """Instantiates ` A. x e. X A. y e. Y body ` at ` v1 ` , ` v2 ` ."""
    n = pw(fact)
    assert n[0] == "ral" and n[3][0] == "ral"
    x, X, y, Y = n[1], rd(n[2]), n[3][1], rd(n[3][2])
    body = rd(n[3][3])
    ch, s1 = subeq(c.P, body, x, v1)
    ps, s2 = subeq(c.P, ch, y, v2)
    if s1 is None:
        s1 = c.P.s("biidd", [], f"|- ( {x} = {v1} -> ( {body} <-> {ch} ) )")
    if s2 is None:
        s2 = c.P.s("biidd", [], f"|- ( {y} = {v2} -> ( {ch} <-> {ps} ) )")
    mem = f"( {v1} e. {X} /\\ {v2} e. {Y} )"
    st = c.P.s("rspc2v", [s1, s2], f"|- ( {mem} -> ( {fact} -> {ps} ) )")
    c.need(mem)
    c.add("sylc", [mem, fact, st], ps)
    return ps


def spec1(c, fact, v):
    """Instantiates ` A. x e. X body ` at ` v ` ."""
    n = pw(fact)
    assert n[0] == "ral"
    x, X, body = n[1], rd(n[2]), rd(n[3])
    ps, s1 = subeq(c.P, body, x, v)
    st = c.P.s("rspcv", [s1], f"|- ( {v} e. {X} -> ( {fact} -> {ps} ) )")
    c.need(f"{v} e. {X}")
    c.add("sylc", [f"{v} e. {X}", fact, st], ps)
    return ps


# Packing.

def dvs(t):
    words = set(t["concl"].split())
    used = set(words)
    for st in t["steps"]:
        used.update(st[3].split())
    bv = [v for v in SETV if v in used]
    cv = sorted(v for v in words if re.fullmatch(r"[A-Z]", v))
    out = []
    if len(bv) > 1:
        out.append("$d " + " ".join(bv) + " $.")
    for b in bv:
        for v in cv:
            out.append(f"$d {b} {v} $.")
    return out


def thm(label, text, concl, steps):
    t = dict(label=label, lean=None, module=None, text=text, hyps=[],
             concl=concl, steps=steps)
    t["dvlines"] = dvs(t)
    ALL.append(t)
    LEM[label] = concl[3:]
    return t


def start(parts):
    P = Pf()
    H = conj(parts)
    c = C(P, H, parts=parts)
    for p in parts:
        c.splitall(p)
    return P, H, c


def ex(c, sub, goal):
    """From the sub context ` sub ` of ` c ` , the implication in ` c ` ."""
    extra = sub.s[len(c.s) + 6:-2]
    rhs = f"( {extra} -> {goal} )"
    n = c.P.s("ex", [sub.get(goal)], f"|- ( {c.s} -> {rhs} )")
    c.facts[rhs] = n
    return rhs


def rr(c, body, v, dom):
    rhs = f"A. {v} e. {dom} {body}"
    p = c.parent
    n = c.P.s("ralrimiva", [c.get(body)], f"|- ( {p.s} -> {rhs} )")
    p.facts[rhs] = n
    return rhs


def numf(c, e):
    """Facts on the numeral substitution of ` e : NN0 --> NN0 ` ."""
    c.th("rznsnumf", E=e)
    c.th("rznsmap", S=ne_(e), L="0")


def stmap(c, s):
    """From ` s : NN0 --> ( STerm `` 0 ) ` , its membership in
    ` ( ( STerm `` 0 ) ^m NN0 ) ` ."""
    c.cl("nn0ex", "NN0 e. _V")
    c.cl("fvex", f"{S0T} e. _V")
    bi = c.th("elmapg", A=S0T, B="NN0", C=s, V="_V", W="_V")
    r = f"{s} e. ( {S0T} ^m NN0 )"
    c.add("mpbird", [f"{s} : NN0 --> {S0T}", bi], r)
    return r


def consf(c, u, s):
    """` ( u Consn s ) : NN0 --> ( STerm `` 0 ) ` ."""
    r = f"( {u} Consn {s} ) : NN0 --> {S0T}"
    if c.has(r):
        return r
    stmap(c, s)
    c.th("consncl", A=u, X=S0T, B=s)
    c.th("elmapi", A=f"( {u} Consn {s} )", B=S0T, C="NN0")
    return r


# 1. The numeral substitution of an extended assignment.

def numcons():
    parts = ["A e. NN0", "E : NN0 --> NN0"]
    P, H, c = start(parts)
    emap(c, "E")
    AE = "( A Consn E )"
    c.th("consncl", A="A", X="NN0", B="E")
    c.th("elmapi", A=AE, B="NN0", C="NN0")
    c.cl("numnf", "Numn : NN0 --> NN0")
    Fc = f"( Numn o. {AE} )"
    c.app("fco", ["Numn : NN0 --> NN0", f"{AE} : NN0 --> NN0"],
          f"{Fc} : NN0 --> NN0")
    c.app("ffn", [f"{Fc} : NN0 --> NN0"], f"{Fc} Fn NN0")
    c.app("fco", ["Numn : NN0 --> NN0", "E : NN0 --> NN0"],
          f"{NE} : NN0 --> NN0")
    emap(c, NE)
    c.th("numnnn0", N="A")
    e1 = eq(f"( {Fc} ` 0 )", f"( Numn ` ( {AE} ` 0 ) )")
    c.cl("0nn0", "0 e. NN0")
    c.app("fvco3", [f"{AE} : NN0 --> NN0", "0 e. NN0"], e1)
    e2 = c.th("consn0", A="A", B="E", V="NN0", W=M)
    f2 = eq(f"( Numn ` ( {AE} ` 0 ) )", "( Numn ` A )")
    c.add("fveq2d", [e2], f2)
    z = chain(c, e1, f2)
    cj = c.sub("j e. NN0")
    cj.th("peano2nn0", N="j")
    j1 = "( j + 1 )"
    g1 = eq(f"( {Fc} ` {j1} )", f"( Numn ` ( {AE} ` {j1} ) )")
    cj.app("fvco3", [f"{AE} : NN0 --> NN0", f"{j1} e. NN0"], g1)
    g2 = cj.th("consnp1", A="A", B="E", K="j", V="NN0", W=M)
    h2 = eq(f"( Numn ` ( {AE} ` {j1} ) )", "( Numn ` ( E ` j ) )")
    cj.add("fveq2d", [g2], h2)
    g3 = eq(f"( {NE} ` j )", "( Numn ` ( E ` j ) )")
    cj.app("fvco3", ["E : NN0 --> NN0", "j e. NN0"], g3)
    body = eq(f"( {Fc} ` {j1} )", f"( {NE} ` j )")
    cj.add("eqtr4d", [chain(cj, g1, h2), g3], body)
    al = rr(cj, body, "j", "NN0")
    goal = c.th("frewnxconsneq", F=Fc, A="( Numn ` A )", B=NE, V="NN0",
                W=M, i="j")
    return thm(
        "rzndnumcons",
        "The numeral substitution of an assignment extended by ` A ` in "
        "front is the numeral substitution of the assignment extended by "
        "the numeral of ` A ` , by ~ frewnxconsneq .",
        f"|- ( {H} -> {goal} )", P.steps)


def consne():
    parts = ["( A e. V /\\ C e. V /\\ S e. W )", "( J e. NN0 /\\ J =/= 0 )"]
    P, H, c = start(parts)
    bi = P.s("elnnne0", [], "|- ( J e. NN <-> ( J e. NN0 /\\ J =/= 0 ) )")
    c.add("sylibr", ["( J e. NN0 /\\ J =/= 0 )", bi], "J e. NN")
    c.app("nnm1nn0", ["J e. NN"], "( J - 1 ) e. NN0")
    c.add("nn0cnd", ["J e. NN0"], "J e. CC")
    e0 = c.th("npcan1", A="J")
    outs = []
    for x in ("A", "C"):
        e1 = c.th("consnp1", A=x, B="S", K="( J - 1 )", V="V", W="W")
        f = eq(f"( ( {x} Consn S ) ` ( ( J - 1 ) + 1 ) )",
               f"( ( {x} Consn S ) ` J )")
        c.add("fveq2d", [e0], f)
        r = eq(f"( ( {x} Consn S ) ` J )", "( S ` ( J - 1 ) )")
        c.add("eqtr3d", [f, e1], r)
        outs.append(r)
    goal = eq("( ( A Consn S ) ` J )", "( ( C Consn S ) ` J )")
    c.add("eqtr4d", outs, goal)
    return thm(
        "rzndconsne",
        "Two sequences extended in front agree at every positive index, "
        "by ~ consnp1 .",
        f"|- ( {H} -> {goal} )", P.steps)


ATOMS = {"=n": ("eq", "fsheq", "fceqeq", "delta0neq"),
         "=/=n": ("ne", "fshne", "fcneeq", "delta0nne"),
         "<n": ("lt", "fshlt", "fclteq", "delta0nlt"),
         "-.<n": ("nlt", "fshnlt", "fcnlteq", "delta0nnlt")}


def gen(P, H, c, A, body, rename=True):
    """The case lemma frame:  ` body ` proves ` DB ( A , a , b ) ` in a
    context with ` ( FSh `` A ) = A ` and ` a , b e. ( NN0 ^m NN0 ) ` ;
    returns the conclusion ` ( H -> DD ( A ) ) ` with its steps."""
    c1 = c.sub(f"( FSh ` {A} ) = {A}") if H else c
    c2 = c1.sub(f"( a e. {M} /\\ b e. {M} )")
    c2.splitall(f"( a e. {M} /\\ b e. {M} )")
    c2.th("elmapi", A="a", B="NN0", C="NN0")
    goal = body(c1, c2)
    assert goal == DB(A, "a", "b"), goal
    ab = ALLD(A, "a", "b")
    s = P.s("ralrimivva", [c2.get(goal)], f"|- ( {c1.s} -> {ab} )")
    _, h1 = subeq(P, DB(A, "a", "b"), "a", "e")
    _, h2 = subeq(P, DB(A, "e", "b"), "b", "g")
    cb = P.s("cbvral2vw", [h1, h2], f"|- ( {ab} <-> {ALLD(A)} )")
    s2 = P.s("sylib", [s, cb], f"|- ( {c1.s} -> {ALLD(A)} )")
    if not H:
        return f"|- {DD(A)}"
    concl = f"|- ( {H} -> {DD(A)} )"
    P.s("ex", [s2], concl)
    return concl


def atom(op):
    nm, fsh, fceq, _ = ATOMS[op]
    parts = ["A e. ( STerm ` N )", "C e. ( STerm ` N )"]
    P, H, c = start(parts)
    Q = f"( A {op} C )"

    def body(c1, c2):
        for v in ("A", "C"):
            c1.nn0(v)
            c1.th("stermoptshcl", A=v, N="N")
            c1.nn0(f"( TSh ` {v} )")
        e1 = c1.th(fsh, A="A", B="C")
        sh = f"( ( TSh ` A ) {op} ( TSh ` C ) )"
        e2 = eq(sh, Q)
        c1.add("eqtr3d", [e1, eq(f"( FSh ` {Q} )", Q)], e2)
        bi = c1.th(fceq, A="( TSh ` A )", B="( TSh ` C )", C="A", D="C")
        cj = "( ( TSh ` A ) = A /\\ ( TSh ` C ) = C )"
        c1.add("mpbid", [e2, bi], cj)
        c1.splitall(cj)
        tp = c2.th(f"rznsc{nm}", E="a", F="b", A="A", C="C", N="N")
        fp = c2.th(f"rznsr{nm}", E="a", F="b", A="A", C="C", N="N")
        g = f"( {tp} /\\ {fp} )"
        c2.add("jca", [tp, fp], g)
        return g

    concl = gen(P, H, c, Q, body)
    return thm(
        f"rznd{nm}",
        f"Completeness of ` R0n ` for the atomic formula ` ( A {op} C ) ` "
        "without free variables:  for every bound assignment it is proved "
        "if true and refuted if false in the standard model, by ~ "
        f"rznsc{nm} and ~ rznsr{nm} .",
        concl, P.steps)


def const(k):
    A = "T.n" if k == "top" else "F.n"
    fsh = f"( FSh ` {A} ) = {A}"
    P = Pf()
    c = C(P, fsh, parts=[fsh])

    def body(c1, c2):
        numf(c2, "a")
        stdmap(c2, "a", "b")
        I = INST(A, "a")
        e1 = c2.th("frewn" + k, S=ne_("a"))
        c2.cl("rznex", "R0n e. _V")
        prv = c2.th("prvntop", T="R0n", V="_V")
        st = SAT("a", A, "b")
        if k == "top":
            c2.add("breqtrrd", [prv, e1], f"R0n |-n {I}")
            tp = c2.add("a1d", [f"R0n |-n {I}"], TP(A, "a", "b"))
            bi = c2.th("satntopb", W=W, V="_V", B="a", F="b")
            c2.need(f"( a e. {D} /\\ b e. {D} )")
            c2.add("mpbird", [f"( a e. {D} /\\ b e. {D} )", bi], st)
            c2.add("pm2.24d", [st], FP(A, "a", "b"))
        else:
            n = c2.th("satnbotb", W=W, V="_V", B="a", F="b")
            c2.add("pm2.21d", [n], TP(A, "a", "b"))
            f1 = eq(f"( FNeg ` {I} )", "( FNeg ` F.n )")
            c2.add("fveq2d", [e1], f1)
            f2 = c2.th("fnegbot")
            ch = chain(c2, f1, f2)
            g = f"R0n |-n ( FNeg ` {I} )"
            c2.add("breqtrrd", [prv, ch], g)
            c2.add("a1d", [g], FP(A, "a", "b"))
        g = DB(A, "a", "b")
        c2.add("jca", [TP(A, "a", "b"), FP(A, "a", "b")], g)
        return g

    concl = gen(P, None, c, A, body)
    what = "true" if k == "top" else "false"
    how = ("it is proved by ~ prvntop" if k == "top" else
           "its negation ` T.n ` is proved by ~ prvntop")
    return thm(
        f"rznd{k}",
        f"Completeness of ` R0n ` for the constant ` {A} ` :  it is "
        f"{what} in the standard model under every assignment, and {how} .",
        concl, P.steps)


def binc(op):
    con, ncon = ("/\\", "\\/") if op == "/\\n" else ("\\/", "/\\")
    nm = "an" if op == "/\\n" else "or"
    parts = ["( N Delta0n P /\\ " + DD("P") + " )",
             "( N Delta0n Q /\\ " + DD("Q") + " )"]
    P, H, c = start(parts)
    for x in ("P", "Q"):
        c.splitall(c.th("delta0nsf", N="N", A=x))
    A = f"( P {op} Q )"

    def body(c1, c2):
        for x in ("P", "Q"):
            c1.nn0(x)
            c1.th("sformopshcl", A=x, N="N")
            c1.nn0(f"( FSh ` {x} )")
        e1 = c1.th("fsh" + nm, A="P", B="Q")
        sh = f"( ( FSh ` P ) {op} ( FSh ` Q ) )"
        c1.add("eqtr3d", [e1, eq(f"( FSh ` {A} )", A)], eq(sh, A))
        bi = c1.th(f"fc{nm}eq", A="( FSh ` P )", B="( FSh ` Q )", C="P",
                   D="Q")
        cj = "( ( FSh ` P ) = P /\\ ( FSh ` Q ) = Q )"
        c1.add("mpbid", [eq(sh, A), bi], cj)
        c1.splitall(cj)
        for x in ("P", "Q"):
            c1.add("mpd", [f"( FSh ` {x} ) = {x}", DD(x)], ALLD(x))
            c2.splitall(spec2(c2, ALLD(x), "a", "b"))
        numf(c2, "a")
        stdmap(c2, "a", "b")
        Sa = ne_("a")
        I = {}
        for x in ("P", "Q"):
            I[x] = INST(x, "a")
            c2.th("frewncl", A=x, N="N", S=Sa, M="0")
            c2.nn0(I[x])
            c2.th("sfnegcl", A=I[x], N="0")
        IP, IQ = I["P"], I["Q"]
        e = c2.th("frewn" + nm, S=Sa, A="P", B="Q")
        bi = c2.th("satn" + nm + "b", W=W, V="_V", A="P", C="Q", B="a",
                   F="b")
        SA, SP, SQ = (SAT("a", x, "b") for x in (A, "P", "Q"))
        GT = f"R0n |-n {INST(A, 'a')}"
        GF = f"R0n |-n ( FNeg ` {INST(A, 'a')} )"
        nP, nQ = f"( FNeg ` {IP} )", f"( FNeg ` {IQ} )"
        f1 = eq(f"( FNeg ` {INST(A, 'a')} )", f"( FNeg ` ( {IP} {op} {IQ} ) )")
        c2.add("fveq2d", [e], f1)
        f2 = c2.th("fneg" + nm, A=IP, B=IQ)
        nop = "\\/n" if op == "/\\n" else "/\\n"
        ne2 = chain(c2, f1, f2)
        c2.cl("rznex", "R0n e. _V")
        # True case.
        c3 = c2.sub(SA)
        ps = f"( {SP} {con} {SQ} )"
        c3.add("mpbid", [SA, bi], ps)
        pq = f"R0n |-n ( {IP} {op} {IQ} )"
        if op == "/\\n":
            c3.splitall(ps)
            c3.add("mpd", [SP, TP("P", "a", "b")], f"R0n |-n {IP}")
            c3.add("mpd", [SQ, TP("Q", "a", "b")], f"R0n |-n {IQ}")
            c3.th("prvnlani", T="R0n", A=IP, B=IQ)
        else:
            hs = []
            for x, lab in (("P", "eqthnpor1"), ("Q", "eqthnpor2")):
                cx = c3.sub(SAT("a", x, "b"))
                cx.add("mpd", [SAT("a", x, "b"), TP(x, "a", "b")],
                       f"R0n |-n {I[x]}")
                cx.th(lab, T="R0n", V="_V", A=IP, B=IQ)
                hs.append(ex(c3, cx, pq))
            c3.add("jaod", hs, f"( {ps} -> {pq} )")
            c3.add("mpd", [ps, f"( {ps} -> {pq} )"], pq)
        c3.add("breqtrrd", [pq, e], GT)
        ex(c2, c3, GT)
        # False case.
        c3 = c2.sub(f"-. {SA}")
        c3.add("mtbid", [f"-. {SA}", bi], f"-. {ps}")
        npq = f"R0n |-n ( {nP} {nop} {nQ} )"
        if op == "/\\n":
            dm = f"( -. {SP} \\/ -. {SQ} )"
            r = P.s("ianor", [], f"|- ( -. {ps} <-> {dm} )")
            c3.add("sylib", [f"-. {ps}", r], dm)
            hs = []
            for x, lab in (("P", "eqthnpor1"), ("Q", "eqthnpor2")):
                cx = c3.sub(f"-. {SAT('a', x, 'b')}")
                cx.add("mpd", [f"-. {SAT('a', x, 'b')}", FP(x, "a", "b")],
                       f"R0n |-n ( FNeg ` {I[x]} )")
                cx.th(lab, T="R0n", V="_V", A=nP, B=nQ)
                hs.append(ex(c3, cx, npq))
            c3.add("jaod", hs, f"( {dm} -> {npq} )")
            c3.add("mpd", [dm, f"( {dm} -> {npq} )"], npq)
        else:
            dm = f"( -. {SP} /\\ -. {SQ} )"
            r = P.s("ioran", [], f"|- ( -. {ps} <-> {dm} )")
            c3.add("sylib", [f"-. {ps}", r], dm)
            c3.splitall(dm)
            for x in ("P", "Q"):
                c3.add("mpd", [f"-. {SAT('a', x, 'b')}", FP(x, "a", "b")],
                       f"R0n |-n ( FNeg ` {I[x]} )")
            c3.th("prvnlani", T="R0n", A=nP, B=nQ)
        c3.add("breqtrrd", [npq, ne2], GF)
        ex(c2, c3, GF)
        g = DB(A, "a", "b")
        c2.add("jca", [TP(A, "a", "b"), FP(A, "a", "b")], g)
        return g

    concl = gen(P, H, c, A, body)
    word = "conjunction" if op == "/\\n" else "disjunction"
    return thm(
        f"rznd{nm}",
        f"Completeness of ` R0n ` for a {word} of bounded formulas with "
        "the completeness property:  the parts have no free variables "
        f"when the {word} has none, by ~ fc{nm}eq , and the proofs or "
        f"refutations of the parts combine, by ~ prvnlani , ~ eqthnpor1 "
        "and ~ eqthnpor2 .",
        concl, P.steps)


# 2. Bounds without free variables.

XA = rw("A")
TBC = "( TSh ` ( TBSh ` A ) ) = ( TBSh ` A )"


def gnd():
    parts = ["E : NN0 --> NN0", "A e. ( STerm ` N )", TBC]
    P, H, c = start(parts)
    c.th("rznsnumf", E="E")
    X = XA
    c.th("trewncl", A="A", N="N", S=NE, M="0")
    c.th("stermoptshcl", A="A", N="N")
    TA = "( TSh ` A )"
    X2 = rw(TA)
    c.th("trewncl", A=TA, N="N", S=NE, M="0")
    e1 = c.th("trewnxtsh", A="A", N="N", S=NE, M="0")
    e2 = c.th("rznsnumtsh", E="E")
    f = eq(f"( TRewn ` ( TSh o. {NE} ) )", f"( TRewn ` {NE} )")
    c.add("fveq2d", [e2], f)
    f2 = eq(f"( ( TRewn ` ( TSh o. {NE} ) ) ` {TA} )", X2)
    c.add("fveq1d", [f], f2)
    shx = chain(c, e1, f2)
    e3 = c.th("stermoptshtbsh", A="A", N="N")
    e4 = eq(f"( TBSh ` {TA} )", "( TBSh ` A )")
    c.add("eqtr3d", [e3, TBC], e4)
    L = lift_(NE)
    l1 = c.th("trewnxlift", A=TA, N="N", S=NE, M="0")
    l2 = c.th("trewnxlift", A="A", N="N", S=NE, M="0")
    f3 = eq(f"( ( TRewn ` {L} ) ` ( TBSh ` {TA} ) )",
            f"( ( TRewn ` {L} ) ` ( TBSh ` A ) )")
    c.add("fveq2d", [e4], f3)
    g1 = eq(f"( TBSh ` {X2} )", f"( ( TRewn ` {L} ) ` ( TBSh ` A ) )")
    c.add("eqtr3d", [l1, f3], g1)
    g2 = chain(c, g1, l2)
    t1 = c.th("eqthnptbsh", A=X2)
    t2 = c.th("eqthnptbsh", A=X)
    h1 = eq(X2, f"( TBSh ` {X} )")
    c.add("eqtr3d", [t1, g2], h1)
    h2 = chain(c, h1, t2)
    sh = chain(c, shx, h2)
    goal = gr(X)
    c.add("jca", [f"{X} e. {S0T}", sh], goal)
    return thm(
        "rzndgnd",
        "If the shift ` TSh ` fixes ` ( TBSh `` A ) ` , as it does for the "
        "bound of a bounded quantifier without free variables, then the "
        "numeral instance of the semiterm ` A ` is a ground term.  Uses "
        "~ trewnxlift and ~ eqthnptbsh , and avoids the injectivity of "
        "` TBSh ` .",
        f"|- ( {H} -> {goal} )", P.steps)


def gnum():
    parts = [f"( E : NN0 --> NN0 /\\ F e. {M} )", "A e. ( STerm ` N )",
             TBC]
    P, H, c = start(parts)
    X = XA
    c.splitall(c.th("rzndgnd", E="E", A="A", N="N"))
    emap(c, "E")
    p = c.th("rzntnum", B="E", F="F", A=X)
    e = c.th("rznsgval", E="E", A="A", N="N", B="E", F="F")
    v0, v = val("E", X, "F"), val("E", "A", "F")
    f1 = eq(f"( Numn ` {v0} )", f"( Numn ` {v} )")
    c.add("fveq2d", [e], f1)
    f2 = eq(f"( {X} =n ( Numn ` {v0} ) )", f"( {X} =n ( Numn ` {v} ) )")
    c.add("oveq2d", [f1], f2)
    goal = f"R0n |-n ( {X} =n ( Numn ` {v} ) )"
    c.add("breqtrd", [p, f2], goal)
    return thm(
        "rzndgnum",
        "Under the hypothesis of ~ rzndgnd , ` R0n ` proves that the "
        "numeral instance of ` A ` equals the numeral of its value, by "
        "~ rzntnum and ~ rznsgval .",
        f"|- ( {H} -> {goal} )", P.steps)


# 3. Proving bounded quantifiers.

LV0 = "( 0 + 1 )"


def qbody(c, kind, X, B):
    """The body of the instance of a bounded quantifier with bound ` X ` and
    body ` B ` ; proves it is in ` ( SForm `` 1 ) ` ."""
    L = lift_(NE)
    c.th("frewnliftf", S=NE, M="0")
    FB = f"( ( FRewn ` {B} ) ` {L} )"
    c.th("frewncl", A=B, N="( N + 1 )", S=L, M=LV0)
    c.nn0(FB)
    TBX = f"( TBSh ` {X} )"
    c.th("stermoptbshcl", A=X, N="0")
    S1.bvar(c, LV0)
    at = S1.atomcl(c, kind, TBX, LV0)
    con, lab = ("\\/n", "sformor") if kind == "al" else ("/\\n", "sforman")
    body = f"( {at} {con} {FB} )"
    both = f"( {at} e. ( SForm ` {LV0} ) /\\ {FB} e. ( SForm ` {LV0} ) )"
    c.need(both)
    bi = c.th(lab, N=LV0, A=at, B=FB)
    c.add("mpbird", [both, bi], f"{body} e. ( SForm ` {LV0} )")
    c.nn0(body)
    c.cl("0p1e1", "( 0 + 1 ) = 1")
    f = eq(f"( SForm ` {LV0} )", "( SForm ` 1 )")
    c.add("fveq2d", ["( 0 + 1 ) = 1"], f)
    c.add("eleqtrd", [f"{body} e. ( SForm ` {LV0} )", f],
          f"{body} e. ( SForm ` 1 )")
    return at, FB, body


HYP = (f"A. x e. ( 0 ..^ K ) R0n |-n ( ( FRewn ` B ) ` ( ( Numn ` x ) "
       f"Consn {NE} ) )")


def allq():
    X = XA
    parts = ["( E : NN0 --> NN0 /\\ A e. ( STerm ` N ) /\\ K e. NN0 )",
             "( B e. ( SForm ` ( N + 1 ) ) /\\ ( FSh ` B ) = B )",
             f"( ( TSh ` {X} ) = {X} /\\ R0n |-n ( {X} =n ( Numn ` K ) ) "
             f"/\\ {HYP} )"]
    P, H, c = start(parts)
    c.th("stermdm", A="A", N="N")
    numf(c, "E")
    c.th("trewncl", A="A", N="N", S=NE, M="0")
    y = FV0
    c.th("stermfvar", N="0", A="0")
    at, FB, body = qbody(c, "al", X, "B")
    TBX = f"( TBSh ` {X} )"
    # The body has no free variables.
    for x in (at, FB):
        c.th("sformopshcl", A=x, N=LV0)
        c.nn0(f"( FSh ` {x} )")
    for x, lv in ((BV, LV0), (TBX, LV0)):
        c.th("stermoptshcl", A=x, N=lv)
        c.nn0(f"( TSh ` {x} )")
    e1 = c.th("fshor", A=at, B=FB)
    e2 = c.th("fshnlt", A=BV, B=TBX)
    e3 = c.th("tshbvar", A="0")
    e4 = c.th("stermoptshtbsh", A=X, N="0")
    f4 = eq(f"( TBSh ` ( TSh ` {X} ) )", TBX)
    c.add("fveq2d", [f"( TSh ` {X} ) = {X}"], f4)
    e45 = chain(c, e4, f4)
    f5 = eq(f"( ( TSh ` {BV} ) -.<n ( TSh ` {TBX} ) )", at)
    c.add("oveq12d", [e3, e45], f5)
    eat = chain(c, e2, f5)
    L = lift_(NE)
    e6 = c.th("frewnxfsh", A="B", N="( N + 1 )", S=L, M=LV0)
    e7 = c.th("frewnxlifttsh", S=NE, M="0")
    e8 = c.th("rznsnumtsh", E="E")
    f8 = eq(f"( TBSh o. ( TSh o. {NE} ) )", f"( TBSh o. {NE} )")
    c.add("coeq2d", [e8], f8)
    f8b = eq(f"( {BV} Consn ( TBSh o. ( TSh o. {NE} ) ) )", L)
    c.add("oveq2d", [f8], f8b)
    tl = chain(c, e7, f8b)
    f9 = eq("( FRewn ` ( FSh ` B ) )", "( FRewn ` B )")
    c.add("fveq2d", ["( FSh ` B ) = B"], f9)
    f10 = eq(f"( ( FRewn ` ( FSh ` B ) ) ` ( TSh o. {L} ) )", FB)
    c.add("fveq12d", [f9, tl], f10)
    efb = chain(c, e6, f10)
    f11 = eq(f"( ( FSh ` {at} ) \\/n ( FSh ` {FB} ) )", body)
    c.add("oveq12d", [eat, efb], f11)
    eb = chain(c, e1, f11)
    # The instance at the free variable.
    ein = c.th("rznsalin", A="A", N="N", P="B", S=NE, U=y)
    Ry = f"( {y} Consn {NE} )"
    Z = f"( ( FRewn ` B ) ` {Ry} )"
    consf(c, y, NE)
    c.th("frewncl", A="B", N="( N + 1 )", S=Ry, M="0")
    c.nn0(Z)
    lt = f"( {y} <n {X} )"
    c.need(f"{lt} e. {S0}")
    c.nn0(lt)
    e = c.th("lkndimval", A=lt, B=Z)
    e2 = c.th("fneglt", A=y, B=X)
    f = eq(f"( ( FNeg ` {lt} ) \\/n {Z} )", f"( ( {y} -.<n {X} ) \\/n {Z} )")
    c.add("oveq1d", [e2], f)
    ieq = chain(c, e, f)
    # For each i < K, ( y = i ) implies the body at y, by Leibniz.
    ci = c.sub("i e. ( 0 ..^ K )")
    ci.th("elfzonn0", K="i", N="K")
    ni = "( Numn ` i )"
    Si = f"( {ni} Consn {NE} )"
    hb = f"R0n |-n ( ( FRewn ` B ) ` {Si} )"
    assert spec1(ci, HYP, "i") == hb
    ci.need(f"{ni} e. {S0T}")
    consf(ci, ni, NE)
    Ey = f"( {y} =n {ni} )"
    ci.need(f"{Ey} e. {S0}")
    T2 = f"( R0n u. {{ {Ey} }} )"
    ci.splitall(ci.th("rzntexth", A=Ey))
    ci.th("rzntextp", B=f"( ( FRewn ` B ) ` {Si} )", A=Ey)
    cj = ci.sub("j e. ( 0 ..^ ( N + 1 ) )")
    cj.th("elfzonn0", K="j", N="( N + 1 )")
    gj = f"{T2} |-n ( ( {Si} ` j ) =n ( {Ry} ` j ) )"
    z = cj.sub("j = 0")
    sm = stmap(z, NE)
    vals = []
    for u, sq in ((ni, Si), (y, Ry)):
        e0 = z.th("consn0", A=u, B=NE, V=S0T, W=f"( {S0T} ^m NN0 )")
        f0 = eq(f"( {sq} ` j )", f"( {sq} ` 0 )")
        z.add("fveq2d", ["j = 0"], f0)
        vals.append(chain(z, f0, e0))
    sy = z.th("eqthnpsym", T=T2, A=y, B=ni)
    z.add("mpd", [f"{T2} |-n {Ey}", sy], f"{T2} |-n ( {ni} =n {y} )")
    f0 = eq(f"( ( {Si} ` j ) =n ( {Ry} ` j ) )", f"( {ni} =n {y} )")
    z.add("oveq12d", vals, f0)
    z.add("breqtrrd", [f"{T2} |-n ( {ni} =n {y} )", f0], gj)
    nz = cj.sub("j =/= 0")
    stmap(nz, NE)
    ej = nz.th("rzndconsne", A=ni, C=y, V=S0T, S=NE,
               W=f"( {S0T} ^m NN0 )", J="j")
    nz.add("ffvelcdmd", [f"{Si} : NN0 --> {S0T}", "j e. NN0"],
           f"( {Si} ` j ) e. {S0T}")
    rf = nz.th("eqthnprefl", T=T2, A=f"( {Si} ` j )")
    f1 = eq(f"( ( {Si} ` j ) =n ( {Si} ` j ) )",
            f"( ( {Si} ` j ) =n ( {Ry} ` j ) )")
    nz.add("oveq2d", [ej], f1)
    nz.add("breqtrd", [rf, f1], gj)
    cj.facts[gj] = P.s("pm2.61dane", [z.get(gj), nz.get(gj)],
                       f"|- ( {cj.s} -> {gj} )")
    rr(cj, gj, "j", "( 0 ..^ ( N + 1 ) )")
    lw = ci.th("prvnlerwp", T=T2, A="B", N="( N + 1 )", S=Si, R=Ry, i="j")
    ci.add("mpd", [f"{T2} |-n ( ( FRewn ` B ) ` {Si} )", lw],
           f"{T2} |-n {Z}")
    dd = ci.th("prvnddedr", A=Ey, T="R0n", B=Z)
    gi = f"R0n |-n ( {Ey} ->n {Z} )"
    ci.add("mpd", [f"{T2} |-n {Z}", dd], gi)
    al = rr(ci, gi, "i", "( 0 ..^ K )")
    NK = "( Numn ` K )"
    bq = c.th("rznsbql", U=y, K="K", C=Z)
    ltk = f"( {y} <n {NK} )"
    c.add("mpd", [al, bq], f"R0n |-n ( {ltk} ->n {Z} )")
    # From y < X and X = K, y < K.
    T3 = f"( R0n u. {{ {lt} }} )"
    c.splitall(c.th("rzntexth", A=lt))
    c.th("rzntextp", B=f"( {X} =n {NK} )", A=lt)
    c.th("rzntextp", B=f"( {ltk} ->n {Z} )", A=lt)
    c.th("eqthnprefl", T=T3, A=y)
    c.need(f"{NK} e. {S0T}")
    l3 = c.th("eqthnplt", T=T3, A=y, B=y, C=X, D=NK)
    a3 = split_top(l3, "->")[0]
    c.need(a3)
    c.add("mpd", [a3, l3], f"{T3} |-n {ltk}")
    c.need(f"{ltk} e. {S0}")
    c.th("prvndmp", B=Z, T=T3, A=ltk)
    dd = c.th("prvnddedr", A=lt, T="R0n", B=Z)
    core = f"R0n |-n ( {lt} ->n {Z} )"
    c.add("mpd", [f"{T3} |-n {Z}", dd], core)
    pv = f"R0n |-n ( ( {y} -.<n {X} ) \\/n {Z} )"
    c.add("breqtrd", [core, ieq], pv)
    g1 = eq(f"( FSubst ` ( FSh ` {body} ) )", f"( FSubst ` {body} )")
    c.add("fveq2d", [eb], g1)
    g2 = eq(f"( 0 ( FSubst ` ( FSh ` {body} ) ) {y} )",
            f"( 0 ( FSubst ` {body} ) {y} )")
    c.add("oveqd", [g1], g2)
    gg = chain(c, g2, ein)
    c.add("breqtrrd", [pv, gg],
          f"R0n |-n ( 0 ( FSubst ` ( FSh ` {body} ) ) {y} )")
    c.cl("rznsent", "R0n C_ Sentn")
    q = c.th("prvnqgen", T="R0n", A=body)
    sh = c.th("rznsalsh", A="A", N="N", P="B", S=NE)
    goal = f"R0n |-n {INST(QAL('A', 'B'), 'E')}"
    c.add("breqtrrd", [q, sh], goal)
    return thm(
        "rzndall",
        "Proof of a bounded universal statement in ` R0n ` :  if the bound "
        "` A ` has a ground numeral instance provably equal to the numeral "
        "of ` K ` , and the body ` B ` , without free variables, is proved "
        "at every numeral less than ` K ` , then the numeral instance of "
        "the bounded universal statement is proved.  Uses the "
        "generalization rule ~ prvnqgen , the bounded quantifier rule "
        "~ rznsbql and the Leibniz rule ~ prvnlerwp .",
        f"|- ( {H} -> {goal} )", P.steps)


def exq():
    X = XA
    NI = "( Numn ` I )"
    parts = ["( E : NN0 --> NN0 /\\ A e. ( STerm ` N ) /\\ "
             "B e. ( SForm ` ( N + 1 ) ) )",
             f"( K e. NN0 /\\ R0n |-n ( {X} =n ( Numn ` K ) ) )",
             f"( I e. NN0 /\\ I < K /\\ R0n |-n ( ( FRewn ` B ) ` ( {NI} "
             f"Consn {NE} ) ) )"]
    P, H, c = start(parts)
    c.th("stermdm", A="A", N="N")
    numf(c, "E")
    c.th("trewncl", A="A", N="N", S=NE, M="0")
    at, FB, body = qbody(c, "ex", X, "B")
    c.need(f"{NI} e. {S0T}")
    ein = c.th("rznsexin", A="A", N="N", P="B", S=NE, U=NI)
    NK = "( Numn ` K )"
    c.th("rznplt", M="I", N="K")
    sy = c.th("eqthnpsym", T="R0n", A=X, B=NK)
    c.need(f"{NK} e. {S0T}")
    c.add("mpd", [f"R0n |-n ( {X} =n {NK} )", sy], f"R0n |-n ( {NK} =n {X} )")
    c.th("eqthnprefl", T="R0n", A=NI)
    l3 = c.th("eqthnplt", T="R0n", A=NI, B=NI, C=NK, D=X)
    a3 = split_top(l3, "->")[0]
    c.need(a3)
    lt = f"( {NI} <n {X} )"
    c.add("mpd", [a3, l3], f"R0n |-n {lt}")
    Zi = f"( ( FRewn ` B ) ` ( {NI} Consn {NE} ) )"
    consf(c, NI, NE)
    c.th("frewncl", A="B", N="( N + 1 )", S=f"( {NI} Consn {NE} )", M="0")
    c.need(f"{lt} e. {S0}")
    pa = c.th("prvnlani", T="R0n", A=lt, B=Zi)
    c.add("breqtrrd", [pa, ein], f"R0n |-n ( 0 ( FSubst ` {body} ) {NI} )")
    q = c.th("prvnqei", A=body, U=NI, T="R0n")
    sh = c.th("rznsexsh", A="A", N="N", P="B", S=NE)
    goal = f"R0n |-n {INST(QEX('A', 'B'), 'E')}"
    c.add("breqtrrd", [q, sh], goal)
    return thm(
        "rzndwit",
        "Proof of a bounded existential statement in ` R0n ` from a "
        "witness:  if the bound ` A ` has a numeral instance provably equal "
        "to the numeral of ` K ` , and the body ` B ` is proved at the "
        "numeral of some ` I < K ` , then the numeral instance of the "
        "bounded existential statement is proved, by ~ prvnqei and "
        "~ rznplt .",
        f"|- ( {H} -> {goal} )", P.steps)


# 4. The bounded quantifier rules.

def hyp(B, e):
    return (f"A. x e. ( 0 ..^ K ) R0n |-n ( ( FRewn ` {B} ) ` ( ( Numn ` x "
            f") Consn {ne_(e)} ) )")


def inst_at(cx, v):
    """For ` v e. NN0 ` , the instance of the hypothesis for ` P ` at the
    assignment ` ( v Consn a ) ` ; returns the equations of the instance
    and of its negation with the shapes used by ~ rzndall and ~ rzndwit ."""
    va = f"( {v} Consn a )"
    cx.th("consncl", A=v, X="NN0", B="a")
    cx.splitall(spec2(cx, ALLD("P"), va, "b"))
    e = cx.th("rzndnumcons", A=v, E="a")
    nv = f"( Numn ` {v} )"
    Sv = f"( {nv} Consn {ne_('a')} )"
    f = eq(INST("P", va), f"( ( FRewn ` P ) ` {Sv} )")
    cx.add("fveq2d", [e], f)
    cx.need(f"{nv} e. {S0T}")
    consf(cx, nv, ne_("a"))
    g1 = eq(f"( FNeg ` {INST('P', va)} )",
            f"( FNeg ` ( ( FRewn ` P ) ` {Sv} ) )")
    cx.add("fveq2d", [f], g1)
    g2 = cx.th("frewnxneg", A="P", N="( N + 1 )", S=Sv, M="0")
    g = eq(f"( FNeg ` {INST('P', va)} )",
           f"( ( FRewn ` ( FNeg ` P ) ) ` {Sv} )")
    cx.add("eqtr4d", [g1, g2], g)
    return va, f, g


def bq(kind):
    rel, con, q = {"al": ("-.<n", "\\/n", "A.n"),
                   "ex": ("<n", "/\\n", "E.n")}[kind]
    nrel, ncon, nq = {"al": ("<n", "/\\n", "E.n"),
                      "ex": ("-.<n", "\\/n", "A.n")}[kind]
    QF, NQF = (QAL, QEX) if kind == "al" else (QEX, QAL)
    parts = ["A e. ( STerm ` N )",
             f"( ( N + 1 ) Delta0n P /\\ {DD('P')} )"]
    P, H, c = start(parts)
    c.th("stermdm", A="A", N="N")
    c.splitall(c.th("delta0nsf", N="( N + 1 )", A="P"))
    at, body = S1.bodycl(c, kind)
    Q = f"( {q} ` {body} )"
    assert Q == QF("A", "P")
    bi = c.th("sformaln" if kind == "al" else "sformexn", N="N", A=body)
    c.add("mpbird", [f"{body} e. ( SForm ` ( N + 1 ) )", bi],
          f"{Q} e. ( SForm ` N )")
    TB = "( TBSh ` A )"
    nm = "al" if kind == "al" else "ex"
    cn, an = ("or", "nlt") if kind == "al" else ("an", "lt")
    ncn, nan = ("an", "nlt") if kind == "al" else ("or", "lt")

    def body_(c1, c2):
        c1.th("sformopshcl", A=body, N="( N + 1 )")
        c1.nn0(f"( FSh ` {body} )")
        e1 = c1.th("fsh" + nm, A=body)
        c1.add("eqtr3d", [e1, eq(f"( FSh ` {Q} )", Q)],
               eq(f"( {q} ` ( FSh ` {body} ) )", Q))
        b1 = c1.th(f"fc{nm}eq", A=f"( FSh ` {body} )", B=body)
        c1.add("mpbid", [eq(f"( {q} ` ( FSh ` {body} ) )", Q), b1],
               eq(f"( FSh ` {body} )", body))
        for x in (at, "P"):
            c1.th("sformopshcl", A=x, N="( N + 1 )")
            c1.nn0(f"( FSh ` {x} )")
        e2 = c1.th("fsh" + cn, A=at, B="P")
        s2 = f"( ( FSh ` {at} ) {con} ( FSh ` P ) )"
        c1.add("eqtr3d", [e2, eq(f"( FSh ` {body} )", body)], eq(s2, body))
        b2 = c1.th(f"fc{cn}eq", A=f"( FSh ` {at} )", B="( FSh ` P )", C=at,
                   D="P")
        cj = f"( ( FSh ` {at} ) = {at} /\\ ( FSh ` P ) = P )"
        c1.add("mpbid", [eq(s2, body), b2], cj)
        c1.splitall(cj)
        for x in (BV, TB):
            c1.th("stermoptshcl", A=x, N="( N + 1 )")
            c1.nn0(f"( TSh ` {x} )")
        e3 = c1.th("fsh" + an, A=BV, B=TB)
        s3 = f"( ( TSh ` {BV} ) {rel} ( TSh ` {TB} ) )"
        c1.add("eqtr3d", [e3, eq(f"( FSh ` {at} )", at)], eq(s3, at))
        b3 = c1.th(f"fc{an}eq", A=f"( TSh ` {BV} )", B=f"( TSh ` {TB} )",
                   C=BV, D=TB)
        cj = f"( ( TSh ` {BV} ) = {BV} /\\ {TBC} )"
        c1.add("mpbid", [eq(s3, at), b3], cj)
        c1.splitall(cj)
        c1.add("mpd", ["( FSh ` P ) = P", DD("P")], ALLD("P"))
        Sa = ne_("a")
        numf(c2, "a")
        stdmap(c2, "a", "b")
        X = rw("A", Sa)
        c2.splitall(c2.th("rzndgnd", E="a", A="A", N="N"))
        K = S1.valnn0(c2, "a", "A", "b", "N")
        c2.th("rzndgnum", E="a", F="b", A="A", N="N")
        sem = c2.th("rznsalsat" if kind == "al" else "rznsexsat", E="a",
                    F="b", A="A", N="N", P="P")
        SA = SAT("a", Q, "b")
        QQ = split_top(sem, "<->")[1]
        GT = f"R0n |-n {INST(Q, 'a')}"
        GF = f"R0n |-n ( FNeg ` {INST(Q, 'a')} )"
        # The negation of the instance.
        c2.th("sfnegcl", A="P", N="( N + 1 )")
        fq = c2.th("frewnxneg", A=Q, N="N", S=Sa, M="0")
        n1 = c2.th("fneg" + nm, A=body)
        n2 = c2.th("fneg" + cn, A=at, B="P")
        n3 = c2.th("fneg" + an, A=BV, B=TB)
        nat = f"( {BV} {nrel} {TB} )"
        nb = f"( {nat} {ncon} ( FNeg ` P ) )"
        f3 = eq(f"( ( FNeg ` {at} ) {ncon} ( FNeg ` P ) )", nb)
        c2.add("oveq1d", [n3], f3)
        nbe = chain(c2, n2, f3)
        f4 = eq(f"( {nq} ` ( FNeg ` {body} ) )", f"( {nq} ` {nb} )")
        c2.add("fveq2d", [nbe], f4)
        nQ = f"( {nq} ` {nb} )"
        assert nQ == NQF("A", "( FNeg ` P )")
        nqe = chain(c2, n1, f4)
        f5 = eq(f"( FRewn ` ( FNeg ` {Q} ) )", f"( FRewn ` {nQ} )")
        c2.add("fveq2d", [nqe], f5)
        f6 = eq(f"( ( FRewn ` ( FNeg ` {Q} ) ) ` {Sa} )", INST(nQ, "a"))
        c2.add("fveq1d", [f5], f6)
        negi = eq(f"( FNeg ` {INST(Q, 'a')} )", INST(nQ, "a"))
        c2.add("eqtr3d", [fq, f6], negi)
        HP = hyp("P", "a").replace(" K ", f" {K} ")
        HN = hyp("( FNeg ` P )", "a").replace(" K ", f" {K} ")
        lw = "( 0 ..^ " + K + " )"

        def collect(cx, sat_, which):
            """Under ` cx ` with ` x e. ( 0 ..^ K ) ` and the quantified
            statement ` sat_ ` , the instance at x for ` which ` ."""
            cx.th("elfzonn0", K="x", N=K)
            cx.th("elfzolt2", K="x", M="0", N=K)
            im = spec1(cx, sat_, "x")
            h, r = split_top(im, "->")
            cx.add("mpd", [h, im], r)
            va, f, g = inst_at(cx, "x")
            if which == "t":
                cx.add("mpd", [SAT(va, "P", "b"), TP("P", va, "b")],
                       f"R0n |-n {INST('P', va)}")
                tgt = (f"R0n |-n ( ( FRewn ` P ) ` ( ( Numn ` x ) Consn "
                       f"{Sa} ) )")
                cx.add("breqtrd", [f"R0n |-n {INST('P', va)}", f], tgt)
            else:
                cx.add("mpd", [f"-. {SAT(va, 'P', 'b')}", FP("P", va, "b")],
                       f"R0n |-n ( FNeg ` {INST('P', va)} )")
                tgt = (f"R0n |-n ( ( FRewn ` ( FNeg ` P ) ) ` ( ( Numn ` x ) "
                       f"Consn {Sa} ) )")
                cx.add("breqtrd", [f"R0n |-n ( FNeg ` {INST('P', va)} )", g],
                       tgt)
            return tgt

        def witness(cx, which):
            """Under ` cx ` with ` i e. NN0 ` , ` i < K ` and the truth or
            falsity of ` P ` at ` ( i Consn a ) ` , the bounded existential
            statement about ` P ` or its negation."""
            va, f, g = inst_at(cx, "i")
            if which == "t":
                cx.add("mpd", [SAT(va, "P", "b"), TP("P", va, "b")],
                       f"R0n |-n {INST('P', va)}")
                cx.add("breqtrd", [f"R0n |-n {INST('P', va)}", f],
                       f"R0n |-n {split_eq2(f)}")
                B = "P"
            else:
                cx.add("mpd", [f"-. {SAT(va, 'P', 'b')}", FP("P", va, "b")],
                       f"R0n |-n ( FNeg ` {INST('P', va)} )")
                cx.add("breqtrd", [f"R0n |-n ( FNeg ` {INST('P', va)} )", g],
                       f"R0n |-n {split_eq2(g)}")
                B = "( FNeg ` P )"
            return cx.th("rzndwit", E="a", A="A", N="N", B=B, K=K, I="i")

        def universal(cx, B):
            if B != "P":
                e1 = cx.th("sfnegopsh", A="P", N="( N + 1 )")
                f1 = eq("( FNeg ` ( FSh ` P ) )", "( FNeg ` P )")
                cx.add("fveq2d", ["( FSh ` P ) = P"], f1)
                chain(cx, e1, f1)
            return cx.th("rzndall", E="a", A="A", N="N", K=K, B=B)

        if kind == "al":
            # True:  every instance below the bound is proved.
            c3 = c2.sub(SA)
            c3.add("mpbid", [SA, sem], QQ)
            cx = c3.sub(f"x e. {lw}")
            rr(cx, collect(cx, QQ, "t"), "x", lw)
            g = universal(c3, "P")
            assert g == GT, (g, GT)
            ex(c2, c3, GT)
            # False:  a counterexample below the bound.
            c3 = c2.sub(f"-. {SA}")
            c3.add("mtbid", [f"-. {SA}", sem], f"-. {QQ}")
            n = pw(QQ)
            lt, sp = rd(n[3][1]), rd(n[3][2])
            EXN = f"E. i e. NN0 ( {lt} /\\ -. {sp} )"
            r = P.s("rexanali", [], f"|- ( {EXN} <-> -. {QQ} )")
            c3.add("sylibr", [f"-. {QQ}", r], EXN)
            ci = c3.sub("i e. NN0")
            cj = ci.sub(f"( {lt} /\\ -. {sp} )")
            cj.splitall(f"( {lt} /\\ -. {sp} )")
            w = witness(cj, "f")
            cj.add("breqtrrd", [w, negi], GF)
            ex(ci, cj, GF)
            imp = f"( {EXN} -> {GF} )"
            c3.facts[imp] = P.s("rexlimdva", [ci.get(f"( ( {lt} /\\ -. "
                                f"{sp} ) -> {GF} )")],
                                f"|- ( {c3.s} -> {imp} )")
            c3.add("mpd", [EXN, imp], GF)
            ex(c2, c3, GF)
        else:
            # True:  a witness below the bound.
            c3 = c2.sub(SA)
            c3.add("mpbid", [SA, sem], QQ)
            n = pw(QQ)
            lt, sp = rd(n[3][1]), rd(n[3][2])
            ci = c3.sub("i e. NN0")
            cj = ci.sub(f"( {lt} /\\ {sp} )")
            cj.splitall(f"( {lt} /\\ {sp} )")
            w = witness(cj, "t")
            assert w == GT
            ex(ci, cj, GT)
            imp = f"( {QQ} -> {GT} )"
            c3.facts[imp] = P.s("rexlimdva", [ci.get(f"( ( {lt} /\\ {sp} ) "
                                f"-> {GT} )")], f"|- ( {c3.s} -> {imp} )")
            c3.add("mpd", [QQ, imp], GT)
            ex(c2, c3, GT)
            # False:  every instance below the bound is refuted.
            c3 = c2.sub(f"-. {SA}")
            c3.add("mtbid", [f"-. {SA}", sem], f"-. {QQ}")
            ALN = f"A. i e. NN0 ( {lt} -> -. {sp} )"
            r = P.s("ralinexa", [], f"|- ( {ALN} <-> -. {QQ} )")
            c3.add("sylibr", [f"-. {QQ}", r], ALN)
            cx = c3.sub(f"x e. {lw}")
            rr(cx, collect(cx, ALN, "f"), "x", lw)
            g = universal(c3, "( FNeg ` P )")
            c3.add("breqtrrd", [g, negi], GF)
            ex(c2, c3, GF)
        g = DB(Q, "a", "b")
        c2.add("jca", [TP(Q, "a", "b"), FP(Q, "a", "b")], g)
        return g

    concl = gen(P, H, c, Q, body_)
    word = "universal" if kind == "al" else "existential"
    return thm(
        f"rznd{'bal' if kind == 'al' else 'bex'}",
        f"Completeness of ` R0n ` for a bounded {word} quantifier whose "
        "body has the completeness property:  the bound and the body have "
        "no free variables when the formula has none, and the formula is "
        "proved or refuted by ~ rzndall and ~ rzndwit , with the semantics "
        f"of ~ {'rznsalsat' if kind == 'al' else 'rznsexsat'} .",
        concl, P.steps)


def split_eq2(e):
    return R_split_eq(e)[1]


# 5. The rule induction.

MEM = f"<. N , A >. e. {G}"


def rel_():
    P = Pf()
    h1 = P.s("biidd", [], f"|- ( m = N -> ( {DD('f')} <-> {DD('f')} ) )")
    _, h2 = subeq(P, DD("f"), "f", "A")
    concl = (f"|- ( ( N e. V /\\ A e. U ) -> ( <. N , A >. e. {RD} <-> "
             f"{DD('A')} ) )")
    P.s("opelopabg", [h1, h2], concl)
    return thm(
        "rzndrel",
        "Membership in the class of pairs of a level and a formula with "
        "the completeness property of ` R0n ` :  if the formula has no free "
        "variables, then for all assignments ` e ` of its bound variables "
        "and ` g ` of its free variables, it is proved when true and "
        "refuted when false under ` e ` in the standard model.",
        concl, P.steps)


def sets(c):
    r = c.P.s("delta0nrel", [], "|- Rel Delta0n")
    x = c.P.s("brrelex12i", [r], "|- ( N Delta0n A -> ( N e. _V /\\ "
              "A e. _V ) )")
    c.add("syl", ["N Delta0n A", x], "( N e. _V /\\ A e. _V )")


def gin():
    parts = ["N Delta0n A", DD("A")]
    P, H, c = start(parts)
    sets(c)
    bi = c.th("rzndrel", N="N", A="A", V="_V", U="_V")
    m1 = f"<. N , A >. e. {RD}"
    c.add("mpbird", [DD("A"), bi], m1)
    b2 = P.s("df-br", [], "|- ( N Delta0n A <-> <. N , A >. e. Delta0n )")
    m2 = "<. N , A >. e. Delta0n"
    c.add("sylib", ["N Delta0n A", b2], m2)
    cj = f"( {m1} /\\ {m2} )"
    c.add("jca", [m1, m2], cj)
    el = P.s("elin", [], f"|- ( {MEM} <-> {cj} )")
    c.add("sylibr", [cj, el], MEM)
    return thm(
        "rzndgin",
        "A bounded formula with the completeness property is in the class "
        "used for the rule induction ~ delta0nind2 .",
        f"|- ( {H} -> {MEM} )", P.steps)


def gout():
    P, H, c = start([MEM])
    m1 = f"<. N , A >. e. {RD}"
    m2 = "<. N , A >. e. Delta0n"
    cj = f"( {m1} /\\ {m2} )"
    el = P.s("elin", [], f"|- ( {MEM} <-> {cj} )")
    c.add("sylib", [MEM, el], cj)
    c.splitall(cj)
    b2 = P.s("df-br", [], "|- ( N Delta0n A <-> <. N , A >. e. Delta0n )")
    c.add("sylibr", [m2, b2], "N Delta0n A")
    sets(c)
    bi = c.th("rzndrel", N="N", A="A", V="_V", U="_V")
    c.add("mpbid", [m1, bi], DD("A"))
    goal = f"( N Delta0n A /\\ {DD('A')} )"
    c.add("jca", ["N Delta0n A", DD("A")], goal)
    return thm(
        "rzndgout",
        "A member of the class used for the rule induction ~ delta0nind2 "
        "is a bounded formula with the completeness property.",
        f"|- ( {H} -> {goal} )", P.steps)


def cbs():
    def leafin(c, n, Q, leaf):
        assert leaf == f"<. {n} , {Q} >. e. {G}", leaf
        c.app("rzndgin", [f"{n} Delta0n {Q}", DD(Q)], leaf)

    def atom(c, leaf):
        op = GH.opof(leaf)
        nm, _, _, dlab = ATOMS[op]
        Q = f"( x {op} y )"
        terms = ["x e. ( STerm ` n )", "y e. ( STerm ` n )"]
        c.app(dlab, terms, f"n Delta0n {Q}")
        c.app(f"rznd{nm}", terms, DD(Q))
        leafin(c, "n", Q, leaf)

    def const(c, leaf):
        f = leaf.split()[3]
        k = "top" if f == "T.n" else "bot"
        c.app("delta0n" + k, ["n e. NN0"], f"n Delta0n {f}")
        c.cl("rznd" + k, DD(f))
        leafin(c, "n", f, leaf)

    def out(c, n, p):
        cj = f"( {n} Delta0n {p} /\\ {DD(p)} )"
        if not c.has(cj):
            c.app("rzndgout", [f"<. {n} , {p} >. e. {G}"], cj)
            c.add("simpld", [cj], f"{n} Delta0n {p}")
        return cj

    def bin_(c, leaves):
        cp, cq = out(c, "n", "p"), out(c, "n", "q")
        for op, nm, leaf in (("/\\n", "an", leaves[0]),
                             ("\\/n", "or", leaves[1])):
            Q = f"( p {op} q )"
            c.app("delta0n" + nm, ["n Delta0n p", "n Delta0n q"],
                  f"n Delta0n {Q}")
            c.app("rznd" + nm, [cp, cq], DD(Q))
            leafin(c, "n", Q, leaf)

    def bq_(c, leaves):
        cp = out(c, "( n + 1 )", "p")
        tt = "t e. ( STerm ` n )"
        for nm, F, leaf in (("bal", QAL, leaves[0]),
                            ("bex", QEX, leaves[1])):
            Q = F("t", "p")
            c.app("delta0n" + nm, [tt, "( n + 1 ) Delta0n p"],
                  f"n Delta0n {Q}")
            c.app("rznd" + nm, [tt, cp], DD(Q))
            leafin(c, "n", Q, leaf)

    return dict(atom=atom, const=const, bin=bin_, bq=bq_)


def clos():
    P = Pf()
    ph = GH.closure(P, "d", G, cbs())
    return thm(
        "rzndcl",
        "The bounded formulas with the completeness property of ` R0n ` "
        "satisfy the closure condition of the rule induction "
        "~ delta0nind2 , by the case lemmas ~ rzndeq , ~ rzndtop , "
        "~ rzndan , ~ rzndbal and the others.",
        f"|- {ph}", P.steps)


def ind():
    P, H, c = start(["N Delta0n A"])
    ph = GH.phi("d", G)
    a = P.s("rzndcl", [], f"|- {ph}")
    b = P.s("delta0nind2", [], f"|- ( {ph} -> Delta0n C_ {RD} )")
    ss = P.s("ax-mp", [a, b], f"|- Delta0n C_ {RD}")
    b2 = P.s("df-br", [], "|- ( N Delta0n A <-> <. N , A >. e. Delta0n )")
    c.add("sylib", ["N Delta0n A", b2], "<. N , A >. e. Delta0n")
    s2 = P.s("sseli", [ss], f"|- ( <. N , A >. e. Delta0n -> <. N , A >. "
             f"e. {RD} )")
    m1 = f"<. N , A >. e. {RD}"
    c.add("syl", ["<. N , A >. e. Delta0n", s2], m1)
    sets(c)
    bi = c.th("rzndrel", N="N", A="A", V="_V", U="_V")
    c.add("mpbid", [m1, bi], DD("A"))
    return thm(
        "rzndind",
        "Completeness of ` R0n ` for bounded formulas, the core of Sigma-1 "
        "completeness in the Foundation library for Lean:  for a bounded "
        "formula ` A ` without free variables and all assignments ` e ` , "
        "` g ` , if the standard model satisfies ` A ` under ` e ` then "
        "` R0n ` proves the numeral instance of ` A ` by ` e ` , and "
        "otherwise ` R0n ` refutes it.  Proved by the rule induction "
        "~ delta0nind2 with ~ rzndcl .",
        f"|- ( N Delta0n A -> {DD('A')} )", P.steps)


def comp():
    parts = ["N Delta0n A", "( FSh ` A ) = A", f"( E e. {M} /\\ F e. {M} )"]
    P, H, c = start(parts)
    c.th("rzndind", N="N", A="A")
    c.add("mpd", ["( FSh ` A ) = A", DD("A")], ALLD("A"))
    goal = spec2(c, ALLD("A"), "E", "F")
    return thm(
        "rzndcomp",
        "Completeness of ` R0n ` for bounded formulas, the core of Sigma-1 "
        "completeness in the Foundation library for Lean, for given "
        "assignments:  if a bounded formula ` A ` without free variables is "
        "true in the standard model with ` E ` as the bound assignment, "
        "then ` R0n ` proves its numeral instance, and if it is false, "
        "then ` R0n ` refutes it.  Form of ~ rzndind .",
        f"|- ( {H} -> {goal} )", P.steps)


def sent(neg):
    parts = ["0 Delta0n A", "( FSh ` A ) = A"]
    P, H, c = start(parts)
    c.splitall(c.th("delta0nsf", N="0", A="A"))
    c.cl("numnf", "Numn : NN0 --> NN0")
    emap(c, "Numn")
    numf(c, "Numn")
    stdmap(c, "Numn")
    Sn = ne_("Numn")
    steps = []
    for x in (Sn, "BVar"):
        z = P.s("fzo0", [], "|- ( 0 ..^ 0 ) = (/)")
        r1 = P.s("reseq2i", [z], f"|- ( {x} |` ( 0 ..^ 0 ) ) = ( {x} |` "
                 "(/) )")
        r2 = P.s("res0", [], f"|- ( {x} |` (/) ) = (/)")
        steps.append(P.s("eqtri", [r1, r2],
                         f"|- ( {x} |` ( 0 ..^ 0 ) ) = (/)"))
    rz = f"( {Sn} |` ( 0 ..^ 0 ) ) = ( BVar |` ( 0 ..^ 0 ) )"
    st = P.s("eqtr4i", steps, f"|- {rz}")
    c.add("a1i", [st], rz)
    ide = c.th("prvnleidr", A="A", N="0", S=Sn, M="0")
    bi = c.th("satnimodn0", W=W, V="_V", A="A", B="Numn")
    MO = f"{W} |=n A"
    ALf = split_top(bi, "<->")[1]
    if not neg:
        c3 = c.sub(MO)
        c3.add("mpbid", [MO, bi], ALf)
        sa = spec1(c3, ALf, "Numn")
        db = c3.th("rzndcomp", N="0", A="A", E="Numn", F="Numn")
        c3.splitall(db)
        c3.add("mpd", [sa, TP("A", "Numn", "Numn")],
               f"R0n |-n {INST('A', 'Numn')}")
        goal = "R0n |-n A"
        c3.add("breqtrd", [f"R0n |-n {INST('A', 'Numn')}", ide], goal)
        ex(c, c3, goal)
        hyp_ = MO
    else:
        c3 = c.sub(f"-. {MO}")
        c3.add("mtbid", [f"-. {MO}", bi], f"-. {ALf}")
        n = pw(ALf)
        EXf = f"E. f e. {rd(n[2])} -. {rd(n[3])}"
        r = P.s("rexnal", [], f"|- ( {EXf} <-> -. {ALf} )")
        c3.add("sylibr", [f"-. {ALf}", r], EXf)
        cf = c3.sub(f"f e. {D}")
        sm = P.s("stdnmap", [], f"|- {M} = {D}")
        cf.add("eleqtrrdi", [f"f e. {D}", sm], f"f e. {M}")
        db = cf.th("rzndcomp", N="0", A="A", E="Numn", F="f")
        cf.splitall(db)
        cg = cf.sub(f"-. {rd(n[3])}")
        cg.add("mpd", [f"-. {rd(n[3])}", FP("A", "Numn", "f")],
               f"R0n |-n ( FNeg ` {INST('A', 'Numn')} )")
        f1 = eq(f"( FNeg ` {INST('A', 'Numn')} )", "( FNeg ` A )")
        cg.add("fveq2d", [ide], f1)
        goal = "R0n |-n ( FNeg ` A )"
        cg.add("breqtrd", [f"R0n |-n ( FNeg ` {INST('A', 'Numn')} )", f1],
               goal)
        imp = ex(cf, cg, goal)
        im2 = f"( {EXf} -> {goal} )"
        c3.facts[im2] = P.s("rexlimdva", [cf.get(imp)],
                            f"|- ( {c3.s} -> {im2} )")
        c3.add("mpd", [EXf, im2], goal)
        ex(c, c3, goal)
        hyp_ = f"-. {MO}"
    concl = f"|- ( {H} -> ( {hyp_} -> {goal} ) )"
    if not neg:
        text = ("Completeness of ` R0n ` for bounded sentences, the core "
                "of Sigma-1 completeness in the Foundation library for "
                "Lean:  every bounded sentence true in the standard model "
                "is provable in ` R0n ` .  With ~ rznmsnd , ` R0n ` proves "
                "exactly the true bounded sentences.")
    else:
        text = ("Completeness of ` R0n ` for bounded sentences, negative "
                "part:  every bounded sentence false in the standard model "
                "is refuted in ` R0n ` .  With ~ rzndsnt , ` R0n ` decides "
                "every bounded sentence.  At level 0 the numeral instance "
                "is the sentence itself, by ~ prvnleidr .")
    return thm("rzndsntn" if neg else "rzndsnt", text, concl, P.steps)


build_list = [numcons, consne] + [lambda o=o: atom(o) for o in ATOMS] + [
    lambda: const("top"), lambda: const("bot"), lambda: binc("/\\n"),
    lambda: binc("\\/n"), gnd, gnum, allq, exq,
    lambda: bq("al"), lambda: bq("ex"),
    rel_, gin, gout, clos, ind, comp, lambda: sent(False),
    lambda: sent(True)]

if __name__ != "__main__":
    for f in build_list:
        f()
