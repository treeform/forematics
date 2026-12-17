"""Negation of codes of formulas commutes with the shift ` FSh ` of free
variables and with the substitution ` FSubst ` ; derived quantifier rules
for the sequent calculus ` LKn ` and for provability ` |-n ` :  universal
instantiation, existential introduction and generalization."""
from agent_gtcl import concl, SYL, eqt
from agent_gfsc import (Steps, Ind, Inst, use, intro, start, fnn0, tnn0,
                        fv2, opcong, FSH, FS, TS, TSH, TB, ATOMS, BINS,
                        QS, CONSTS, LEM as GLEM, BV)
from agent_glk import Pf, Ctx, sub, parse, txt, weq
from agent_glkd import (ins0, inf, prvbi, relex, rexat, mp, F, S0, conj,
                        BOUND as LBOUND, CLASSES as LCLASSES)

AUTHOR = "opus"
MOD = None

OPS = dict(ATOMS + BINS)
QN = {k: q for k, q, sk in QS}
CN = dict(CONSTS)
DUAL = {"eq": "ne", "ne": "eq", "lt": "nlt", "nlt": "lt", "top": "bot",
        "bot": "top", "an": "or", "or": "an", "al": "ex", "ex": "al"}

LEM = dict(GLEM)
for k, o in ATOMS:
    LEM[f"fneg{k}"] = (f"( ( A e. NN0 /\\ B e. NN0 ) -> ( FNeg ` ( A {o} B ) "
                       f") = ( A {OPS[DUAL[k]]} B ) )")
for k, o in BINS:
    LEM[f"fneg{k}"] = (f"( ( A e. NN0 /\\ B e. NN0 ) -> ( FNeg ` ( A {o} B ) "
                       f") = ( ( FNeg ` A ) {OPS[DUAL[k]]} ( FNeg ` B ) ) )")
for k, q, sk in QS:
    LEM[f"fneg{k}"] = (f"( A e. NN0 -> ( FNeg ` ( {q} ` A ) ) = ( "
                       f"{QN[DUAL[k]]} ` ( FNeg ` A ) ) )")
for k, X in CONSTS:
    LEM[f"fneg{k}"] = f"( FNeg ` {X} ) = {CN[DUAL[k]]}"
LEM.update({
    "sfnegcl": "( A e. ( SForm ` N ) -> ( FNeg ` A ) e. ( SForm ` N ) )",
    "sfnegnn0": "( A e. ( SForm ` N ) -> ( FNeg ` A ) e. NN0 )",
})


def inst(label, **m):
    """The statement of ` label ` with variables replaced by ` m ` ."""
    return " ".join(m.get(x, x) for x in LEM[label].split())


def ap(c, label, spec, key=None, **m):
    """Applies ` label ` under context ` c ` , as in agent_gfsc but with the
    lemmas of this module."""
    S = c.S

    def g(x):
        return c.get(x) if c.has(x) else x

    st = inst(label, **m)
    if spec:
        hs = []
        for it in spec:
            if isinstance(it, list):
                hs.append(S.add("jca", " ".join(g(x) for x in it)))
            else:
                hs.append(g(it))
        r = S.via(SYL[len(hs)], " ".join(hs), label, st)
        form = concl(st)
    else:
        r = S.a1(c.s, label, st)
        form = st
    if key:
        c.put(key, form, r)
    return r


def FN(x):
    return f"( FNeg ` {x} )"


def code(k, a, b):
    if k in OPS:
        return f"( {a} {OPS[k]} {b} )"
    if k in QN:
        return f"( {QN[k]} ` {a} )"
    return CN[k]


def ithm(label, text, concl_, steps, dvars, bound=BV):
    """A theorem proved by structural induction, in the style of
    agent_gfsc."""
    lines = []
    if bound:
        dv = " ".join(bound)
        lines = [f"$d {dv} {v} $." for v in dvars]
        if len(bound) > 1:
            lines.insert(0, f"$d {dv} $.")
    return dict(label=label, lean=None, module=MOD, text=text, hyps=[],
                concl=concl_, steps=steps, dvlines=lines)


def neg(c, v, L, fk):
    """Facts ` ( FNeg ` v ) e. ( SForm ` L ) ` (key N+v) and
    ` ( FNeg ` v ) e. NN0 ` (key n0+v) from the fact ` fk ` ."""
    if not c.has("N" + v):
        ap(c, "sfnegcl", [fk], key="N" + v, A=v, N=L)
        ap(c, "sfnegnn0", [fk], key="n0" + v, A=v, N=L)
    return "n0" + v


def sfnegopsh():
    S = Steps()
    ph = "A e. ( SForm ` N )"
    base = start(S, ph, [("fA", ph)])
    ap(base, "sfnegdm", ["fA"], key="nN", A="A", N="N")
    fnn0(base, "A", "N", "fA", "A0")
    P = ("eq", ("fv", "FSh", ("fv", "FNeg", "y")),
         ("fv", "FNeg", ("fv", "FSh", "y")))

    def sh0(c, v):
        key = "shs" + v
        if not c.has(key):
            ap(c, "stermoptshcl", ["s" + v], key=key, A=v, N="n")
        return tnn0(c, TSH(v), "n", key, "sh0" + v)

    def atom(c, k, o):
        X = code(k, "a", "b")
        dk = DUAL[k]
        D = code(dk, "a", "b")
        h = [sh0(c, "a"), sh0(c, "b")]
        l1 = ap(c, f"fneg{k}", [["a0", "b0"]], A="a", B="b")
        l2 = fv2(c, "FSh", l1, FN(X), D)
        l3 = ap(c, f"fsh{dk}", [["a0", "b0"], h], A="a", B="b")
        r1 = ap(c, f"fsh{k}", [["a0", "b0"], h], A="a", B="b")
        r2 = fv2(c, "FNeg", r1, FSH(X), code(k, TSH("a"), TSH("b")))
        r3 = ap(c, f"fneg{k}", [h], A=TSH("a"), B=TSH("b"))
        return S.add("eqtr4d", f"{eqt(S, l2, l3)} {eqt(S, r2, r3)}")

    def const(c, k, X):
        D = CN[DUAL[k]]
        l1 = ap(c, f"fneg{k}", [])
        l2 = fv2(c, "FSh", l1, FN(X), D)
        l3 = ap(c, f"fsh{DUAL[k]}", [])
        r1 = ap(c, f"fsh{k}", [])
        r2 = fv2(c, "FNeg", r1, FSH(X), X)
        r3 = ap(c, f"fneg{k}", [])
        return S.add("eqtr4d", f"{eqt(S, l2, l3)} {eqt(S, r2, r3)}")

    def shs(c, v, L):
        """Facts on ` ( FSh ` v ) ` and ` ( FSh ` ( FNeg ` v ) ) ` ."""
        neg(c, v, L, "f" + v)
        if not c.has("F" + v):
            ap(c, "sformopshcl", ["f" + v], key="F" + v, A=v, N=L)
            ap(c, "sformopshcl", ["N" + v], key="G" + v, A=FN(v), N=L)
        return (fnn0(c, FSH(v), L, "F" + v, "F0" + v),
                fnn0(c, FSH(FN(v)), L, "G" + v, "G0" + v))

    def bin_(c, k, o):
        X = code(k, "a", "b")
        dk = DUAL[k]
        fa, ga = shs(c, "a", "n")
        fb, gb = shs(c, "b", "n")
        D = code(dk, FN("a"), FN("b"))
        l1 = ap(c, f"fneg{k}", [["a0", "b0"]], A="a", B="b")
        l2 = fv2(c, "FSh", l1, FN(X), D)
        l3 = ap(c, f"fsh{dk}", [["n0a", "n0b"], [ga, gb]], A=FN("a"),
                B=FN("b"))
        l4 = S.add("oveq12d", f"{c.get('pa')} {c.get('pb')}",
                   f"( {c.s} -> {code(dk, FSH(FN('a')), FSH(FN('b')))} = "
                   f"{code(dk, FN(FSH('a')), FN(FSH('b')))} )")
        r1 = ap(c, f"fsh{k}", [["a0", "b0"], [fa, fb]], A="a", B="b")
        r2 = fv2(c, "FNeg", r1, FSH(X), code(k, FSH("a"), FSH("b")))
        r3 = ap(c, f"fneg{k}", [[fa, fb]], A=FSH("a"), B=FSH("b"))
        return S.add("eqtr4d", f"{eqt(S, l2, l3, l4)} {eqt(S, r2, r3)}")

    def quant(c, k, q, sk):
        X = code(k, "a", None)
        dk = DUAL[k]
        dq = QN[dk]
        fa, ga = shs(c, "a", "( n + 1 )")
        l1 = ap(c, f"fneg{k}", ["a0"], A="a")
        l2 = fv2(c, "FSh", l1, FN(X), f"( {dq} ` {FN('a')} )")
        l3 = ap(c, f"fsh{dk}", ["n0a", ga], A=FN("a"))
        l4 = fv2(c, dq, c.get("pa"), FSH(FN("a")), FN(FSH("a")))
        r1 = ap(c, f"fsh{k}", ["a0", fa], A="a")
        r2 = fv2(c, "FNeg", r1, FSH(X), f"( {q} ` {FSH('a')} )")
        r3 = ap(c, f"fneg{k}", [fa], A=FSH("a"))
        return S.add("eqtr4d", f"{eqt(S, l2, l3, l4)} {eqt(S, r2, r3)}")

    I = Ind(S, P)
    I.run(base, dict(atom=atom, const=const, bin=bin_, quant=quant), "N",
          "A", "nN", "fA", "A0")
    return ithm(
        "sfnegopsh",
        "Negation commutes with the shift ` FSh ` of free variables on "
        "semiformulas.  Proved by structural induction with ~ sformind .",
        f"|- ( {ph} -> ( FSh ` ( FNeg ` A ) ) = ( FNeg ` ( FSh ` A ) ) )",
        S.steps, ["A", "N"])


def sfnegopsubst():
    S = Steps()
    ph = "( A e. ( SForm ` N ) /\\ U e. ( STerm ` N ) /\\ K e. NN0 )"
    base = start(S, ph, [("fA", "A e. ( SForm ` N )"),
                         ("uU", "U e. ( STerm ` N )"), ("kK", "K e. NN0")])
    ap(base, "sfnegdm", ["fA"], key="nN", A="A", N="N")
    fnn0(base, "A", "N", "fA", "A0")
    P = ("ral", "z", "NN0", ("ral", "w", ("fv", "STerm", "x"),
         ("eq", ("ov", "z", ("fv", "FSubst", ("fv", "FNeg", "y")), "w"),
          ("fv", "FNeg", ("ov", "z", ("fv", "FSubst", "y"), "w")))))
    I = Ind(S, P)

    def atom(c, k, o):
        X = code(k, "a", "b")
        dk = DUAL[k]
        D = code(dk, "a", "b")

        def body(d):
            w0 = tnn0(d, "w", "n", "m_w", "w0")
            t0 = []
            for v in ("a", "b"):
                ap(d, "stermoptsubstcl", ["s" + v, "m_w", "m_z"], A=v,
                   N="n", K="z", U="w", key="ts" + v)
                t0.append(tnn0(d, TS(v, "z", "w"), "n", "ts" + v, "t0" + v))
            l1 = ap(d, f"fneg{k}", [["a0", "b0"]], A="a", B="b")
            l2 = opcong(d, "z", FN(X), "w", l1, D)
            l3 = ap(d, f"fsubst{dk}", [["m_z", w0], ["a0", "b0"], t0],
                    K="z", U="w", A="a", B="b")
            r1 = ap(d, f"fsubst{k}", [["m_z", w0], ["a0", "b0"], t0],
                    K="z", U="w", A="a", B="b")
            r2 = fv2(d, "FNeg", r1, FS(X, "z", "w"),
                     code(k, TS("a", "z", "w"), TS("b", "z", "w")))
            r3 = ap(d, f"fneg{k}", [t0], A=TS("a", "z", "w"),
                    B=TS("b", "z", "w"))
            return S.add("eqtr4d", f"{eqt(S, l2, l3)} {eqt(S, r2, r3)}")
        return intro(c, I.px("n", X), body)

    def const(c, k, X):
        D = CN[DUAL[k]]

        def body(d):
            w0 = tnn0(d, "w", "n", "m_w", "w0")
            l1 = ap(d, f"fneg{k}", [])
            l2 = opcong(d, "z", FN(X), "w", l1, D)
            l3 = ap(d, f"fsubst{DUAL[k]}", [["m_z", w0]], K="z", U="w")
            r1 = ap(d, f"fsubst{k}", [["m_z", w0]], K="z", U="w")
            r2 = fv2(d, "FNeg", r1, FS(X, "z", "w"), X)
            r3 = ap(d, f"fneg{k}", [])
            return S.add("eqtr4d", f"{eqt(S, l2, l3)} {eqt(S, r2, r3)}")
        return intro(c, I.px("n", X), body)

    def bin_(c, k, o):
        X = code(k, "a", "b")
        dk = DUAL[k]

        def body(d):
            w0 = tnn0(d, "w", "n", "m_w", "w0")
            x0, y0, ih = [], [], []
            for v in ("a", "b"):
                neg(d, v, "n", "f" + v)
                ap(d, "sformopsubstcl", ["f" + v, "m_w", "m_z"], key="x" + v,
                   A=v, N="n", U="w", K="z")
                x0.append(fnn0(d, FS(v, "z", "w"), "n", "x" + v, "x0" + v))
                ap(d, "sformopsubstcl", ["N" + v, "m_w", "m_z"],
                   key="y" + v, A=FN(v), N="n", U="w", K="z")
                y0.append(fnn0(d, FS(FN(v), "z", "w"), "n", "y" + v,
                               "y0" + v))
                u = use(d, I.px("n", v), "p" + v).ral("z", "m_z").ral(
                    "w", "m_w")
                ih.append(u.st)
            D = code(dk, FN("a"), FN("b"))
            l1 = ap(d, f"fneg{k}", [["a0", "b0"]], A="a", B="b")
            l2 = opcong(d, "z", FN(X), "w", l1, D)
            l3 = ap(d, f"fsubst{dk}", [["m_z", w0], ["n0a", "n0b"], y0],
                    K="z", U="w", A=FN("a"), B=FN("b"))
            l4 = S.add("oveq12d", " ".join(ih),
                       f"( {d.s} -> "
                       f"{code(dk, FS(FN('a'), 'z', 'w'), FS(FN('b'), 'z', 'w'))}"
                       f" = {code(dk, FN(FS('a', 'z', 'w')), FN(FS('b', 'z', 'w')))} )")
            r1 = ap(d, f"fsubst{k}", [["m_z", w0], ["a0", "b0"], x0],
                    K="z", U="w", A="a", B="b")
            r2 = fv2(d, "FNeg", r1, FS(X, "z", "w"),
                     code(k, FS("a", "z", "w"), FS("b", "z", "w")))
            r3 = ap(d, f"fneg{k}", [x0], A=FS("a", "z", "w"),
                    B=FS("b", "z", "w"))
            return S.add("eqtr4d", f"{eqt(S, l2, l3, l4)} {eqt(S, r2, r3)}")
        return intro(c, I.px("n", X), body)

    def quant(c, k, q, sk):
        X = code(k, "a", None)
        dk = DUAL[k]
        dq = QN[dk]
        N1 = "( n + 1 )"
        Z1 = "( z + 1 )"

        def body(d):
            w0 = tnn0(d, "w", "n", "m_w", "w0")
            ap(d, "peano2nn0", ["m_z"], key="z1", N="z")
            ap(d, "stermoptbshcl", ["m_w"], key="bw", A="w", N="n")
            neg(d, "a", N1, "fa")
            Xa = FS("a", Z1, TB("w"))
            Y = FS(FN("a"), Z1, TB("w"))
            ap(d, "sformopsubstcl", ["fa", "bw", "z1"], key="xa", A="a",
               N=N1, U=TB("w"), K=Z1)
            x0 = fnn0(d, Xa, N1, "xa", "x0a")
            ap(d, "sformopsubstcl", ["Na", "bw", "z1"], key="ya", A=FN("a"),
               N=N1, U=TB("w"), K=Z1)
            y0 = fnn0(d, Y, N1, "ya", "y0a")
            u = use(d, I.px(N1, "a"), "pa").ral(Z1, "z1").ral(TB("w"), "bw")
            l1 = ap(d, f"fneg{k}", ["a0"], A="a")
            l2 = opcong(d, "z", FN(X), "w", l1, f"( {dq} ` {FN('a')} )")
            l3 = ap(d, f"fsubst{dk}", [["m_z", w0], "n0a", y0], K="z",
                    U="w", A=FN("a"))
            l4 = fv2(d, dq, u.st, Y, FN(Xa))
            r1 = ap(d, f"fsubst{k}", [["m_z", w0], "a0", x0], K="z", U="w",
                    A="a")
            r2 = fv2(d, "FNeg", r1, FS(X, "z", "w"), f"( {q} ` {Xa} )")
            r3 = ap(d, f"fneg{k}", [x0], A=Xa)
            return S.add("eqtr4d", f"{eqt(S, l2, l3, l4)} {eqt(S, r2, r3)}")
        return intro(c, I.px("n", X), body)

    st = I.run(base, dict(atom=atom, const=const, bin=bin_, quant=quant),
               "N", "A", "nN", "fA", "A0")
    Inst(base, I.px("N", "A"), st).ral("K", "kK").ral("U", "uU")
    return ithm(
        "sfnegopsubst",
        "Negation commutes with the substitution of a semiterm for a bound "
        "variable in semiformulas.  Proved by structural induction with "
        "~ sformind , for all indices and terms at once, since the "
        "quantifier case substitutes ` ( TBSh `` U ) ` for the index "
        "` K + 1 ` .",
        f"|- ( {ph} -> {FS(FN('A'), 'K', 'U')} = {FN(FS('A', 'K', 'U'))} )",
        S.steps, ["A", "K", "N", "U"])



# Quantifier rules for sequents and provability.

S1 = "( SForm ` 1 )"
S01 = "( SForm ` ( 0 + 1 ) )"
T0 = "( STerm ` 0 )"
BOUND = ["p", "q", "s", "x"]
CLASSES = ["A", "S", "T", "U", "V"]


def dvs(theorem):
    """Distinct variable lines for the bound variables used."""
    words = set(theorem["concl"].split())
    used = set(words)
    for st in theorem["steps"]:
        used.update(st[3].split())
    bv = [v for v in BOUND if v in used]
    cv = [v for v in CLASSES if v in words]
    out = []
    if len(bv) > 1:
        out.append("$d " + " ".join(bv) + " $.")
    for b in bv:
        for c in cv:
            out.append(f"$d {b} {c} $.")
    return out


def thm(label, text, concl_, steps):
    t = dict(label=label, lean=None, module=MOD, text=text, hyps=[],
             concl=concl_, steps=steps)
    t["dvlines"] = dvs(t)
    return t


def lvl1(c, a):
    """From ` a e. ( SForm `` 1 ) ` , ` a e. ( SForm `` ( 0 + 1 ) ) ` ."""
    P = c.P
    e1 = P.s("0p1e1", [], "|- ( 0 + 1 ) = 1")
    e2 = P.s("fveq2i", [e1], f"|- {S01} = {S1}")
    c.add("a1i", [e2], f"{S01} = {S1}")
    c.add("eleqtrrd", [f"{a} e. {S1}", f"{S01} = {S1}"], f"{a} e. {S01}")


def term1(c, u):
    """From ` u e. ( STerm `` 0 ) ` , ` u e. ( STerm `` 1 ) ` ."""
    P = c.P
    a = P.s("1nn0", [], "|- 1 e. NN0")
    b = P.s("elnn0uz", [], "|- ( 1 e. NN0 <-> 1 e. ( ZZ>= ` 0 ) )")
    d = P.s("mpbi", [a, b], "|- 1 e. ( ZZ>= ` 0 )")
    z = P.s("0nn0", [], "|- 0 e. NN0")
    m = P.s("stermmono", [], "|- ( ( 0 e. NN0 /\\ 1 e. ( ZZ>= ` 0 ) ) -> "
            f"{T0} C_ ( STerm ` 1 ) )")
    f = P.s("mp2an", [z, d, m], f"|- {T0} C_ ( STerm ` 1 )")
    c.add("a1i", [f], f"{T0} C_ ( STerm ` 1 )")
    c.add("sseldd", [f"{T0} C_ ( STerm ` 1 )", f"{u} e. {T0}"],
          f"{u} e. ( STerm ` 1 )")


def eqseq(c, X, e):
    """From ` e ` stating ` a = b ` and ` ( X u. { b } ) e. LKn ` , proves
    ` ( X u. { a } ) e. LKn ` ."""
    a, b = e.split(" = ")
    c.add("sneqd", [e], f"{{ {a} }} = {{ {b} }}")
    l, r = f"( {X} u. {{ {a} }} )", f"( {X} u. {{ {b} }} )"
    c.add("uneq2d", [f"{{ {a} }} = {{ {b} }}"], f"{l} = {r}")
    c.add("eqeltrd", [f"{l} = {r}", f"{r} e. LKn"], f"{l} e. LKn")
    return f"{l} e. LKn"


def prvnqlkal():
    P = Pf()
    parts = [f"S e. {F}", f"A e. {S1}", f"U e. {T0}"]
    H = conj(parts)
    al = "( A.n ` A )"
    pr = f"( S u. {{ {al} }} ) e. LKn"
    c = Ctx(P, f"( {H} /\\ {pr} )", parts=[H, pr])
    c.split(H)
    lvl1(c, "A")
    B = "( 0 ( FSubst ` A ) U )"
    NB = f"( FNeg ` {B} )"
    C = "( 0 ( FSubst ` ( FNeg ` A ) ) U )"
    c.app("sformopsubstlw", [f"A e. {S01}", f"U e. {T0}"], f"{B} e. {S0}")
    term1(c, "U")
    c.cl("0nn0", "0 e. NN0")
    c.app("sfnegopsubst", [f"A e. {S1}", "U e. ( STerm ` 1 )", "0 e. NN0"],
          f"{C} = {NB}")
    pr2 = f"{{ {B} , {NB} }}"
    c.app("lknid", [f"{B} e. {S0}"], f"{pr2} e. LKn")
    dp = P.s("df-pr", [], f"|- {pr2} = ( {{ {B} }} u. {{ {NB} }} )")
    c.add("a1i", [P.s("eqcomi", [dp],
          f"|- ( {{ {B} }} u. {{ {NB} }} ) = {pr2}")],
          f"( {{ {B} }} u. {{ {NB} }} ) = {pr2}")
    c.add("eqeltrd", [f"( {{ {B} }} u. {{ {NB} }} ) = {pr2}",
                      f"{pr2} e. LKn"], f"( {{ {B} }} u. {{ {NB} }} ) e. LKn")
    eqseq(c, f"{{ {B} }}", f"{C} = {NB}")
    c.app("sfnegcl", [f"A e. {S1}"], f"( FNeg ` A ) e. {S1}")
    ex = "( E.n ` ( FNeg ` A ) )"
    mp(c, "lknexn", [inf(c, f"{{ {B} }}"), f"( FNeg ` A ) e. {S1}",
                     f"U e. {T0}"],
       [f"( {{ {B} }} u. {{ {C} }} ) e. LKn"],
       f"( {{ {B} }} u. {{ {ex} }} ) e. LKn")
    c.cl("sformss", f"{S1} C_ NN0")
    c.add("sseldd", [f"{S1} C_ NN0", f"A e. {S1}"], "A e. NN0")
    na = f"( FNeg ` {al} )"
    c.app("fnegal", ["A e. NN0"], f"{na} = {ex}")
    eqseq(c, f"{{ {B} }}", f"{na} = {ex}")
    bi = f"( {al} e. {S0} <-> A e. {S01} )"
    c.app("sformaln", ["0 e. NN0", "A e. NN0"], bi)
    c.add("mpbird", [f"A e. {S01}", bi], f"{al} e. {S0}")
    out = f"( S u. {{ {B} }} ) e. LKn"
    mp(c, "lkncut", [f"S e. {F}", f"{{ {B} }} e. {F}", f"{al} e. {S0}"],
       [pr, f"( {{ {B} }} u. {{ {na} }} ) e. LKn"], out)
    stmt = f"|- ( {H} -> ( {pr} -> {out} ) )"
    P.s("ex", [c.get(out)], stmt)
    return thm(
        "prvnqlkal",
        "Universal instantiation for sequents:  a universally quantified "
        "formula in a derivable sequent can be replaced by its instance at "
        "any closed term.  Cut with the sequent of the instance and the "
        "existential of the negation, which is derived from an identity "
        "sequent by ~ lknexn , using ~ sfnegopsubst and ~ fnegal .",
        stmt, P.steps)


def unprv(c, T, A, prem):
    """From the fact ` T |-n A ` , the context of a finite ` q C_ T ` with
    the derivable sequent ` ( ( FNeg " q ) u. { A } ) ` ."""
    P = c.P
    relex(P, c, T, A)
    bi, b0 = prvbi(c, T, A)
    c.add("mpbid", [prem, bi], b0)
    b1 = sub(b0, "s", "q")
    _, e = weq(P, "s = q", parse(b0)[4], "s", "q")
    cb = P.s("cbvrexvw", [e], f"|- ( {b0} <-> {b1} )")
    c.add("sylib", [b0, cb], b1)
    q1 = txt(parse(b1)[4])
    c1 = c.sub(f"q e. ( ~P {T} i^i Fin )").sub(q1)
    c1.unfpw("q", T)
    return c1, b1, q1


def reprv(c, c1, H, T, B, bset, b1):
    """Closes the proof of ` T |-n B ` from the sequent fact in ` c1 ` ."""
    P = c.P
    body = rexat(c1, T, B, "q")
    c1.cl(bset, f"{B} e. _V")
    bi2, _ = prvbi(c1, T, B)
    goal = f"{T} |-n {B}"
    c1.add("mpbird", [body, bi2], goal)
    P.s("r19.29a", [c1.get(goal), c.get(b1)], f"|- ( {H} -> {goal} )")
    return goal


def prvnqinst(label, text, ref, A_, B, bset):
    P = Pf()
    parts = [f"A e. {S1}", f"U e. {T0}", f"T |-n {A_}"]
    H = conj(parts)
    c = Ctx(P, H, parts=parts)
    c1, b1, q1 = unprv(c, "T", A_, f"T |-n {A_}")
    nq = negfin(c1, "q", A_)
    mp(c1, ref, [f"{nq} e. {F}", f"A e. {S1}", f"U e. {T0}"], [q1],
       f"( {nq} u. {{ {B} }} ) e. LKn")
    goal = reprv(c, c1, H, "T", B, bset, b1)
    return thm(label, text, f"|- ( {H} -> {goal} )", P.steps)


def negfin(c, x, form):
    """From ` ( ( FNeg " x ) u. { form } ) e. LKn ` and ` x e. Fin ` ,
    ` ( FNeg " x ) e. F ` ."""
    nx = f'( FNeg " {x} )'
    seq = f"( {nx} u. {{ {form} }} )"
    c.app("lknsf", [f"{seq} e. LKn"], f"{seq} C_ {S0}")
    c.cl("ssun1", f"{nx} C_ {seq}")
    c.add("sstrd", [f"{nx} C_ {seq}", f"{seq} C_ {S0}"], f"{nx} C_ {S0}")
    c.cl("fnegfn", "FNeg Fn NN0")
    c.app("fnfun", ["FNeg Fn NN0"], "Fun FNeg")
    c.app("imafi", ["Fun FNeg", f"{x} e. Fin"], f"{nx} e. Fin")
    c.fpw(nx, S0)
    return nx


SENT = f"{{ p e. {S0} | ( FSh ` p ) = p }}"


def prvnqsentsh():
    P = Pf()
    H = "S C_ Sentn"
    c = Ctx(P, H, parts=[H])
    d = P.s("df-sentn", [], f"|- Sentn = {SENT}")
    r = P.s("ssrab2", [], f"|- {SENT} C_ {S0}")
    e = P.s("eqsstri", [d, r], f"|- Sentn C_ {S0}")
    c.add("a1i", [e], f"Sentn C_ {S0}")
    c.add("sstrd", [H, f"Sentn C_ {S0}"], f"S C_ {S0}")
    c.cl("sformss", f"{S0} C_ NN0")
    c.add("sstrd", [f"S C_ {S0}", f"{S0} C_ NN0"], "S C_ NN0")
    c.cl("fnegfn", "FNeg Fn NN0")
    c.cl("fshfn", "FSh Fn NN0")
    Y = '( FNeg " S )'
    c1 = c.sub(f"x e. {Y}")
    ex = "E. p e. S ( FNeg ` p ) = x"
    bi = f"( x e. {Y} <-> {ex} )"
    c1.app("fvelimab", ["FNeg Fn NN0", "S C_ NN0"], bi)
    c1.add("mpbid", [f"x e. {Y}", bi], ex)
    c2 = c1.sub("p e. S").sub("( FNeg ` p ) = x")
    c2.add("sseldd", [H, "p e. S"], "p e. Sentn")
    cj = f"( p e. {S0} /\\ ( FSh ` p ) = p )"
    b1 = P.s("eleq2i", [d], f"|- ( p e. Sentn <-> p e. {SENT} )")
    b2 = P.s("rabid", [], f"|- ( p e. {SENT} <-> {cj} )")
    b3 = P.s("bitri", [b1, b2], f"|- ( p e. Sentn <-> {cj} )")
    c2.add("sylib", ["p e. Sentn", b3], cj)
    c2.split(cj)
    np = "( FNeg ` p )"
    c2.app("sfnegcl", [f"p e. {S0}"], f"{np} e. {S0}")
    c2.add("eqeltrrd", [f"{np} = x", f"{np} e. {S0}"], f"x e. {S0}")
    l = f"( FSh ` {np} )"
    c2.app("sfnegopsh", [f"p e. {S0}"], f"{l} = ( FNeg ` ( FSh ` p ) )")
    c2.add("fveq2d", ["( FSh ` p ) = p"], f"( FNeg ` ( FSh ` p ) ) = {np}")
    c2.add("eqtrd", [f"{l} = ( FNeg ` ( FSh ` p ) )",
                     f"( FNeg ` ( FSh ` p ) ) = {np}"], f"{l} = {np}")
    c2.add("fveq2d", [f"{np} = x"], f"{l} = ( FSh ` x )")
    c2.add("eqtr3d", [f"{l} = ( FSh ` x )", f"{l} = {np}"],
           f"( FSh ` x ) = {np}")
    c2.add("eqtrd", [f"( FSh ` x ) = {np}", f"{np} = x"], "( FSh ` x ) = x")
    for g in (f"x e. {S0}", "( FSh ` x ) = x"):
        n = P.s("r19.29a", [c2.get(g), c1.get(ex)], f"|- ( {c1.s} -> {g} )")
        c1.facts[g] = n
    i = P.s("ex", [c1.get(f"x e. {S0}")],
            f"|- ( {H} -> ( x e. {Y} -> x e. {S0} ) )")
    c.facts[f"{Y} C_ {S0}"] = P.s("ssrdv", [i], f"|- ( {H} -> {Y} C_ {S0} )")
    c.add("sstrd", [f"{Y} C_ {S0}", f"{S0} C_ NN0"], f"{Y} C_ NN0")
    f1 = f"( FSh |` {Y} )"
    f2 = f"( _I |` {Y} )"
    c.app("fnssres", ["FSh Fn NN0", f"{Y} C_ NN0"], f"{f1} Fn {Y}")
    c.cl("fnresi", f"{f2} Fn {Y}")
    c1.app("fvres", [f"x e. {Y}"], f"( {f1} ` x ) = ( FSh ` x )")
    c1.app("fvresi", [f"x e. {Y}"], f"( {f2} ` x ) = x")
    c1.add("eqtrd", [f"( {f1} ` x ) = ( FSh ` x )", "( FSh ` x ) = x"],
           f"( {f1} ` x ) = x")
    c1.add("eqtr4d", [f"( {f1} ` x ) = x", f"( {f2} ` x ) = x"],
           f"( {f1} ` x ) = ( {f2} ` x )")
    c.facts[f"{f1} = {f2}"] = P.s(
        "eqfnfvd", [c.get(f"{f1} Fn {Y}"), c.get(f"{f2} Fn {Y}"),
                    c1.get(f"( {f1} ` x ) = ( {f2} ` x )")],
        f"|- ( {H} -> {f1} = {f2} )")
    c.add("rneqd", [f"{f1} = {f2}"], f"ran {f1} = ran {f2}")
    rr = P.s("rnresi", [], f"|- ran {f2} = {Y}")
    c.add("eqtrdi", [f"ran {f1} = ran {f2}", rr], f"ran {f1} = {Y}")
    di = P.s("df-ima", [], f'|- ( FSh " {Y} ) = ran {f1}')
    goal = f'( FSh " {Y} ) = {Y}'
    c.add("eqtrid", [di, f"ran {f1} = {Y}"], goal)
    return thm(
        "prvnqsentsh",
        "The negations of a set of sentences are fixed by the shift "
        "` FSh ` of free variables, by ~ sfnegopsh .",
        f"|- ( {H} -> {goal} )", P.steps)


def prvnqgen():
    P = Pf()
    G = "( 0 ( FSubst ` ( FSh ` A ) ) ( FVar ` 0 ) )"
    parts = ["T C_ Sentn", f"A e. {S1}", f"T |-n {G}"]
    H = conj(parts)
    c = Ctx(P, H, parts=parts)
    c1, b1, q1 = unprv(c, "T", G, f"T |-n {G}")
    c1.add("sstrd", ["q C_ T", "T C_ Sentn"], "q C_ Sentn")
    nq = '( FNeg " q )'
    c1.app("prvnqsentsh", ["q C_ Sentn"], f'( FSh " {nq} ) = {nq}')
    negfin(c1, "q", G)
    c1.add("uneq1d", [f'( FSh " {nq} ) = {nq}'],
           f'( ( FSh " {nq} ) u. {{ {G} }} ) = ( {nq} u. {{ {G} }} )')
    pr = f'( ( FSh " {nq} ) u. {{ {G} }} ) e. LKn'
    c1.add("eqeltrd", [f'( ( FSh " {nq} ) u. {{ {G} }} ) = '
                       f"( {nq} u. {{ {G} }} )", q1], pr)
    B = "( A.n ` A )"
    mp(c1, "lknal", [f"{nq} e. {F}", f"A e. {S1}"], [pr],
       f"( {nq} u. {{ {B} }} ) e. LKn")
    goal = reprv(c, c1, H, "T", B, "fvex", b1)
    return thm(
        "prvnqgen",
        "Generalization for a theory of sentences:  if the instance of "
        "` A ` at the fresh free variable zero, after shifting the free "
        "variables of ` A ` , is provable, then the universal closure "
        "` ( A.n `` A ) ` is provable.  The negated axioms used are "
        "sentences, so they are not changed by the shift of ~ lknal , by "
        "~ prvnqsentsh .", f"|- ( {H} -> {goal} )", P.steps)


def prvnqai2():
    P = Pf()
    uv = f"( U e. {T0} /\\ V e. {T0} )"
    AA = "( A.n ` ( A.n ` A ) )"
    S2 = "( SForm ` 2 )"
    parts = [f"A e. {S2}", uv, f"T |-n {AA}"]
    H = conj(parts)
    c = Ctx(P, H, parts=parts)
    c.split(uv)
    S11 = "( SForm ` ( 1 + 1 ) )"
    e1 = P.s("1p1e2", [], "|- ( 1 + 1 ) = 2")
    e2 = P.s("fveq2i", [e1], f"|- {S11} = {S2}")
    c.add("a1i", [e2], f"{S11} = {S2}")
    c.add("eleqtrrd", [f"A e. {S2}", f"{S11} = {S2}"], f"A e. {S11}")
    c.cl("sformss", f"{S2} C_ NN0")
    c.add("sseldd", [f"{S2} C_ NN0", f"A e. {S2}"], "A e. NN0")
    c.cl("1nn0", "1 e. NN0")
    al = "( A.n ` A )"
    bi = f"( {al} e. {S1} <-> A e. {S11} )"
    c.app("sformaln", ["1 e. NN0", "A e. NN0"], bi)
    c.add("mpbird", [f"A e. {S11}", bi], f"{al} e. {S1}")
    X = f"( 0 ( FSubst ` {al} ) U )"
    c.app("prvnqai", [f"{al} e. {S1}", f"U e. {T0}", f"T |-n {AA}"],
          f"T |-n {X}")
    TU = "( TBSh ` U )"
    c.app("stermoptbshcl", [f"U e. {T0}"], f"{TU} e. ( STerm ` ( 0 + 1 ) )")
    t1 = P.s("0p1e1", [], "|- ( 0 + 1 ) = 1")
    t2 = P.s("fveq2i", [t1], "|- ( STerm ` ( 0 + 1 ) ) = ( STerm ` 1 )")
    c.add("a1i", [t2], "( STerm ` ( 0 + 1 ) ) = ( STerm ` 1 )")
    c.add("eleqtrd", [f"{TU} e. ( STerm ` ( 0 + 1 ) )",
                      "( STerm ` ( 0 + 1 ) ) = ( STerm ` 1 )"],
          f"{TU} e. ( STerm ` 1 )")
    W = f"( 1 ( FSubst ` A ) {TU} )"
    W0 = f"( ( 0 + 1 ) ( FSubst ` A ) {TU} )"
    c.app("sformopsubstlw", [f"A e. {S11}", f"{TU} e. ( STerm ` 1 )"],
          f"{W} e. {S1}")
    c.cl("sformss", f"{S1} C_ NN0")
    c.add("sseldd", [f"{S1} C_ NN0", f"{W} e. {S1}"], f"{W} e. NN0")
    t3 = P.s("oveq1i", [t1], f"|- {W0} = {W}")
    c.add("a1i", [t3], f"{W0} = {W}")
    c.add("eqeltrd", [f"{W0} = {W}", f"{W} e. NN0"], f"{W0} e. NN0")
    c.cl("0nn0", "0 e. NN0")
    c.app("stermelnn0", [f"U e. {T0}"], "U e. NN0")
    c.add("jca", ["0 e. NN0", "U e. NN0"], "( 0 e. NN0 /\\ U e. NN0 )")
    c.app("fsubstal", ["( 0 e. NN0 /\\ U e. NN0 )", "A e. NN0",
                       f"{W0} e. NN0"], f"{X} = ( A.n ` {W0} )")
    c.add("fveq2d", [f"{W0} = {W}"], f"( A.n ` {W0} ) = ( A.n ` {W} )")
    c.add("eqtrd", [f"{X} = ( A.n ` {W0} )",
                    f"( A.n ` {W0} ) = ( A.n ` {W} )"],
          f"{X} = ( A.n ` {W} )")
    bb = f"( T |-n {X} <-> T |-n ( A.n ` {W} ) )"
    c.add("breq2d", [f"{X} = ( A.n ` {W} )"], bb)
    c.add("mpbid", [f"T |-n {X}", bb], f"T |-n ( A.n ` {W} )")
    goal = f"T |-n ( 0 ( FSubst ` {W} ) V )"
    c.app("prvnqai", [f"{W} e. {S1}", f"V e. {T0}",
                      f"T |-n ( A.n ` {W} )"], goal)
    return thm(
        "prvnqai2",
        "Universal instantiation of two leading universal quantifiers at "
        "the closed terms ` U ` and ` V ` .  By ~ fsubstal , the first "
        "instantiation substitutes ` ( TBSh `` U ) ` for the bound variable "
        "of index one; the second instantiation substitutes ` V ` for "
        "index zero.  Two applications of ~ prvnqai .",
        f"|- ( {H} -> {goal} )", P.steps)


ALL = [
    sfnegopsh(), sfnegopsubst(), prvnqlkal(),
    prvnqinst(
        "prvnqai",
        "Universal instantiation for provability:  if ` ( A.n `` A ) ` is "
        "provable from ` T ` , so is its instance at any closed term "
        "` U ` , by ~ prvnqlkal .", "prvnqlkal", "( A.n ` A )",
        "( 0 ( FSubst ` A ) U )", "ovex"),
    prvnqinst(
        "prvnqei",
        "Existential introduction for provability:  if an instance of "
        "` A ` at a closed term ` U ` is provable from ` T ` , so is "
        "` ( E.n `` A ) ` , by ~ lknexn .", "lknexn",
        "( 0 ( FSubst ` A ) U )", "( E.n ` A )", "fvex"),
    prvnqsentsh(), prvnqgen(), prvnqai2(),
]
