"""Sigma-1 completeness of Cobham's theory ` R0n ` :  for every Sigma-1
formula ` A ` (of any level) without free variables and every assignment
` e ` of natural numbers to its bound variables, if the standard model
satisfies ` A ` under ` e ` then ` R0n ` proves the numeral instance of
` A ` .  Proved by the rule induction ~ sigma1nind2 , with the bounded
case ~ rzndcomp , and one lemma for each other rule; the unbounded
existential quantifier is proved from a witness with ~ prvnqei .  Then the
consequences for sentences:  ` R0n ` (and every theory extending it) proves
every true Sigma-1 sentence, and with soundness ` R0n ` proves exactly the
true Sigma-1 sentences."""
import agent_gd0c as D0
import agent_ghi as GH
import agent_gs1p as S1
from agent_gr0p import LEM, split_top, eq, chain
from agent_gs1p import W, M, D, BV, emap, stdmap, rw, lift_
from agent_gd0c import (pw, rd, subeq, spec1, spec2, start, ex, rr, numf,
                        SAT, INST, TP, ne_, QAL, QEX, S0, S0T, TBC)
from agent_glk import Pf

AUTHOR = "opus"
LIBRARY = "the Foundation library for Lean"

ALL = []
LV0 = "( 0 + 1 )"


def ALLS(a, e="e", g="g"):
    return f"A. {e} e. {M} A. {g} e. {M} {TP(a, e, g)}"


def SS(a):
    return f"( ( FSh ` {a} ) = {a} -> {ALLS(a)} )"


RS = f"{{ <. m , f >. | {SS('f')} }}"
G = f"( {RS} i^i Sigma1n )"


def thm(label, text, concl, steps):
    t = dict(label=label, lean=None, module=None, text=text, hyps=[],
             concl=concl, steps=steps)
    t["dvlines"] = D0.dvs(t)
    ALL.append(t)
    LEM[label] = concl[3:]
    return t


def gen(P, H, c, A, body):
    """The case lemma frame:  ` body ` proves ` TP ( A , a , b ) ` in a
    context with ` ( FSh `` A ) = A ` and ` a , b e. ( NN0 ^m NN0 ) ` ;
    returns the conclusion ` ( H -> SS ( A ) ) ` ."""
    c1 = c.sub(f"( FSh ` {A} ) = {A}")
    c2 = c1.sub(f"( a e. {M} /\\ b e. {M} )")
    c2.splitall(f"( a e. {M} /\\ b e. {M} )")
    c2.th("elmapi", A="a", B="NN0", C="NN0")
    goal = body(c1, c2)
    assert goal == TP(A, "a", "b"), goal
    ab = ALLS(A, "a", "b")
    s = P.s("ralrimivva", [c2.get(goal)], f"|- ( {c1.s} -> {ab} )")
    _, h1 = subeq(P, TP(A, "a", "b"), "a", "e")
    _, h2 = subeq(P, TP(A, "e", "b"), "b", "g")
    cb = P.s("cbvral2vw", [h1, h2], f"|- ( {ab} <-> {ALLS(A)} )")
    s2 = P.s("sylib", [s, cb], f"|- ( {c1.s} -> {ALLS(A)} )")
    concl = f"|- ( {H} -> {SS(A)} )"
    P.s("ex", [s2], concl)
    return concl


def lvl1(c, x):
    """From ` x e. ( SForm `` ( 0 + 1 ) ) ` , ` x e. ( SForm `` 1 ) ` ."""
    c.cl("0p1e1", "( 0 + 1 ) = 1")
    f = eq(f"( SForm ` {LV0} )", "( SForm ` 1 )")
    c.add("fveq2d", ["( 0 + 1 ) = 1"], f)
    c.add("eleqtrd", [f"{x} e. ( SForm ` {LV0} )", f],
          f"{x} e. ( SForm ` 1 )")


# 1. The case lemmas.

def d0():
    P, H, c = start(["N Delta0n A"])

    def body(c1, c2):
        c2.splitall(c2.th("rzndcomp", N="N", A="A", E="a", F="b"))
        return TP("A", "a", "b")

    concl = gen(P, H, c, "A", body)
    return thm(
        "rznsgd0",
        "Sigma-1 completeness of ` R0n ` for a bounded formula:  a bounded "
        "formula without free variables that is true under ` e ` has a "
        "provable numeral instance, by ~ rzndcomp .",
        concl, P.steps)


def binc(op):
    nm = "an" if op == "/\\n" else "or"
    con = "/\\" if op == "/\\n" else "\\/"
    parts = ["( N Sigma1n P /\\ " + SS("P") + " )",
             "( N Sigma1n Q /\\ " + SS("Q") + " )"]
    P, H, c = start(parts)
    for x in ("P", "Q"):
        c.splitall(c.th("sigma1nsf", N="N", A=x))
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
            c1.add("mpd", [f"( FSh ` {x} ) = {x}", SS(x)], ALLS(x))
            spec2(c2, ALLS(x), "a", "b")
        numf(c2, "a")
        stdmap(c2, "a", "b")
        Sa = ne_("a")
        I = {}
        for x in ("P", "Q"):
            I[x] = INST(x, "a")
            c2.th("frewncl", A=x, N="N", S=Sa, M="0")
            c2.nn0(I[x])
        IP, IQ = I["P"], I["Q"]
        e = c2.th("frewn" + nm, S=Sa, A="P", B="Q")
        bi = c2.th("satn" + nm + "b", W=W, V="_V", A="P", C="Q", B="a",
                   F="b")
        SA, SP, SQ = (SAT("a", x, "b") for x in (A, "P", "Q"))
        GT = f"R0n |-n {INST(A, 'a')}"
        c2.cl("rznex", "R0n e. _V")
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
        return ex(c2, c3, GT)

    concl = gen(P, H, c, A, body)
    word = "conjunction" if op == "/\\n" else "disjunction"
    return thm(
        f"rznsg{nm}",
        f"Sigma-1 completeness of ` R0n ` for a {word}:  the parts have no "
        f"free variables when the {word} has none, by ~ fc{nm}eq , and the "
        "proofs of the true parts combine, by ~ prvnlani , ~ eqthnpor1 and "
        "~ eqthnpor2 .",
        concl, P.steps)


def exq():
    parts = ["N e. NN0", f"( ( N + 1 ) Sigma1n P /\\ {SS('P')} )"]
    P, H, c = start(parts)
    c.splitall(c.th("sigma1nsf", N="( N + 1 )", A="P"))
    A = "( E.n ` P )"

    def body(c1, c2):
        c1.nn0("P")
        c1.th("sformopshcl", A="P", N="( N + 1 )")
        c1.nn0("( FSh ` P )")
        e1 = c1.th("fshex", A="P")
        s1 = eq("( E.n ` ( FSh ` P ) )", A)
        c1.add("eqtr3d", [e1, eq(f"( FSh ` {A} )", A)], s1)
        b1 = c1.th("fcexeq", A="( FSh ` P )", B="P")
        c1.add("mpbid", [s1, b1], "( FSh ` P ) = P")
        c1.add("mpd", ["( FSh ` P ) = P", SS("P")], ALLS("P"))
        numf(c2, "a")
        stdmap(c2, "a", "b")
        Sa = ne_("a")
        L = lift_(Sa)
        c2.th("frewnliftf", S=Sa, M="0")
        X = f"( ( FRewn ` P ) ` {L} )"
        c2.th("frewncl", A="P", N="( N + 1 )", S=L, M=LV0)
        lvl1(c2, X)
        c2.nn0(X)
        e = c2.th("frewnex", S=Sa, A="P")
        bi = c2.th("satnexb", W=W, V="_V", A="P", B="a", F="b", a="i")
        SA = SAT("a", A, "b")
        GT = f"R0n |-n {INST(A, 'a')}"
        c3 = c2.sub(SA)
        r = split_top(bi, "<->")[1]
        c3.add("mpbid", [SA, bi], r)
        c3.splitall(r)
        REX = split_top(r, "/\\")[1]
        n = pw(REX)
        dom, sp = rd(n[2]), rd(n[3])
        ci = c3.sub(f"i e. {dom}")
        sb = P.s("stdnbas", [], f"|- NN0 = {dom}")
        ci.add("eleqtrrdi", [f"i e. {dom}", sb], "i e. NN0")
        cj = ci.sub(sp)
        va = "( i Consn a )"
        cj.th("consncl", A="i", X="NN0", B="a")
        tp = spec2(cj, ALLS("P"), va, "b")
        cj.add("mpd", [sp, tp], f"R0n |-n {INST('P', va)}")
        en = cj.th("rzndnumcons", A="i", E="a")
        ni = "( Numn ` i )"
        Sv = f"( {ni} Consn {Sa} )"
        f = eq(INST("P", va), f"( ( FRewn ` P ) ` {Sv} )")
        cj.add("fveq2d", [en], f)
        pv = f"R0n |-n ( ( FRewn ` P ) ` {Sv} )"
        cj.add("breqtrd", [f"R0n |-n {INST('P', va)}", f], pv)
        cj.need(f"{ni} e. {S0T}")
        xi = cj.th("frewnxinst", A="P", N="( N + 1 )", S=Sa, W=ni)
        cj.add("breqtrrd", [pv, xi],
               f"R0n |-n ( 0 ( FSubst ` {X} ) {ni} )")
        q = cj.th("prvnqei", A=X, U=ni, T="R0n")
        cj.add("breqtrrd", [q, e], GT)
        imp = ex(ci, cj, GT)
        im2 = f"( {REX} -> {GT} )"
        c3.facts[im2] = P.s("rexlimdva", [ci.get(imp)],
                            f"|- ( {c3.s} -> {im2} )")
        c3.add("mpd", [REX, im2], GT)
        return ex(c2, c3, GT)

    concl = gen(P, H, c, A, body)
    return thm(
        "rznsgex",
        "Sigma-1 completeness of ` R0n ` for an unbounded existential "
        "quantifier:  if the body has the completeness property, then a "
        "true existential statement is proved from the proof of the body "
        "at the numeral of a witness, by ~ rzndnumcons , ~ frewnxinst and "
        "~ prvnqei .",
        concl, P.steps)


def inst_at(cx, v):
    """For ` v e. NN0 ` and the truth of ` P ` at ` ( v Consn a ) ` , the
    proof of the instance with the shape used by ~ rzndall and ~ rzndwit ."""
    va = f"( {v} Consn a )"
    cx.th("consncl", A=v, X="NN0", B="a")
    tp = spec2(cx, ALLS("P"), va, "b")
    cx.add("mpd", [SAT(va, "P", "b"), tp], f"R0n |-n {INST('P', va)}")
    e = cx.th("rzndnumcons", A=v, E="a")
    Sv = f"( ( Numn ` {v} ) Consn {ne_('a')} )"
    f = eq(INST("P", va), f"( ( FRewn ` P ) ` {Sv} )")
    cx.add("fveq2d", [e], f)
    tgt = f"R0n |-n ( ( FRewn ` P ) ` {Sv} )"
    cx.add("breqtrd", [f"R0n |-n {INST('P', va)}", f], tgt)
    return tgt


def bq(kind):
    rel, con, q = {"al": ("-.<n", "\\/n", "A.n"),
                   "ex": ("<n", "/\\n", "E.n")}[kind]
    QF = QAL if kind == "al" else QEX
    parts = ["A e. ( STerm ` N )",
             f"( ( N + 1 ) Sigma1n P /\\ {SS('P')} )"]
    P, H, c = start(parts)
    c.th("stermdm", A="A", N="N")
    c.splitall(c.th("sigma1nsf", N="( N + 1 )", A="P"))
    at, body = S1.bodycl(c, kind)
    Q = f"( {q} ` {body} )"
    assert Q == QF("A", "P")
    TB = "( TBSh ` A )"
    nm = kind
    cn, an = ("or", "nlt") if kind == "al" else ("an", "lt")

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
        c1.add("mpd", ["( FSh ` P ) = P", SS("P")], ALLS("P"))
        numf(c2, "a")
        stdmap(c2, "a", "b")
        c2.splitall(c2.th("rzndgnd", E="a", A="A", N="N"))
        K = S1.valnn0(c2, "a", "A", "b", "N")
        c2.th("rzndgnum", E="a", F="b", A="A", N="N")
        sem = c2.th("rznsalsat" if kind == "al" else "rznsexsat", E="a",
                    F="b", A="A", N="N", P="P")
        SA = SAT("a", Q, "b")
        QQ = split_top(sem, "<->")[1]
        GT = f"R0n |-n {INST(Q, 'a')}"
        c3 = c2.sub(SA)
        c3.add("mpbid", [SA, sem], QQ)
        if kind == "al":
            lw = "( 0 ..^ " + K + " )"
            cx = c3.sub(f"x e. {lw}")
            cx.th("elfzonn0", K="x", N=K)
            cx.th("elfzolt2", K="x", M="0", N=K)
            im = spec1(cx, QQ, "x")
            h, r = split_top(im, "->")
            cx.add("mpd", [h, im], r)
            rr(cx, inst_at(cx, "x"), "x", lw)
            g = c3.th("rzndall", E="a", A="A", N="N", K=K, B="P")
        else:
            n = pw(QQ)
            lt, sp = rd(n[3][1]), rd(n[3][2])
            ci = c3.sub("i e. NN0")
            cj = ci.sub(f"( {lt} /\\ {sp} )")
            cj.splitall(f"( {lt} /\\ {sp} )")
            inst_at(cj, "i")
            g = cj.th("rzndwit", E="a", A="A", N="N", B="P", K=K, I="i")
            ex(ci, cj, GT)
            imp = f"( {QQ} -> {GT} )"
            c3.facts[imp] = P.s("rexlimdva", [ci.get(f"( ( {lt} /\\ {sp} ) "
                                f"-> {GT} )")], f"|- ( {c3.s} -> {imp} )")
            c3.add("mpd", [QQ, imp], GT)
        assert g == GT, (g, GT)
        return ex(c2, c3, GT)

    concl = gen(P, H, c, Q, body_)
    word = "universal" if kind == "al" else "existential"
    return thm(
        f"rznsg{'bal' if kind == 'al' else 'bex'}",
        f"Sigma-1 completeness of ` R0n ` for a bounded {word} quantifier "
        "whose body has the completeness property:  the bound and the body "
        "have no free variables when the formula has none, and the true "
        "formula is proved by ~ "
        f"{'rzndall' if kind == 'al' else 'rzndwit'} , with the semantics "
        f"of ~ {'rznsalsat' if kind == 'al' else 'rznsexsat'} .",
        concl, P.steps)


# 2. The rule induction.

MEM = f"<. N , A >. e. {G}"
M1 = f"<. N , A >. e. {RS}"
M2 = "<. N , A >. e. Sigma1n"
BR = "|- ( N Sigma1n A <-> <. N , A >. e. Sigma1n )"


def rel_():
    P = Pf()
    h1 = P.s("biidd", [], f"|- ( m = N -> ( {SS('f')} <-> {SS('f')} ) )")
    _, h2 = subeq(P, SS("f"), "f", "A")
    concl = (f"|- ( ( N e. V /\\ A e. U ) -> ( {M1} <-> {SS('A')} ) )")
    P.s("opelopabg", [h1, h2], concl)
    return thm(
        "rznsgrel",
        "Membership in the class of pairs of a level and a formula with "
        "the Sigma-1 completeness property of ` R0n ` :  if the formula has "
        "no free variables, then for all assignments ` e ` of its bound "
        "variables and ` g ` of its free variables, it is proved when true "
        "under ` e ` in the standard model.",
        concl, P.steps)


def sets(c):
    r = c.P.s("sigma1nrel", [], "|- Rel Sigma1n")
    x = c.P.s("brrelex12i", [r], "|- ( N Sigma1n A -> ( N e. _V /\\ "
              "A e. _V ) )")
    c.add("syl", ["N Sigma1n A", x], "( N e. _V /\\ A e. _V )")


def gin():
    parts = ["N Sigma1n A", SS("A")]
    P, H, c = start(parts)
    sets(c)
    bi = c.th("rznsgrel", N="N", A="A", V="_V", U="_V")
    c.add("mpbird", [SS("A"), bi], M1)
    b2 = P.s("df-br", [], BR)
    c.add("sylib", ["N Sigma1n A", b2], M2)
    cj = f"( {M1} /\\ {M2} )"
    c.add("jca", [M1, M2], cj)
    el = P.s("elin", [], f"|- ( {MEM} <-> {cj} )")
    c.add("sylibr", [cj, el], MEM)
    return thm(
        "rznsggin",
        "A Sigma-1 formula with the completeness property is in the class "
        "used for the rule induction ~ sigma1nind2 .",
        f"|- ( {H} -> {MEM} )", P.steps)


def gout():
    P, H, c = start([MEM])
    cj = f"( {M1} /\\ {M2} )"
    el = P.s("elin", [], f"|- ( {MEM} <-> {cj} )")
    c.add("sylib", [MEM, el], cj)
    c.splitall(cj)
    b2 = P.s("df-br", [], BR)
    c.add("sylibr", [M2, b2], "N Sigma1n A")
    sets(c)
    bi = c.th("rznsgrel", N="N", A="A", V="_V", U="_V")
    c.add("mpbid", [M1, bi], SS("A"))
    goal = f"( N Sigma1n A /\\ {SS('A')} )"
    c.add("jca", ["N Sigma1n A", SS("A")], goal)
    return thm(
        "rznsggout",
        "A member of the class used for the rule induction ~ sigma1nind2 "
        "is a Sigma-1 formula with the completeness property.",
        f"|- ( {H} -> {goal} )", P.steps)


def cbs():
    def leafin(c, n, Q, leaf):
        assert leaf == f"<. {n} , {Q} >. e. {G}", leaf
        c.app("rznsggin", [f"{n} Sigma1n {Q}", SS(Q)], leaf)

    def out(c, n, p):
        cj = f"( {n} Sigma1n {p} /\\ {SS(p)} )"
        if not c.has(cj):
            c.app("rznsggout", [f"<. {n} , {p} >. e. {G}"], cj)
            c.add("simpld", [cj], f"{n} Sigma1n {p}")
        return cj

    def s1(c, goal):
        c.app("sigma1nd0", ["n Delta0n p"], "n Sigma1n p")
        c.app("rznsgd0", ["n Delta0n p"], SS("p"))
        leafin(c, "n", "p", goal)

    def s2(c, goal):
        cp = out(c, "( n + 1 )", "p")
        Q = "( E.n ` p )"
        c.app("sigma1nexn", ["n e. NN0", "( n + 1 ) Sigma1n p"],
              f"n Sigma1n {Q}")
        c.app("rznsgex", ["n e. NN0", cp], SS(Q))
        leafin(c, "n", Q, goal)

    def bin_(c, leaves):
        cp, cq = out(c, "n", "p"), out(c, "n", "q")
        for op, nm, leaf in (("/\\n", "an", leaves[0]),
                             ("\\/n", "or", leaves[1])):
            Q = f"( p {op} q )"
            c.app("sigma1n" + nm, ["n Sigma1n p", "n Sigma1n q"],
                  f"n Sigma1n {Q}")
            c.app("rznsg" + nm, [cp, cq], SS(Q))
            leafin(c, "n", Q, leaf)

    def bq_(c, leaves):
        cp = out(c, "( n + 1 )", "p")
        tt = "t e. ( STerm ` n )"
        for nm, F, leaf in (("bal", QAL, leaves[0]),
                            ("bex", QEX, leaves[1])):
            Q = F("t", "p")
            c.app("sigma1n" + nm, [tt, "( n + 1 ) Sigma1n p"],
                  f"n Sigma1n {Q}")
            c.app("rznsg" + nm, [tt, cp], SS(Q))
            leafin(c, "n", Q, leaf)

    return dict(s1=s1, s2=s2, bin=bin_, bq=bq_)


def clos():
    P = Pf()
    ph = GH.closure(P, "s", G, cbs())
    return thm(
        "rznsgcl",
        "The Sigma-1 formulas with the completeness property of ` R0n ` "
        "satisfy the closure condition of the rule induction "
        "~ sigma1nind2 , by the case lemmas ~ rznsgd0 , ~ rznsgex , "
        "~ rznsgan , ~ rznsgor , ~ rznsgbal and ~ rznsgbex .",
        f"|- {ph}", P.steps)


def ind():
    P, H, c = start(["N Sigma1n A"])
    ph = GH.phi("s", G)
    a = P.s("rznsgcl", [], f"|- {ph}")
    b = P.s("sigma1nind2", [], f"|- ( {ph} -> Sigma1n C_ {RS} )")
    ss = P.s("ax-mp", [a, b], f"|- Sigma1n C_ {RS}")
    b2 = P.s("df-br", [], BR)
    c.add("sylib", ["N Sigma1n A", b2], M2)
    s2 = P.s("sseli", [ss], f"|- ( {M2} -> {M1} )")
    c.add("syl", [M2, s2], M1)
    sets(c)
    bi = c.th("rznsgrel", N="N", A="A", V="_V", U="_V")
    c.add("mpbid", [M1, bi], SS("A"))
    return thm(
        "rznsgind",
        "Sigma-1 completeness of ` R0n ` , as in the Foundation library for "
        "Lean:  for a Sigma-1 formula ` A ` without free variables and all "
        "assignments ` e ` , ` g ` , if the standard model satisfies ` A ` "
        "under ` e ` then ` R0n ` proves the numeral instance of ` A ` by "
        "` e ` .  Proved by the rule induction ~ sigma1nind2 with "
        "~ rznsgcl .",
        f"|- ( N Sigma1n A -> {SS('A')} )", P.steps)


def comp():
    parts = ["N Sigma1n A", "( FSh ` A ) = A", f"( E e. {M} /\\ F e. {M} )"]
    P, H, c = start(parts)
    c.th("rznsgind", N="N", A="A")
    c.add("mpd", ["( FSh ` A ) = A", SS("A")], ALLS("A"))
    goal = spec2(c, ALLS("A"), "E", "F")
    return thm(
        "rznsgcomp",
        "Sigma-1 completeness of ` R0n ` for given assignments:  if a "
        "Sigma-1 formula ` A ` without free variables is true in the "
        "standard model with ` E ` as the bound assignment, then ` R0n ` "
        "proves its numeral instance.  Form of ~ rznsgind .",
        f"|- ( {H} -> {goal} )", P.steps)


# 3. Sentences.

MO = f"{W} |=n A"
SNT = "( 0 Sigma1n A /\\ ( FSh ` A ) = A )"


def snt():
    parts = ["0 Sigma1n A", "( FSh ` A ) = A"]
    P, H, c = start(parts)
    c.splitall(c.th("sigma1nsf", N="0", A="A"))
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
    ALf = split_top(bi, "<->")[1]
    c3 = c.sub(MO)
    c3.add("mpbid", [MO, bi], ALf)
    sa = spec1(c3, ALf, "Numn")
    tp = c3.th("rznsgcomp", N="0", A="A", E="Numn", F="Numn")
    c3.add("mpd", [sa, tp], f"R0n |-n {INST('A', 'Numn')}")
    goal = "R0n |-n A"
    c3.add("breqtrd", [f"R0n |-n {INST('A', 'Numn')}", ide], goal)
    ex(c, c3, goal)
    return thm(
        "rznsgsnt",
        "Sigma-1 completeness of ` R0n ` , as in the Foundation library for "
        "Lean:  every Sigma-1 sentence true in the standard model is "
        "provable in Cobham's theory ` R0n ` .  At level 0 the numeral "
        "instance is the sentence itself, by ~ prvnleidr .",
        f"|- ( {H} -> ( {MO} -> {goal} ) )", P.steps)


def sntt():
    parts = ["( R0n C_ T /\\ T e. V )", SNT]
    P, H, c = start(parts)
    c3 = c.sub(MO)
    im = c3.th("rznsgsnt", A="A")
    c3.add("mpd", [MO, im], "R0n |-n A")
    c3.th("prvnss", T="R0n", U="T", V="V", A="A")
    ex(c, c3, "T |-n A")
    return thm(
        "rznsgsntt",
        "Sigma-1 completeness for every theory ` T ` extending Cobham's "
        "theory ` R0n ` :  every Sigma-1 sentence true in the standard "
        "model is provable in ` T ` , by ~ rznsgsnt and ~ prvnss .",
        f"|- ( {H} -> ( {MO} -> T |-n A ) )", P.steps)


def sntb():
    P, H, c = start([SNT])
    c.cl("rznmsnd", f"( R0n |-n A -> {MO} )")
    c.th("rznsgsnt", A="A")
    goal = f"( R0n |-n A <-> {MO} )"
    c.add("impbid", [f"( R0n |-n A -> {MO} )", f"( {MO} -> R0n |-n A )"],
          goal)
    return thm(
        "rznsgsntb",
        "Cobham's theory ` R0n ` proves exactly the Sigma-1 sentences that "
        "are true in the standard model:  completeness ~ rznsgsnt and "
        "soundness ~ rznmsnd .",
        f"|- ( {H} -> {goal} )", P.steps)


# 4. Numeral instances of formulas of level 1.

def inst1():
    parts = ["( 1 Sigma1n A /\\ ( FSh ` A ) = A )", "K e. NN0"]
    P, H, c = start(parts)
    c.splitall(c.th("sigma1nsf", N="1", A="A"))
    E = "( NN0 X. { K } )"
    NK = "( Numn ` K )"
    I = f"( 0 ( FSubst ` A ) {NK} )"
    c.th("fconst6g", B="K", C="NN0", A="NN0")
    emap(c, E)
    stdmap(c, E)
    c.cl("numnf", "Numn : NN0 --> NN0")
    c.app("ffn", ["Numn : NN0 --> NN0"], "Numn Fn NN0")
    e1 = c.th("fcoconst", F="Numn", X="NN0", Y="K", I="NN0")
    f1 = eq(INST("A", E), f"( ( FRewn ` A ) ` ( NN0 X. {{ {NK} }} ) )")
    c.add("fveq2d", [e1], f1)
    c.need(f"{NK} e. {S0T}")
    e2 = c.th("prvnlefsb", A="A", U=NK)
    ie = eq(INST("A", E), I)
    c.add("eqtr4d", [f1, e2], ie)
    # The instance is a sentence.
    c.th("rznsnumf", E=E)
    c.th("frewncl", A="A", N="1", S=ne_(E), M="0")
    c.add("eqeltrrd", [ie, f"{INST('A', E)} e. {S0}"], f"{I} e. {S0}")
    MI = f"{W} |=n {I}"
    PI = f"R0n |-n {I}"
    bi = c.th("satnimodn0", W=W, V="_V", A=I, B=E)
    ALf = split_top(bi, "<->")[1]
    c3 = c.sub(MI)
    c3.add("mpbid", [MI, bi], ALf)
    sa = spec1(c3, ALf, E)
    sat = c.th("frewnsnum", E=E, A="A", N="1", B=E, F=E)
    s1, s2 = split_top(sat, "<->")
    f2 = eq(f"( ( Satn ` {W} ) ` {INST('A', E)} )",
            f"( ( Satn ` {W} ) ` {I} )")
    c.add("fveq2d", [ie], f2)
    b2 = f"( {s1} <-> {sa} )"
    c.add("breqd", [f2], b2)
    c3.add("mpbird", [sa, b2], s1)
    c3.add("mpbid", [s1, sat], s2)
    tp = c3.th("rznsgcomp", N="1", A="A", E=E, F=E)
    c3.add("mpd", [s2, tp], f"R0n |-n {INST('A', E)}")
    c3.add("breqtrd", [f"R0n |-n {INST('A', E)}", ie], PI)
    ex(c, c3, PI)
    c.cl("rznmsnd", f"( {PI} -> {MI} )")
    goal = f"( {MI} <-> {PI} )"
    c.add("impbid", [f"( {MI} -> {PI} )", f"( {PI} -> {MI} )"], goal)
    return thm(
        "rznsginst",
        "The instance of a Sigma-1 formula ` A ` of level 1 without free "
        "variables at the numeral of ` K ` is true in the standard model "
        "exactly when it is provable in ` R0n ` .  This is the form of "
        "Sigma-1 completeness used for representability.  Proved from "
        "~ rznsgcomp with the constant assignment ` K ` , by ~ prvnlefsb , "
        "~ frewnsnum and the soundness ~ rznmsnd .",
        f"|- ( {H} -> {goal} )", P.steps)


build_list = [d0, lambda: binc("/\\n"), lambda: binc("\\/n"), exq,
              lambda: bq("al"), lambda: bq("ex"), rel_, gin, gout, clos,
              ind, comp, snt, sntt, sntb, inst1]

if __name__ != "__main__":
    for fn in build_list:
        fn()
