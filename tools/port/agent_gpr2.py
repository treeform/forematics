"""Coded syntax is primitive recursive, formulas:  the formula constructors
in mapping form, the semiformula test, negation ` FNeg ` , the shift ` FSh ` ,
substitution ` FSubst ` and the numerals ` Numn ` are given by primitive
recursive functions, and the two facts used by the first incompleteness
theorem follow by composition.

The proof engine of agent_gpr1.py (parse, Pf, cong, prim, simp, evalif,
op_case, exists_gen, ...) is imported and extended with the formula
constructors.

Recursion with a changing level or parameter.  The semiformula test is a
function of the Cantor pair ` ( n NCPair p ) ` of the level and the formula;
under a quantifier it is called at ` ( ( n + 1 ) NCPair a ) ` , which is
smaller than ` ( n NCPair ( A.n `` a ) ) ` by ~ ncpairltsuc1 since
` ( a + 1 ) < ( A.n `` a ) ` ( ~ prsynfallt ), so course-of-values recursion
~ primreccov2 applies directly, as for ~ llcov .  Substitution is computed
from the triple of a depth ` D ` , the parameters and the formula:  the value
is the substitution at index ` ( K + D ) ` of the ` D ` -fold iterated shift
of the term, which is again an instance of ~ ncpairltsuc1 , as for ~ lscov ."""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import agent_gpr1 as g  # noqa: E402
from agent_gpr1 import (norm, parse, R, T_, toks, imp, split_imp,  # noqa
                        split_conj, _top, done, PRM, fvmap, simp, evalif,
                        find_looks, chain_eq, ifchain, exists_gen, from_hyp,
                        lookx, cov_s, pairval_thm, fmap_thm, TAGX, ARGX, FSTX,
                        SNDX, N1P, N2P, HN, FF, STF, MAC, FNS, OWN, rhs_of,
                        exists_thm, df_prim, mptop_thm, closed_prim)

AUTHOR = "opus"
del g.ALL[:]
ALL = g.ALL
T = g.T

# ---------------------------------------------------------------------------
# Engine extensions.
# ---------------------------------------------------------------------------
g.DIG.update({"6": "6nn0", "7": "7nn0", "8": "8nn0", "9": "9nn0",
              "T.n": "fctopnn0", "F.n": "fcbotnn0"})
g.NUMS |= {"6", "7", "8", "9"}
ATOMS = [("eq", "=n"), ("ne", "=/=n"), ("lt", "<n"), ("nlt", "-.<n")]
CONSTS = [("top", "T.n"), ("bot", "F.n")]
BINS = [("an", "/\\n"), ("or", "\\/n")]
QS = [("al", "A.n"), ("ex", "E.n")]
KINDS = ATOMS + CONSTS + BINS + QS          # in the order of the tags
TAG = {k: str(i) for i, (k, _) in enumerate(KINDS)}
SYM = dict(KINDS)
FOPS = {o: k for k, o in ATOMS + BINS}
FQS = {o: k for k, o in QS}
g.CONVAL.update({o: (f"fc{k}val", 2, TAG[k]) for k, o in ATOMS + BINS})
g.CONVAL.update({o: (f"fc{k}val", 1, TAG[k]) for k, o in QS})

_simp_top = g.simp_top


def simp_top2(pf, ctx, t):
    """Also decodes the constants ` T.n ` and ` F.n ` ."""
    if t[0] == "fv" and t[1] == "@CDEC" and t[2] in ("T.n", "F.n"):
        X = t[2]
        X2 = ("op", ("op", {"T.n": "4", "F.n": "5"}[X], "NPair", "0"), "+",
              "1")
        d = pf.a1i(ctx, pf.lem({"T.n": "df-topn0", "F.n": "df-botn0"}[X]))
        s1 = pf.add("fveq2d", [d], imp(ctx, f"{R(t)} = "
                                            f"{R(('fv', '@CDEC', X2))}"))
        st, t2 = _simp_top(pf, ctx, ("fv", "@CDEC", X2))
        return [s1] + st, t2
    return _simp_top(pf, ctx, t)


g.simp_top = simp_top2
_vex = g.vex


def vex2(pf, t):
    """Also ` C e. _V ` for the constants of ` DIG ` ."""
    if isinstance(t, str) and t in g.DIG and t not in ("0", "1"):
        n = pf.add(g.DIG[t], [], f"{t} e. NN0")
        return pf.add("elexi", [n], f"{t} e. _V")
    if isinstance(t, tuple) and t[0] == "if":
        return pf.add("ifex", [vex2(pf, t[2]), vex2(pf, t[3])],
                      f"{R(t)} e. _V")
    return _vex(pf, t)


g.vex = vex2


def simp2(pf, ctx, t):
    """As ~ simp of agent_gpr1.py, also inside iterations ` seq ` ."""
    if isinstance(t, str):
        return [], t
    steps, repl = [], {}
    subs = []
    for k in range(1, len(t)):
        if isinstance(t[k], tuple) and t[k][0] == "rel":
            subs += [t[k][2], t[k][3]]
        elif isinstance(t[k], tuple) and t[k][0] in ("fv", "op", "if"):
            subs.append(t[k])
        elif isinstance(t[k], tuple) and t[k][0] == "seq":
            subs.append(t[k][2])
    for x in subs:
        if isinstance(x, tuple):
            st, new = simp2(pf, ctx, x)
            if st:
                repl[x] = (pf.trans(ctx, st), new)
    if repl:
        s, t = pf.cong(ctx, t, repl)
        steps.append(s)
    st, t = g.simp_top(pf, ctx, t)
    return steps + st, t


g.simp = simp2
simp = simp2


class Pf(g.Pf):
    def nn0(self, ctx, t):
        t = T_(t)
        if isinstance(t, tuple):
            n = self.get(ctx, f"{R(t)} e. NN0")
            if n:
                return n
            if t[0] == "op" and t[2] in FOPS:
                return self.use(ctx, f"fc{FOPS[t[2]]}nn0", [
                    self.nn0(ctx, t[1]), self.nn0(ctx, t[3])], A=R(t[1]),
                    B=R(t[3]))
            if t[0] == "fv" and t[1] in FQS:
                return self.use(ctx, f"fc{FQS[t[1]]}nn0",
                                [self.nn0(ctx, t[2])], A=R(t[2]))
        return super().nn0(ctx, t)

    def _prim(self, ctx, v, t):
        if (isinstance(t, tuple) and t[0] == "op" and t[2] in FOPS and
                (v in toks(t) or toks(t) & self.dep)):
            P = lambda x: self.prim(ctx, v, x)
            return self.use(ctx, f"prsynfmpt{FOPS[t[2]]}", [P(t[1]), P(t[3])],
                            x=v, A=R(t[1]), B=R(t[3]))
        return super()._prim(ctx, v, t)


g.Pf = Pf


def SF(n):
    return f"( SForm ` {n} )"


def ST(n):
    return f"( STerm ` {n} )"


# ===========================================================================
# 1. The formula constructors in mapping form.
# ===========================================================================
for _k, _o in ATOMS + BINS:
    _w = {"eq": "equation", "ne": "negated equation", "lt": "comparison",
          "nlt": "negated comparison", "an": "conjunction",
          "or": "disjunction"}[_k]
    mptop_thm(f"prsynfmpt{_k}", f"The code ` {_o} ` of the {_w} of two "
              "primitive recursive functions given by mappings is primitive "
              f"recursive, by ~ fc{_k}val and ~ prsynmptnpair .", _o,
              f"fc{_k}val",
              lambda a, b, _t=TAG[_k]: f"( ( {_t} NPair ( {a} NPair {b} ) ) "
              "+ 1 )")

for _k, _o in QS:
    _w = {"al": "universal", "ex": "existential"}[_k]
    df_prim(f"prsynf{_k}pr", f"The constructor ` {_o} ` of {_w} "
            "quantifications is a primitive recursive function.",
            f"df-{_k}n", _o, "x", f"( ( {TAG[_k]} NPair x ) + 1 )")


def _mptq(k, o):
    C0 = PRM("x", "A")
    pf = Pf()
    pf.dep = {"A"}
    a = pf.add("id", [], imp(C0, C0))
    q = pf.use(C0, "primrecmptco", [a, pf.fnpr(C0, o)], x="x", A="A", F=o)
    concl = imp(C0, PRM("x", f"( {o} ` A )"))
    w = {"al": "universal", "ex": "existential"}[k]
    return T(f"prsynfmpt{k}", f"The {w} quantification ` {o} ` of a "
             "primitive recursive function given by a mapping is primitive "
             f"recursive, by ~ prsynf{k}pr .", concl, done(pf, C0, q, concl))


for _k, _o in QS:
    _mptq(_k, _o)


# ===========================================================================
# Bounds for the recursion under a quantifier.
# ===========================================================================
def _qlt(k, o):
    pf = Pf()
    C0 = "A e. NN0"
    pf.put(C0, C0, pf.add("id", [], imp(C0, C0)))
    t = TAG[k]
    l1 = pf.a1i(C0, pf.lem(f"1lt{t}"))
    b = pf.add("ltadd2d", [pf.real(C0, "1"), pf.real(C0, t),
                           pf.real(C0, "A")],
               imp(C0, f"( 1 < {t} <-> ( A + 1 ) < ( A + {t} ) )"))
    l2 = pf.add("mpbid", [l1, b], imp(C0, f"( A + 1 ) < ( A + {t} )"))
    c = pf.add("addcomd", [pf.cc(C0, "A"), pf.cc(C0, t)],
               imp(C0, f"( A + {t} ) = ( {t} + A )"))
    l3 = pf.add("breqtrd", [l2, c], imp(C0, f"( A + 1 ) < ( {t} + A )"))
    ge = pf.use(C0, "npairgeadd", [pf.nn0(C0, t), pf.nn0(C0, "A")], A=t,
                B="A")
    l4 = pf.add("ltletrd", [pf.real(C0, "( A + 1 )"),
                            pf.real(C0, f"( {t} + A )"),
                            pf.real(C0, f"( {t} NPair A )"), l3, ge],
                imp(C0, f"( A + 1 ) < ( {t} NPair A )"))
    l5 = pf.add("ltp1d", [pf.real(C0, f"( {t} NPair A )")],
                imp(C0, f"( {t} NPair A ) < ( ( {t} NPair A ) + 1 )"))
    l6 = pf.add("lttrd", [pf.real(C0, "( A + 1 )"),
                          pf.real(C0, f"( {t} NPair A )"),
                          pf.real(C0, f"( ( {t} NPair A ) + 1 )"), l4, l5],
                imp(C0, f"( A + 1 ) < ( ( {t} NPair A ) + 1 )"))
    v = pf.use(C0, f"fc{k}val", [pf.need(C0, C0)], A="A")
    q = pf.add("breqtrrd", [l6, v], imp(C0, f"( A + 1 ) < ( {o} ` A )"))
    concl = imp(C0, f"( A + 1 ) < ( {o} ` A )")
    return T(f"prsynf{k}lt", f"The successor of the body of a quantification "
             f"` {o} ` is smaller than its code, so that the recursion on a "
             "level and a formula decreases by ~ ncpairltsuc1 .", concl,
             done(pf, C0, q, concl))


for _k, _o in QS:
    _qlt(_k, _o)


# ===========================================================================
# Structural induction on semiformulas, ~ sformind , in the engine.
# ===========================================================================
def setstep(pf, ctx, C):
    """` ( ctx -> C e. NN0 ) ` ."""
    return pf.nn0(ctx, C)


def sform_induct(pf, base, hA, N, A, P, pcong, cases):
    """` ( base -> P(N,A) ) ` from ` hA : ( base -> A e. ( SForm `` N ) ) `
    by ~ sformind with the class ` { <. x , y >. | P(x,y) } ` .
    ` pcong(pf, ctx, n, C) ` proves ` ( ctx -> ( P(x,y) <-> P(n,C) ) ) ` in
    the context ` ctx = ( x = n /\\ y = C ) ` ; ` cases[kind](ctx, ...) `
    proves the property of a constructor."""
    Rc = f"{{ <. x , y >. | {P('x', 'y')} }}"
    M = lambda n, C: f"<. {n} , {C} >. e. {Rc}"

    def memb(ctx, n, C):
        """` ( ctx -> ( M(n,C) <-> P(n,C) ) ) ` ."""
        X = f"( x = {n} /\\ y = {C} )"
        h = pcong(pf, X, n, C)
        lem = pf.add("opelopabga", [h], f"( ( {n} e. NN0 /\\ {C} e. NN0 ) "
                     f"-> ( {M(n, C)} <-> {P(n, C)} ) )")
        j = pf.add("jca", [pf.nn0(ctx, n), pf.nn0(ctx, C)],
                   imp(ctx, f"( {n} e. NN0 /\\ {C} e. NN0 )"))
        return pf.add("syl", [j, lem], imp(ctx, f"( {M(n, C)} <-> "
                                                f"{P(n, C)} )"))

    def reg(ctx, vs, cls):
        for v, r in zip(vs, ["simp2", "simp3"] if len(vs) == 2 else
                        ["simpr"]):
            m = pf.add(r, [], imp(ctx, f"{v} e. {cls}"))
            Nc = " ".join(cls.split()[3:-1])
            if "STerm" in cls:
                pf.put(ctx, f"{v} e. NN0", pf.use(ctx, "stermelnn0", [m],
                                                  A=v, N=Nc))
            else:
                s = pf.lem("sformss", N=Nc)
                pf.put(ctx, f"{v} e. NN0", pf.add("sselid", [s, m], imp(
                    ctx, f"{v} e. NN0")))
        r0 = "simp1" if len(vs) == 2 else "simpl"
        pf.put(ctx, "n e. NN0", pf.add(r0, [], imp(ctx, "n e. NN0")))

    # atoms
    cA = f"( n e. NN0 /\\ a e. {ST('n')} /\\ b e. {ST('n')} )"
    reg(cA, ["a", "b"], ST("n"))
    ms = []
    for k, o in ATOMS:
        C = f"( a {o} b )"
        p = cases[k](cA, C)
        ms.append(pf.add("mpbird", [p, memb(cA, "n", C)], imp(cA, M("n", C))))
    j1 = pf.add("jca", ms[:2], imp(cA, f"( {M('n', '( a =n b )')} /\\ "
                                       f"{M('n', '( a =/=n b )')} )"))
    j2 = pf.add("jca", ms[2:], imp(cA, f"( {M('n', '( a <n b )')} /\\ "
                                       f"{M('n', '( a -.<n b )')} )"))
    j = pf.add("jca", [j1, j2], imp(cA, f"( {split_imp(pf.F[j1])[1]} /\\ "
                                        f"{split_imp(pf.F[j2])[1]} )"))
    h1 = pf.add("rgen3", [j], f"A. n e. NN0 A. a e. {ST('n')} A. b e. "
                f"{ST('n')} {split_imp(pf.F[j])[1]}")
    # constants
    cC = "n e. NN0"
    pf.put(cC, cC, pf.add("id", [], imp(cC, cC)))
    ms = []
    for k, o in CONSTS:
        p = cases[k](cC, o)
        ms.append(pf.add("mpbird", [p, memb(cC, "n", o)], imp(cC, M("n", o))))
    j = pf.add("jca", ms, imp(cC, f"( {M('n', 'T.n')} /\\ "
                                  f"{M('n', 'F.n')} )"))
    h2 = pf.add("rgen", [j], f"A. n e. NN0 {split_imp(pf.F[j])[1]}")
    # binary connectives
    cB = f"( n e. NN0 /\\ a e. {SF('n')} /\\ b e. {SF('n')} )"
    reg(cB, ["a", "b"], SF("n"))
    ih = f"( {P('n', 'a')} /\\ {P('n', 'b')} )"
    cB2 = pf.ext(cB, ih)
    i = pf.need(cB2, ih)
    pf.put(cB2, P("n", "a"), pf.add("simpld", [i], imp(cB2, P("n", "a"))))
    pf.put(cB2, P("n", "b"), pf.add("simprd", [i], imp(cB2, P("n", "b"))))
    ps = []
    mm = []
    for k, o in BINS:
        C = f"( a {o} b )"
        ps.append(cases[k](cB2, C))
        mm.append(memb(cB, "n", C))
    cc = f"( {P('n', '( a /\\n b )')} /\\ {P('n', '( a \\/n b )')} )"
    j = pf.add("jca", ps, imp(cB2, cc))
    e = pf.add("ex", [j], imp(cB, f"( {ih} -> {cc} )"))
    b1 = pf.add("anbi12d", [memb(cB, "n", "a"), memb(cB, "n", "b")],
                imp(cB, f"( ( {M('n', 'a')} /\\ {M('n', 'b')} ) <-> {ih} )"))
    MM = f"( {M('n', '( a /\\n b )')} /\\ {M('n', '( a \\/n b )')} )"
    b2 = pf.add("anbi12d", mm, imp(cB, f"( {MM} <-> {cc} )"))
    MI = f"( ( {M('n', 'a')} /\\ {M('n', 'b')} ) -> {MM} )"
    b = pf.add("imbi12d", [b1, b2], imp(cB, f"( {MI} <-> ( {ih} -> {cc} ) )"))
    r = pf.add("mpbird", [e, b], imp(cB, MI))
    h3 = pf.add("rgen3", [r], f"A. n e. NN0 A. a e. {SF('n')} A. b e. "
                f"{SF('n')} {MI}")
    # quantifiers
    N1 = "( n + 1 )"
    cQ = f"( n e. NN0 /\\ a e. {SF(N1)} )"
    pf.put(cQ, "n e. NN0", pf.add("simpl", [], imp(cQ, "n e. NN0")))
    mq = pf.add("simpr", [], imp(cQ, f"a e. {SF(N1)}"))
    pf.put(cQ, "a e. NN0", pf.add("sselid", [pf.lem("sformss", N=N1), mq],
                                  imp(cQ, "a e. NN0")))
    ih = P(N1, "a")
    cQ2 = pf.ext(cQ, ih)
    ps = []
    mm = []
    for k, o in QS:
        C = f"( {o} ` a )"
        ps.append(cases[k](cQ2, C))
        mm.append(memb(cQ, "n", C))
    cc = f"( {P('n', '( A.n ` a )')} /\\ {P('n', '( E.n ` a )')} )"
    j = pf.add("jca", ps, imp(cQ2, cc))
    e = pf.add("ex", [j], imp(cQ, f"( {ih} -> {cc} )"))
    MM = f"( {M('n', '( A.n ` a )')} /\\ {M('n', '( E.n ` a )')} )"
    b2 = pf.add("anbi12d", mm, imp(cQ, f"( {MM} <-> {cc} )"))
    MI = f"( {M(N1, 'a')} -> {MM} )"
    b = pf.add("imbi12d", [memb(cQ, N1, "a"), b2],
               imp(cQ, f"( {MI} <-> ( {ih} -> {cc} ) )"))
    r = pf.add("mpbird", [e, b], imp(cQ, MI))
    h4 = pf.add("rgen2", [r], f"A. n e. NN0 A. a e. {SF(N1)} {MI}")
    k1 = pf.add("pm3.2i", [h1, h2], f"( {pf.F[h1]} /\\ {pf.F[h2]} )")
    k2 = pf.add("pm3.2i", [h3, h4], f"( {pf.F[h3]} /\\ {pf.F[h4]} )")
    k = pf.add("pm3.2i", [k1, k2], f"( {pf.F[k1]} /\\ {pf.F[k2]} )")
    G = f"A. n e. NN0 A. p e. {SF('n')} <. n , p >. e. {Rc}"
    ind = pf.lem("sformind", R=Rc)
    gall = pf.add("ax-mp", [k, ind], G)
    # specialize
    GN = f"A. p e. {SF(N)} <. {N} , p >. e. {Rc}"
    Xn = f"n = {N}"
    e0 = pf.add("id", [], imp(Xn, Xn))
    e1 = pf.add("fveq2d", [e0], imp(Xn, f"{SF('n')} = {SF(N)}"))
    e2 = pf.add("opeq1d", [e0], imp(Xn, f"<. n , p >. = <. {N} , p >."))
    e3 = pf.add("eleq1d", [e2], imp(Xn, f"( <. n , p >. e. {Rc} <-> "
                                        f"<. {N} , p >. e. {Rc} )"))
    e4 = pf.add("raleqbidv", [e1, e3], imp(Xn, f"( A. p e. {SF('n')} <. n "
                                               f", p >. e. {Rc} <-> {GN} )"))
    r1 = pf.add("rspcv", [e4], f"( {N} e. NN0 -> ( {G} -> {GN} ) )")
    nN = pf.use(base, "sfnegdm", [hA], A=A, N=N)
    pf.put(base, f"{N} e. NN0", nN)
    r2 = pf.add("mpi", [gall, r1], f"( {N} e. NN0 -> {GN} )")
    r3 = pf.add("syl", [nN, r2], imp(base, GN))
    Xp = f"p = {A}"
    o = pf.add("opeq2", [], imp(Xp, f"<. {N} , p >. = <. {N} , {A} >."))
    q = pf.add("eleq1d", [o], imp(Xp, f"( <. {N} , p >. e. {Rc} <-> "
                                      f"{M(N, A)} )"))
    r4 = pf.add("rspcv", [q], f"( {A} e. {SF(N)} -> ( {GN} -> {M(N, A)} ) )")
    r4b = pf.add("syl", [hA, r4], imp(base, f"( {GN} -> {M(N, A)} )"))
    r5 = pf.add("mpd", [r3, r4b], imp(base, M(N, A)))
    pf.put(base, f"{A} e. NN0", pf.add("sselid", [pf.lem("sformss", N=N),
                                                  hA], imp(base,
                                                           f"{A} e. NN0")))
    return pf.add("mpbid", [r5, memb(base, N, A)], imp(base, P(N, A)))


def _fup():
    pf = Pf()
    base = f"( A e. {SF('N')} /\\ M e. NN0 /\\ N <_ M )"
    hA = pf.add("simp1", [], imp(base, f"A e. {SF('N')}"))
    pf.put(base, "M e. NN0", pf.add("simp2", [], imp(base, "M e. NN0")))
    le = pf.add("simp3", [], imp(base, "N <_ M"))
    J = "( M - N )"
    P = lambda x, y: f"( {J} e. NN0 -> {y} e. {SF(f'( {x} + {J} )')} )"

    def pcong(pf, X, n, C):
        sx = pf.add("simpl", [], imp(X, f"x = {n}"))
        sy = pf.add("simpr", [], imp(X, f"y = {C}"))
        o = pf.add("oveq1d", [sx], imp(X, f"( x + {J} ) = ( {n} + {J} )"))
        f = pf.add("fveq2d", [o], imp(X, f"{SF(f'( x + {J} )')} = "
                                        f"{SF(f'( {n} + {J} )')}"))
        e = pf.add("eleq12d", [sy, f], imp(
            X, f"( y e. {SF(f'( x + {J} )')} <-> {C} e. "
               f"{SF(f'( {n} + {J} )')} )"))
        return pf.add("imbi2d", [e], imp(X, f"( {P('x', 'y')} <-> "
                                            f"{P(n, C)} )"))

    nj = f"( n + {J} )"

    def under_j(ctx, C, body):
        """` ( ctx -> P(n,C) ) ` from ` body(ctx') ` proving
        ` C e. ( SForm `` ( n + J ) ) ` in ` ctx' = ( ctx /\\ J e. NN0 ) ` ."""
        cj = pf.ext(ctx, f"{J} e. NN0")
        pf.put(cj, f"{J} e. NN0", pf.need(cj, f"{J} e. NN0"))
        s = body(cj)
        return pf.add("ex", [s], imp(ctx, P("n", C)))

    def ih(cj, ctx, x, v):
        """` ( cj -> v e. ( SForm `` ( x + J ) ) ) ` from the hypothesis."""
        return pf.mpd(pf.need(cj, f"{J} e. NN0"), pf.need(ctx, P(x, v)))

    def atom(k):
        def f(ctx, C):
            def body(cj):
                le_ = pf.use(cj, "nn0addge1", [pf.real(cj, "n"),
                             pf.nn0(cj, J)], A="n", N=J)
                ins = [pf.use(cj, "prsynstup", [pf.need(cj, f"{v} e. "
                       f"{ST('n')}"), pf.nn0(cj, nj), le_], A=v, N="n", M=nj)
                       for v in "ab"]
                bi = pf.use(cj, f"sform{k}", [pf.nn0(cj, nj), pf.nn0(cj, "a"),
                            pf.nn0(cj, "b")], N=nj, A="a", B="b")
                jj = pf.add("jca", ins, imp(cj, f"( a e. {ST(nj)} /\\ b e. "
                                               f"{ST(nj)} )"))
                return pf.add("mpbird", [jj, bi], imp(cj, f"{C} e. {SF(nj)}"))
            return under_j(ctx, C, body)
        return f

    def const(k):
        def f(ctx, C):
            return under_j(ctx, C, lambda cj: pf.use(
                cj, f"sform{k}", [pf.nn0(cj, nj)], N=nj))
        return f

    def binr(k):
        def f(ctx, C):
            def body(cj):
                ins = [pf.add("mpd", [pf.need(cj, f"{J} e. NN0"),
                                      pf.need(cj, P("n", v))],
                              imp(cj, f"{v} e. {SF(nj)}")) for v in "ab"]
                bi = pf.use(cj, f"sform{k}", [pf.nn0(cj, nj), pf.nn0(cj, "a"),
                            pf.nn0(cj, "b")], N=nj, A="a", B="b")
                jj = pf.add("jca", ins, imp(cj, f"( a e. {SF(nj)} /\\ b e. "
                                               f"{SF(nj)} )"))
                return pf.add("mpbird", [jj, bi], imp(cj, f"{C} e. {SF(nj)}"))
            return under_j(ctx, C, body)
        return f

    def quant(k):
        def f(ctx, C):
            def body(cj):
                N1j = f"( ( n + 1 ) + {J} )"
                i = pf.add("mpd", [pf.need(cj, f"{J} e. NN0"),
                                   pf.need(cj, P("( n + 1 )", "a"))],
                           imp(cj, f"a e. {SF(N1j)}"))
                e = pf.add("add32d", [pf.cc(cj, "n"), pf.cc(cj, "1"),
                                      pf.cc(cj, J)],
                           imp(cj, f"{N1j} = ( {nj} + 1 )"))
                f_ = pf.add("fveq2d", [e], imp(cj, f"{SF(N1j)} = "
                                                  f"{SF(f'( {nj} + 1 )')}"))
                i2 = pf.add("eleqtrd", [i, f_], imp(
                    cj, f"a e. {SF(f'( {nj} + 1 )')}"))
                bi = pf.use(cj, f"sform{k}n", [pf.nn0(cj, nj),
                            pf.nn0(cj, "a")], N=nj, A="a")
                return pf.add("mpbird", [i2, bi], imp(cj, f"{C} e. {SF(nj)}"))
            return under_j(ctx, C, body)
        return f

    cases = {}
    for k, _ in ATOMS:
        cases[k] = atom(k)
    for k, _ in CONSTS:
        cases[k] = const(k)
    for k, _ in BINS:
        cases[k] = binr(k)
    for k, _ in QS:
        cases[k] = quant(k)
    ind = sform_induct(pf, base, hA, "N", "A", P, pcong, cases)
    nd = pf.add("mpbid", [le, pf.use(base, "nn0sub", [pf.nn0(base, "N"),
                                                      pf.nn0(base, "M")],
                                     M="N", N="M")], imp(base, f"{J} e. NN0"))
    x = pf.mpd(nd, ind)
    e = pf.add("pncan3d", [pf.cc(base, "N"), pf.cc(base, "M")],
               imp(base, f"( N + {J} ) = M"))
    f_ = pf.add("fveq2d", [e], imp(base, f"{SF(f'( N + {J} )')} = {SF('M')}"))
    q = pf.add("eleqtrd", [x, f_], imp(base, f"A e. {SF('M')}"))
    concl = imp(base, f"A e. {SF('M')}")
    return T("prsynfup", "A semiformula with ` N ` bound variables is a "
             "semiformula with any larger number of bound variables, by "
             "structural induction with ~ sformind .", concl,
             done(pf, base, q, concl),
             dv=["$d a b n p x y A $.", "$d a b n p x y N $.",
                 "$d a b n p x y M $.", "$d a b n p x y $."])


_fup()


def _fself():
    pf = Pf()
    base = f"A e. {SF('N')}"
    hA = pf.add("id", [], imp(base, base))
    P = lambda x, y: f"{y} e. {SF(y)}"

    def pcong(pf, X, n, C):
        sy = pf.add("simpr", [], imp(X, f"y = {C}"))
        f = pf.add("fveq2d", [sy], imp(X, f"{SF('y')} = {SF(C)}"))
        return pf.add("eleq12d", [sy, f], imp(X, f"( {P('x', 'y')} <-> "
                                                 f"{P(n, C)} )"))

    def le(ctx, v, C, lt):
        return pf.add("ltled", [pf.real(ctx, v), pf.real(ctx, C), lt],
                      imp(ctx, f"{v} <_ {C}"))

    def atom(k):
        def f(ctx, C):
            ins = []
            for v, w in (("a", "1"), ("b", "2")):
                lt = pf.use(ctx, f"fc{k}lt{w}", [pf.nn0(ctx, "a"),
                            pf.nn0(ctx, "b")], A="a", B="b")
                sf = pf.use(ctx, "prsynstself", [pf.need(ctx, f"{v} e. "
                            f"{ST('n')}")], A=v, N="n")
                ins.append(pf.use(ctx, "prsynstup", [sf, pf.nn0(ctx, C),
                           le(ctx, v, C, lt)], A=v, N=v, M=C))
            bi = pf.use(ctx, f"sform{k}", [pf.nn0(ctx, C), pf.nn0(ctx, "a"),
                        pf.nn0(ctx, "b")], N=C, A="a", B="b")
            jj = pf.add("jca", ins, imp(ctx, f"( a e. {ST(C)} /\\ b e. "
                                             f"{ST(C)} )"))
            return pf.add("mpbird", [jj, bi], imp(ctx, P("n", C)))
        return f

    def const(k):
        return lambda ctx, C: pf.use(ctx, f"sform{k}", [pf.nn0(ctx, C)], N=C)

    def binr(k):
        def f(ctx, C):
            ins = []
            for v, w in (("a", "1"), ("b", "2")):
                lt = pf.use(ctx, f"fc{k}lt{w}", [pf.nn0(ctx, "a"),
                            pf.nn0(ctx, "b")], A="a", B="b")
                ins.append(pf.use(ctx, "prsynfup", [pf.need(ctx, P("n", v)),
                           pf.nn0(ctx, C), le(ctx, v, C, lt)], A=v, N=v,
                                  M=C))
            bi = pf.use(ctx, f"sform{k}", [pf.nn0(ctx, C), pf.nn0(ctx, "a"),
                        pf.nn0(ctx, "b")], N=C, A="a", B="b")
            jj = pf.add("jca", ins, imp(ctx, f"( a e. {SF(C)} /\\ b e. "
                                             f"{SF(C)} )"))
            return pf.add("mpbird", [jj, bi], imp(ctx, P("n", C)))
        return f

    def quant(k):
        def f(ctx, C):
            C1 = f"( {C} + 1 )"
            lt = pf.use(ctx, f"fc{k}lt", [pf.nn0(ctx, "a")], A="a")
            lt2 = pf.add("lttrd", [pf.real(ctx, "a"), pf.real(ctx, C),
                                   pf.real(ctx, C1), lt,
                                   pf.add("ltp1d", [pf.real(ctx, C)],
                                          imp(ctx, f"{C} < {C1}"))],
                         imp(ctx, f"a < {C1}"))
            i = pf.use(ctx, "prsynfup", [pf.need(ctx, P("( n + 1 )", "a")),
                       pf.nn0(ctx, C1), le(ctx, "a", C1, lt2)], A="a", N="a",
                       M=C1)
            bi = pf.use(ctx, f"sform{k}n", [pf.nn0(ctx, C), pf.nn0(ctx, "a")],
                        N=C, A="a")
            return pf.add("mpbird", [i, bi], imp(ctx, P("n", C)))
        return f

    cases = {}
    for k, _ in ATOMS:
        cases[k] = atom(k)
    for k, _ in CONSTS:
        cases[k] = const(k)
    for k, _ in BINS:
        cases[k] = binr(k)
    for k, _ in QS:
        cases[k] = quant(k)
    q = sform_induct(pf, base, hA, "N", "A", P, pcong, cases)
    concl = imp(base, P("N", "A"))
    return T("prsynfself", "Every semiformula is a semiformula with as many "
             "bound variables as its own code, by structural induction with "
             "~ sformind .", concl, done(pf, base, q, concl),
             dv=["$d a b n p x y A $.", "$d a b n p x y N $.",
                 "$d a b n p x y $."])


_fself()


# ===========================================================================
# Case analysis by the inversion ~ sforminv .
# ===========================================================================
def _group(tk):
    """Splits off a leading class (a token or a balanced group)."""
    if tk[0] != "(":
        return tk[0], tk[1:]
    d = 0
    for i, t in enumerate(tk):
        if t == "(":
            d += 1
        elif t == ")":
            d -= 1
            if d == 0:
                return " ".join(tk[:i + 1]), tk[i + 1:]
    raise ValueError(tk)


def kind_of(sh):
    if sh in ("T.n", "F.n"):
        return {"T.n": "top", "F.n": "bot"}[sh]
    tk = sh.split()
    if tk[1] in FQS:
        return FQS[tk[1]]
    return FOPS[tk[2]]


def _reg_mem(pf, ctx, v, cls, m):
    """Registers ` v e. NN0 ` from ` m : ( ctx -> v e. cls ) ` ."""
    Nc = " ".join(cls.split()[3:-1])
    if "STerm" in cls:
        n = pf.use(ctx, "stermelnn0", [m], A=v, N=Nc)
    else:
        n = pf.add("sselid", [pf.lem("sformss", N=Nc), m],
                   imp(ctx, f"{v} e. NN0"))
    pf.put(ctx, f"{v} e. NN0", n)


def _dis(pf, K, f, G, H, X):
    """` ( K -> ( f -> G ) ) ` for a part ` f ` of the disjunction of
    ~ sforminv ."""
    tk = f.split()
    if tk[0] == "E.":
        v, rest = tk[1], tk[3:]
        cls, rest = _group(rest)
        if rest[0] == "E.":
            v2 = rest[1]
            cls2, rest = _group(rest[3:])
            cj = f"( {v} e. {cls} /\\ {v2} e. {cls2} )"
            Kc = pf.ext(K, cj)
            c = pf.need(Kc, cj)
            for w, cl, r in ((v, cls, "simpld"), (v2, cls2, "simprd")):
                _reg_mem(pf, Kc, w, cl, pf.add(r, [c], imp(Kc, f"{w} e. "
                                                              f"{cl}")))
            inner = _dis(pf, Kc, " ".join(rest), G, H, X)
            return pf.add("rexlimdvva", [inner], imp(K, f"( {f} -> {G} )"))
        Kc = pf.ext(K, f"{v} e. {cls}")
        _reg_mem(pf, Kc, v, cls, pf.need(Kc, f"{v} e. {cls}"))
        inner = _dis(pf, Kc, " ".join(rest), G, H, X)
        return pf.add("rexlimdva", [inner], imp(K, f"( {f} -> {G} )"))
    r = _top(f, ("\\/",))
    if r:
        assert len(r[1]) == 2, f
        a = _dis(pf, K, r[1][0], G, H, X)
        b = _dis(pf, K, r[1][1], G, H, X)
        return pf.add("jaod", [a, b], imp(K, f"( {f} -> {G} )"))
    assert f.startswith(X + " = "), (f, X)
    sh = f[len(X) + 3:]
    Ke = pf.ext(K, f)
    h = pf.need(Ke, f)
    s = H[kind_of(sh)](Ke, h, sh)
    return pf.add("ex", [s], imp(K, f"( {f} -> {G} )"))


def sform_cases(pf, K, N, X, hX, G, H):
    """` ( K -> G ) ` by the inversion ~ sforminv of ` hX : ( K -> X e.
    ( SForm `` N ) ) ` ; ` H[kind](ctx, h, shape) ` proves ` G ` in a
    context where ` h ` proves ` X = shape ` ."""
    inv = pf.use(K, "sforminv", [pf.nn0(K, N), hX], N=N, X=X)
    dj = split_imp(pf.F[inv])[1]
    j = _dis(pf, K, dj, G, H, X)
    return pf.add("mpd", [inv, j], imp(K, G))


def cond_of_shape(pf, Kx, c, tt, Xc, hx):
    """` ( Kx -> c ) ` for the condition ` c = ( t = D ) ` with ` D ` a
    constructor in decoded form, from ` hx : ( Kx -> t = Xc ) ` ."""
    target = c[3]
    s1, t1 = pf.cong(Kx, target, {tt: (hx, T_(Xc))})
    st, t2 = simp(pf, Kx, t1)
    assert R(t2) == norm(R(T_(Xc))), (R(t2), Xc)
    if s1 is None and not st:
        return hx
    e = pf.trans(Kx, [x for x in [s1] + st if x])
    return pf.trans(Kx, [hx, e])


# ===========================================================================
# 2. The semiformula test.
# ===========================================================================
SFB = "if ( ( NC2nd ` c ) e. ( SForm ` ( NC1st ` c ) ) , 1 , 0 )"
SFF = f"( c e. NN0 |-> {SFB} )"
SFH = ("f", f"F = {SFF}")
MAC["@SFF"] = norm(SFF)

fmap_thm("prsynfsff", "Lemma for ~ prsynfsfpr :  the semiformula test maps "
         "` NN0 ` to ` NN0 ` .", SFF, SFB)
pairval_thm("prsynfsfpv", "Lemma for ~ prsynfsfpr :  the value of the "
            "semiformula test at a pair.", SFH, SFF, SFB,
            "if ( B e. ( SForm ` A ) , 1 , 0 )")


def sf_expr(N, HH):
    m, t = f"( NC1st ` {N} )", f"( NC2nd ` {N} )"
    ag, fs, sn = ARGX(t), FSTX(t), SNDX(t)
    STv = lambda a: f"( @STF ` ( {m} NCPair {a} ) )"
    L = lambda J: lookx(N, HH, J)
    av = f"( {STv(fs)} x. {STv(sn)} )"
    bv = f"( {L(f'( {m} NCPair {fs} )')} x. {L(f'( {m} NCPair {sn} )')} )"
    qv = L(f"( ( {m} + 1 ) NCPair {ag} )")
    items = ([(f"( {fs} {o} {sn} )", av) for _, o in ATOMS] +
             [(o, "1") for _, o in CONSTS] +
             [(f"( {fs} {o} {sn} )", bv) for _, o in BINS] +
             [(f"( {o} ` {ag} )", qv) for _, o in QS])
    s = "0"
    for X, v in reversed(items):
        s = f"if ( {t} = {X} , {v} , {s} )"
    return parse(s)


def _sfcov():
    pf = Pf(hyps=[SFH])
    ph = FF
    fs_ = pf.add("prsynfsff", ["f"], FF)
    i = pf.add("id", [], imp(ph, ph))
    Bt, Ct = sf_expr(R(N1P), R(N2P)), sf_expr("n", R(HN))
    gq = pf.prim(ph, "p", Bt)
    s = cov_s(pf, ph, Bt, Ct)
    E0 = f"( {ph} /\\ n e. NN0 )"
    pf.put(E0, ph, pf.add("simpl", [], imp(E0, ph)))
    pf.put(E0, "n e. NN0", pf.add("simpr", [], imp(E0, "n e. NN0")))
    v1, I = fvmap(pf, E0, SFF, "c", SFB, "n", Fn="F", hyp="f")
    m, t = "( NC1st ` n )", "( NC2nd ` n )"
    S = SF(m)
    tS = f"{t} e. {S}"
    tt = T_(t)
    ag, fs, sn = [R(T_(x)) for x in (ARGX(t), FSTX(t), SNDX(t))]
    stf = pf.add("eqid", [], f"{R(T_('@STF'))} = {R(T_('@STF'))}")

    def c_atom(k, o):
        def f(K):
            X = f"( {fs} {o} {sn} )"
            h = pf.need(K, f"{t} = {X}")
            rep = {}
            for a in (fs, sn):
                v = pf.use(K, "prsynstval", [pf.nn0(K, m), pf.nn0(K, a)],
                           hyps=[stf], F=R(T_("@STF")), A=m, B=a)
                rep[T_(f"( @STF ` ( {m} NCPair {a} ) )")] = (
                    v, T_(f"if ( {a} e. {ST(m)} , 1 , 0 )"))
            P = T_(f"( ( @STF ` ( {m} NCPair {fs} ) ) x. ( @STF ` ( {m} "
                   f"NCPair {sn} ) ) )")
            c, _ = pf.cong(K, P, rep)
            mul = pf.a1i(K, pf.lem("prsynif01mul", ph=f"{fs} e. {ST(m)}",
                                   ps=f"{sn} e. {ST(m)}"))
            e1 = pf.add("eleq1d", [h], imp(K, f"( {tS} <-> {X} e. {S} )"))
            e2 = pf.use(K, f"sform{k}", [pf.nn0(K, m), pf.nn0(K, fs),
                        pf.nn0(K, sn)], N=m, A=fs, B=sn)
            b = pf.add("bitrd", [e1, e2], imp(K, f"( {tS} <-> ( {fs} e. "
                                              f"{ST(m)} /\\ {sn} e. {ST(m)} "
                                              ") )"))
            ib = pf.add("ifbid", [b], imp(K, f"{R(I)} = if ( ( {fs} e. "
                                          f"{ST(m)} /\\ {sn} e. {ST(m)} ) , "
                                          "1 , 0 )"))
            return pf.trans(K, [c, mul, ib])
        return f

    def c_const(k, o):
        def f(K):
            h = pf.need(K, f"{t} = {o}")
            mem = pf.use(K, f"sform{k}", [pf.nn0(K, m)], N=m)
            e1 = pf.add("eleq1d", [h], imp(K, f"( {tS} <-> {o} e. {S} )"))
            tin = pf.add("mpbird", [mem, e1], imp(K, tS))
            return pf.comm(pf.add("iftrued", [tin], imp(K, f"{R(I)} = 1")))
        return f

    def c_bin(k, o):
        def f(K):
            X = f"( {fs} {o} {sn} )"
            h = pf.need(K, f"{t} = {X}")
            rep = {}
            for a, w in ((fs, "1"), (sn, "2")):
                la = pf.use(K, f"fc{k}lt{w}", [pf.nn0(K, fs), pf.nn0(K, sn)],
                            A=fs, B=sn)
                lt = pf.add("breqtrrd", [la, h], imp(K, f"{a} < {t}"))
                st = g.lookstep(pf, K, m, a, t, lt, "f", "prsynfsfpv")
                lk = T_(lookx("n", R(HN), f"( {m} NCPair {a} )"))
                rep[lk] = (st, T_(f"if ( {a} e. {S} , 1 , 0 )"))
            P = T_(f"( {lookx('n', R(HN), f'( {m} NCPair {fs} )')} x. "
                   f"{lookx('n', R(HN), f'( {m} NCPair {sn} )')} )")
            c, _ = pf.cong(K, P, rep)
            mul = pf.a1i(K, pf.lem("prsynif01mul", ph=f"{fs} e. {S}",
                                   ps=f"{sn} e. {S}"))
            e1 = pf.add("eleq1d", [h], imp(K, f"( {tS} <-> {X} e. {S} )"))
            e2 = pf.use(K, f"sform{k}", [pf.nn0(K, m), pf.nn0(K, fs),
                        pf.nn0(K, sn)], N=m, A=fs, B=sn)
            b = pf.add("bitrd", [e1, e2], imp(K, f"( {tS} <-> ( {fs} e. {S} "
                                              f"/\\ {sn} e. {S} ) )"))
            ib = pf.add("ifbid", [b], imp(K, f"{R(I)} = if ( ( {fs} e. {S} "
                                          f"/\\ {sn} e. {S} ) , 1 , 0 )"))
            return pf.trans(K, [c, mul, ib])
        return f

    def c_q(k, o):
        def f(K):
            X = f"( {o} ` {ag} )"
            h = pf.need(K, f"{t} = {X}")
            m1 = f"( {m} + 1 )"
            J = f"( {m1} NCPair {ag} )"
            l1 = pf.use(K, f"prsynf{k}lt", [pf.nn0(K, ag)], A=ag)
            lt = pf.add("breqtrrd", [l1, h], imp(K, f"( {ag} + 1 ) < {t}"))
            jl = pf.use(K, "ncpairltsuc1", [pf.nn0(K, m), pf.nn0(K, ag),
                        pf.nn0(K, t), lt], C=m, Q=ag, T=t)
            n1 = pf.use(K, "ncpair1st2nd", [pf.nn0(K, "n")], N="n")
            jn = pf.add("breqtrd", [jl, n1], imp(K, f"{J} < n"))
            lf = pf.use(K, "covlookf", [pf.need(K, FF), pf.nn0(K, "n"),
                        pf.nn0(K, J), jn], F="F", N="n", J=J)
            lv = pf.use(K, "prsynfsfpv", [pf.nn0(K, m1), pf.nn0(K, ag)],
                        hyps=["f"], A=m1, B=ag)
            e1 = pf.add("eleq1d", [h], imp(K, f"( {tS} <-> {X} e. {S} )"))
            e2 = pf.use(K, f"sform{k}n", [pf.nn0(K, m), pf.nn0(K, ag)], N=m,
                        A=ag)
            b = pf.add("bitrd", [e1, e2], imp(K, f"( {tS} <-> {ag} e. "
                                              f"{SF(m1)} )"))
            ib = pf.add("ifbid", [b], imp(K, f"{R(I)} = if ( {ag} e. "
                                          f"{SF(m1)} , 1 , 0 )"))
            return pf.trans(K, [lf, lv, ib])
        return f

    cs = ifchain(Ct)[0]
    idx = {k: i for i, (k, _) in enumerate(KINDS)}

    def last(K7):
        K8 = pf.ext(K7, tS)
        ncs = [pf.need(K7, R(("not", c))) for c in cs]
        G = f"-. {tS}"

        def handler(kind):
            def f(Kx, hx, sh):
                c = cs[idx[kind]]
                cx = cond_of_shape(pf, Kx, c, tt, sh, hx)
                return pf.add("pm2.21dd", [cx, pf.need(Kx, R(("not", c)))],
                              imp(Kx, G))
            return f
        H = {k: handler(k) for k, _ in KINDS}
        ng = sform_cases(pf, K8, m, t, pf.need(K8, tS), G, H)
        nt = pf.add("pm2.01da", [ng], imp(K7, G))
        del ncs
        return pf.comm(pf.add("iffalsed", [nt], imp(K7, f"{R(I)} = 0")))

    cases = ([c_atom(k, o) for k, o in ATOMS] +
             [c_const(k, o) for k, o in CONSTS] +
             [c_bin(k, o) for k, o in BINS] + [c_q(k, o) for k, o in QS])
    ce = chain_eq(pf, E0, Ct, I, cases, last)
    e = pf.trans(E0, [v1, pf.comm(ce)])
    r = pf.add("primreccov2", [i, gq, s, e], imp(ph, "F e. PrimRec"))
    qd = pf.add("ax-mp", [fs_, r], "F e. PrimRec")
    return T("prsynfsfcov",
             "Lemma for ~ prsynfsfpr :  the semiformula test is primitive "
             "recursive, by course-of-values recursion ~ primreccov2 on the "
             "pair of the level and the formula.  A number of the shape of a "
             "constructor applied to its decoded parts calls the semiterm "
             "test ~ prsynstermpr at the terms of an atom, and the test "
             "itself at the parts of a connective, with the level raised by "
             "one under a quantifier, which is a smaller pair by "
             "~ ncpairltsuc1 and ~ prsynfallt .  By ~ sforminv every other "
             "number is not a semiformula.",
             "F e. PrimRec", done(pf, "", qd, "F e. PrimRec"), hyps=[SFH],
             dv=["$d a b n p u v F $.", "$d a b c n p u v $."])


_sfcov()
from_hyp("prsynfsfpr", "The semiformula test is primitive recursive:  the "
         "function that is ` 1 ` at the Cantor pair of ` n ` and ` p ` if "
         "` p ` is the code of a semiformula with ` n ` bound variables, "
         "and ` 0 ` otherwise.  Foundation proves the analogous fact in "
         "Foundation/FirstOrder/Syntax/Classical/PrimrecCoding.lean.",
         "prsynfsfcov", SFF, lambda f: f"{f} e. PrimRec",
         dv=["$d a b c n p u v $."])
FNS[norm(SFF)] = "prsynfsfpr"
exists_thm("prsynfsfex", "There is a primitive recursive function that "
           "decides, at the Cantor pair of ` n ` and ` p ` , whether ` p ` is "
           "the code of a semiformula with ` n ` bound variables, namely "
           "~ prsynfsfpr .", "prsynfsfpr", lambda c: SFB.replace("c", c),
           ["n", "p"], "( n NCPair p )", "if ( p e. ( SForm ` n ) , 1 , 0 )")


# ===========================================================================
# 3, 4. Negation and shift of semiformulas.
# ===========================================================================
def guard_cov2(pf, ph, FB, FBB, Ct, psi, core):
    """The hypothesis ` e ` of ~ primreccov2 for a function
    ` F = ( c e. NN0 |-> if ( psi(c) , V(c) , 0 ) ) ` whose recursion is
    ` if ( ( SFF ` ( T NCPair T ) ) = 1 , BODY , 0 ) ` :  ` core(K, BODY) `
    proves ` BODY = V ` under ` psi ` ."""
    E0 = f"( {ph} /\\ n e. NN0 )"
    pf.put(E0, ph, pf.add("simpl", [], imp(E0, ph)))
    pf.put(E0, "n e. NN0", pf.add("simpr", [], imp(E0, "n e. NN0")))
    v1, I = fvmap(pf, E0, FB, "c", FBB, "n", Fn="F", hyp="f")
    cond, BODY = Ct[1], Ct[2]
    Tt = cond[2][2][1]
    sff = R(T_("@SFF"))
    s1 = pf.use(E0, "prsynfsfpv", [pf.nn0(E0, Tt), pf.nn0(E0, Tt)],
                hyps=[pf.add("eqid", [], f"{sff} = {sff}")], F=sff,
                A=R(Tt), B=R(Tt))
    I1 = rhs_of(pf.F[s1])
    c1 = pf.add("eqeq1d", [s1], imp(E0, f"( {R(cond)} <-> {I1} = 1 )"))
    c2 = pf.a1i(E0, pf.lem("prsynif10", ph=psi))
    c = pf.add("bitrd", [c1, c2], imp(E0, f"( {R(cond)} <-> {psi} )"))
    ib = pf.add("ifbid", [c], imp(E0, f"{R(Ct)} = if ( {psi} , {R(BODY)} , "
                                      "0 )"))
    K = pf.ext(E0, psi)
    co = core(K, BODY)
    V = rhs_of(pf.F[co])
    ie = pf.add("ifeq1da", [co], imp(E0, f"if ( {psi} , {R(BODY)} , 0 ) = "
                                         f"if ( {psi} , {V} , 0 )"))
    return pf.trans(E0, [v1, ie, ib])


def op_case2(pf, K, h, Xt, shape, BODY, rhs, decide, lookval, extra=None):
    """As ~ op_case of agent_gpr1.py, with further replacements
    ` extra(K, term) ` after the lookups."""
    s1, B1 = pf.cong(K, BODY, {Xt: (h, T_(shape))})
    st, B2 = simp(pf, K, B1)
    ev, B3 = evalif(pf, K, B2, decide)
    rep = {}
    for lk in find_looks(B3, []):
        rep[lk] = lookval(K, lk)
    if extra:
        rep.update(extra(pf, K, B3))
    l, B4 = pf.cong(K, B3, rep) if rep else (None, B3)
    left = pf.trans(K, [x for x in [s1] + st + ev + [l] if x])
    right = rhs(K)
    return pf.trans(K, [left, pf.comm(right)])


def find_fv(t, F, out):
    if isinstance(t, tuple):
        if t[0] == "fv" and t[1] == F and t not in out:
            out.append(t)
        for x in t[1:]:
            find_fv(x, F, out)
    return out


def formop_thms(OP, pre, name, cl, vals, rhsargs, prep=None, extra=None):
    """The operation ` OP ` on semiformulas, guarded by ` c e. ( SForm `` c ) `
    , is primitive recursive; ` vals(kind, FS, SN, AG, L) ` is the value in
    the recursion for a tag, ` rhsargs(pf, K, kind) ` the arguments of the
    constructor equation ` ( OP `` shape ) = ... ` ."""
    FBB = f"if ( c e. ( SForm ` c ) , ( {OP} ` c ) , 0 )"
    FB = f"( c e. NN0 |-> {FBB} )"
    hyp = ("f", f"F = {FB}")
    lab = f"prsyn{pre}"
    # F maps NN0 to NN0
    pf = Pf(hyps=[hyp])
    X = "c e. NN0"
    pf.put(X, X, pf.add("id", [], imp(X, X)))
    Kp = pf.ext(X, "c e. ( SForm ` c )")
    x = pf.use(Kp, cl, [pf.need(Kp, "c e. ( SForm ` c )")], A="c", N="c")
    p = pf.add("sselid", [pf.lem("sformss", N="c"), x],
               imp(Kp, f"( {OP} ` c ) e. NN0"))
    Kn = pf.ext(X, "-. c e. ( SForm ` c )")
    n = pf.a1i(Kn, pf.lem("0nn0"))
    c = pf.add("ifclda", [p, n], imp(X, f"{FBB} e. NN0"))
    r = pf.add("rgen", [c], f"A. c e. NN0 {FBB} e. NN0")
    fm_ = pf.add("fmpt", ["f"], f"( A. c e. NN0 {FBB} e. NN0 <-> {FF} )")
    q = pf.add("mpbi", [r, fm_], FF)
    T(f"{lab}f", f"Lemma for ~ {lab}pr :  the guarded {name} maps ` NN0 ` "
      "to ` NN0 ` .", FF, done(pf, "", q, FF), hyps=[hyp])

    def C_expr(N, HH):
        TG, AG, FS, SN = [R(T_(f(N))) for f in (TAGX, ARGX, FSTX, SNDX)]
        L = lambda a: lookx(N, HH, a)
        body = N
        for k, _ in reversed(KINDS):
            body = f"if ( {TG} = {TAG[k]} , {vals(k, FS, SN, AG, L)} , {body} )"
        return parse(f"if ( ( @SFF ` ( {N} NCPair {N} ) ) = 1 , {body} , 0 )")

    pf = Pf(hyps=[hyp])
    ph = FF
    fs_ = pf.add(f"{lab}f", ["f"], FF)
    i = pf.add("id", [], imp(ph, ph))
    Bt, Ct = C_expr(R(N1P), R(N2P)), C_expr("n", R(HN))
    gq = pf.prim(ph, "p", Bt)
    s = cov_s(pf, ph, Bt, Ct)

    def core(K, BODY):
        def handler(kind):
            def f(Kc, h, sh):
                if prep:
                    prep(pf, Kc, kind)

                def rhs(Kx):
                    r1 = pf.add("fveq2d", [h], imp(Kx, f"( {OP} ` n ) = "
                                                   f"( {OP} ` {sh} )"))
                    args = rhsargs(pf, Kx, kind)
                    if args is None:
                        r2 = pf.a1i(Kx, pf.lem(f"{pre}{kind}"))
                    else:
                        r2 = pf.use(Kx, f"{pre}{kind}", args, A="a", B="b")
                    return pf.trans(Kx, [r1, r2])

                def lookval(Kx, lk):
                    J, Nn = lk[1][2], lk[1][3]
                    if kind in FQS.values():
                        jl = pf.use(Kx, f"fc{kind}lt", [pf.nn0(Kx, "a")],
                                    A="a")
                        lev = "( n + 1 )"
                    else:
                        jl = pf.use(Kx, f"fc{kind}lt" + ("1" if J == "a" else
                                                         "2"),
                                    [pf.nn0(Kx, "a"), pf.nn0(Kx, "b")],
                                    A="a", B="b")
                        lev = "n"
                    lf = pf.use(Kx, "covlookf", [pf.need(Kx, FF),
                                pf.nn0(Kx, Nn), pf.nn0(Kx, J), jl], F="F",
                                N=R(Nn), J=R(J))
                    v, _ = fvmap(pf, Kx, FB, "c", FBB, J, Fn="F", hyp="f")
                    sf = pf.use(Kx, "prsynfself", [pf.need(
                        Kx, f"{J} e. ( SForm ` {lev} )")], A=J, N=lev)
                    it = pf.add("iftrued", [sf], imp(
                        Kx, f"if ( {J} e. ( SForm ` {J} ) , ( {OP} ` {J} ) , "
                            f"0 ) = ( {OP} ` {J} )"))
                    return pf.trans(Kx, [lf, v, it]), T_(f"( {OP} ` {J} )")
                return op_case2(pf, Kc, h, "n", sh, BODY, rhs, None, lookval,
                                extra)
            return f
        H = {k: handler(k) for k, _ in KINDS}
        return sform_cases(pf, K, "n", "n", pf.need(K, "n e. ( SForm ` n )"),
                           f"{R(BODY)} = ( {OP} ` n )", H)

    e = guard_cov2(pf, ph, FB, FBB, Ct, "n e. ( SForm ` n )", core)
    r = pf.add("primreccov2", [i, gq, s, e], imp(ph, "F e. PrimRec"))
    qd = pf.add("ax-mp", [fs_, r], "F e. PrimRec")
    T(f"{lab}cov",
      f"Lemma for ~ {lab}pr :  the {name}, guarded by the semiformula test "
      "~ prsynfsfpr , is primitive recursive by course-of-values recursion "
      "~ primreccov2 on the unfolded form with the primitive recursive "
      "decodings in place of ` CTag ` , ` CArg ` , ` CFst ` and ` CSnd ` .  "
      "Every case of ~ sforminv is checked with the constructor equations, "
      "and the recursive calls are at semiformulas by ~ prsynfself .",
      "F e. PrimRec", done(pf, "", qd, "F e. PrimRec"), hyps=[hyp],
      dv=["$d a b n p u v F $.", "$d a b c n p u v $."])
    from_hyp(f"{lab}pr", f"The {name} agrees on semiformulas with a "
             f"primitive recursive function, see ~ {lab}val .  Foundation "
             "proves the analogous fact in "
             "Foundation/FirstOrder/Syntax/Classical/PrimrecCoding.lean.",
             f"{lab}cov", FB, lambda f: f"{f} e. PrimRec",
             dv=["$d a b c n p u v $."])
    FNS[norm(FB)] = f"{lab}pr"
    # value on semiformulas
    pf = Pf()
    base = "A e. ( SForm ` N )"
    a = pf.add("id", [], imp(base, base))
    pf.put(base, "A e. NN0", pf.add("sselid", [pf.lem("sformss", N="N"), a],
                                    imp(base, "A e. NN0")))
    v, _ = fvmap(pf, base, FB, "c", FBB, "A")
    sf = pf.use(base, "prsynfself", [a], A="A", N="N")
    it = pf.add("iftrued", [sf], imp(base, f"if ( A e. ( SForm ` A ) , ( {OP} "
                                           f"` A ) , 0 ) = ( {OP} ` A )"))
    q = pf.trans(base, [v, it])
    concl = imp(base, f"( {FB} ` A ) = ( {OP} ` A )")
    T(f"{lab}val", f"The primitive recursive function ~ {lab}pr agrees with "
      f"the {name} on semiformulas.", concl, done(pf, base, q, concl),
      dv=["$d c A $.", "$d c N $."])

    def valfn(pf, C0):
        x = pf.add("simpr", [], imp(C0, "p e. ( SForm ` n )"))
        return pf.use(C0, f"{lab}val", [x], A="p", N="n")

    exists_gen(f"{lab}ex", f"There is a primitive recursive function that "
               f"agrees with the {name} on all semiformulas, namely "
               f"~ {lab}pr .", f"{lab}pr", FB,
               [("n", "NN0"), ("p", "( SForm ` n )")], "p",
               f"( {OP} ` p )", valfn, dv=["$d c f n p $."])
    return FB


NEGV = {"eq": "=/=n", "ne": "=n", "lt": "-.<n", "nlt": "<n", "top": "F.n",
        "bot": "T.n", "an": "\\/n", "or": "/\\n", "al": "E.n", "ex": "A.n"}


def negvals(k, FS, SN, AG, L):
    o = NEGV[k]
    if k in ("eq", "ne", "lt", "nlt"):
        return f"( {FS} {o} {SN} )"
    if k in ("top", "bot"):
        return o
    if k in ("an", "or"):
        return f"( {L(FS)} {o} {L(SN)} )"
    return f"( {o} ` {L(AG)} )"


def negargs(pf, K, k):
    if k in ("top", "bot"):
        return None
    if k in ("al", "ex"):
        return [pf.nn0(K, "a")]
    return [pf.nn0(K, "a"), pf.nn0(K, "b")]


NEGF = formop_thms("FNeg", "fneg", "negation ` FNeg ` of formulas", "sfnegcl",
                   negvals, negargs)
MAC["@NEGF"] = norm(NEGF)

TSHF = ("( c e. NN0 |-> if ( c e. ( STerm ` c ) , ( TSh ` c ) , 0 ) )")
MAC["@TSHF"] = norm(TSHF)
FNS[norm(TSHF)] = "prsyntshpr"


def shvals(k, FS, SN, AG, L):
    o = SYM[k]
    if k in ("eq", "ne", "lt", "nlt"):
        return f"( ( @TSHF ` {FS} ) {o} ( @TSHF ` {SN} ) )"
    if k in ("top", "bot"):
        return o
    if k in ("an", "or"):
        return f"( {L(FS)} {o} {L(SN)} )"
    return f"( {o} ` {L(AG)} )"


def shprep(pf, K, k):
    """The facts ` ( TSh `` a ) e. NN0 ` or ` ( FSh `` a ) e. NN0 ` ."""
    if k in ("top", "bot"):
        return
    vs = "a" if k in ("al", "ex") else "ab"
    for v in vs:
        if k in ("eq", "ne", "lt", "nlt"):
            m = pf.need(K, f"{v} e. ( STerm ` n )")
            x = pf.use(K, "stermoptshcl", [m], A=v, N="n")
            pf.put(K, f"( TSh ` {v} ) e. NN0", pf.use(
                K, "stermelnn0", [x], A=f"( TSh ` {v} )", N="n"))
        else:
            lev = "( n + 1 )" if k in ("al", "ex") else "n"
            m = pf.need(K, f"{v} e. ( SForm ` {lev} )")
            x = pf.use(K, "sformopshcl", [m], A=v, N=lev)
            pf.put(K, f"( FSh ` {v} ) e. NN0", pf.add(
                "sselid", [pf.lem("sformss", N=lev), x],
                imp(K, f"( FSh ` {v} ) e. NN0")))


def shargs(pf, K, k):
    if k in ("top", "bot"):
        return None
    if k in ("al", "ex"):
        return [pf.nn0(K, "a"), pf.nn0(K, "( FSh ` a )")]
    F = "TSh" if k in ("eq", "ne", "lt", "nlt") else "FSh"
    return [pf.nn0(K, "a"), pf.nn0(K, "b"), pf.nn0(K, f"( {F} ` a )"),
            pf.nn0(K, f"( {F} ` b )")]


def shextra(pf, K, B):
    rep = {}
    for t in find_fv(B, "@TSHF", []):
        x = t[2]
        v = pf.use(K, "prsyntshval", [pf.need(K, f"{R(x)} e. ( STerm ` n )")],
                   A=R(x), N="n")
        rep[t] = (v, T_(f"( TSh ` {R(x)} )"))
    return rep


SHF = formop_thms("FSh", "fsh", "shift ` FSh ` of free variables in formulas",
                  "sformopshcl", shvals, shargs, shprep, shextra)
MAC["@SHF"] = norm(SHF)


# ===========================================================================
# 6. Numerals.
# ===========================================================================
NUMG = ("( z e. NN0 |-> if ( ( NC1st ` z ) = 0 , 1n , ( ( NC2nd ` z ) +n "
        "1n ) ) )")


def _numpr():
    pf = Pf()
    ph = "T."
    gb = "if ( ( NC1st ` z ) = 0 , 1n , ( ( NC2nd ` z ) +n 1n ) )"
    g1 = pf.prim(ph, "z", gb)
    c0 = pf.a1i(ph, pf.lem("tczeronn0"))
    hf = pf.a1i(ph, pf.lem("numnf"))
    h0 = pf.a1i(ph, pf.lem("numn0"))
    K = pf.ext(ph, "k e. NN0")
    pf.put(K, "k e. NN0", pf.need(K, "k e. NN0"))
    a = pf.use(K, "numnsuc", [pf.need(K, "k e. NN0")], N="k")
    pf.put(K, "( Numn ` k ) e. NN0", pf.use(K, "numnnn0", [pf.need(
        K, "k e. NN0")], N="k"))
    v, b2 = fvmap(pf, K, NUMG, "z", gb, "( k NCPair ( Numn ` k ) )")
    st, b3 = g.pairsimp(pf, K, b2, [("k", ("fv", "Numn", "k"))])
    assert R(b3) == rhs_of(pf.F[a]), (R(b3), pf.F[a])
    e = pf.trans(K, [a, pf.comm(pf.trans(K, [v] + st))])
    q = pf.add("primrecmptrec1", [c0, g1, hf, h0, e], imp(ph, "Numn e. PrimRec"))
    q2 = pf.add("mptru", [q], "Numn e. PrimRec")
    FNS["Numn"] = "prsynfnumpr"
    return T("prsynfnumpr", "The numeral function ` Numn ` is primitive "
             "recursive, by primitive recursion ~ primrecmptrec1 with the "
             "successor step ~ numnsuc .  Foundation proves the analogous "
             "fact in Foundation/FirstOrder/Syntax/Classical/"
             "PrimrecCoding.lean.", "Numn e. PrimRec",
             done(pf, "", q2, "Numn e. PrimRec"), dv=["$d k z $."])


_numpr()


def _numex():
    pf = Pf()
    ph = "A. n e. NN0 ( f ` n ) = ( Numn ` n )"
    X = "f = Numn"
    s = pf.add("fveq1", [], imp(X, "( f ` n ) = ( Numn ` n )"))
    s = pf.add("eqeq1d", [s], imp(X, "( ( f ` n ) = ( Numn ` n ) <-> "
                                     "( Numn ` n ) = ( Numn ` n ) )"))
    s = pf.add("ralbidv", [s], imp(X, f"( {ph} <-> A. n e. NN0 ( Numn ` n ) "
                                      "= ( Numn ` n ) )"))
    e = pf.add("eqid", [], "( Numn ` n ) = ( Numn ` n )")
    rg = pf.add("rgenw", [e], "A. n e. NN0 ( Numn ` n ) = ( Numn ` n )")
    r = pf.add("rspcev", [s], f"( ( Numn e. PrimRec /\\ {pf.F[rg]} ) -> "
                              f"E. f e. PrimRec {ph} )")
    concl = f"E. f e. PrimRec {ph}"
    q = pf.add("mp2an", [pf.lem("prsynfnumpr"), rg, r], concl)
    return T("prsynfnumex", "There is a primitive recursive function giving "
             "the numeral of every nonnegative integer, namely ` Numn ` "
             "itself, ~ prsynfnumpr .", concl, done(pf, "", q, concl),
             dv=["$d f n $."])


_numex()


# ===========================================================================
# 5. Substitution.
# ===========================================================================
TBF = "( c e. NN0 |-> if ( c e. ( STerm ` c ) , ( TBSh ` c ) , 0 ) )"
MAC["@TBF"] = norm(TBF)
FNS[norm(TBF)] = "prsyntbshpr"
TSUBF = ("( c e. NN0 |-> if ( ( NC2nd ` c ) e. ( STerm ` ( NC2nd ` c ) ) , "
         "( ( ( NC1st ` ( NC1st ` c ) ) TSubst ( NC2nd ` ( NC1st ` c ) ) ) ` "
         "( NC2nd ` c ) ) , 0 ) )")
MAC["@TSUBF"] = norm(TSUBF)
FNS[norm(TSUBF)] = "prsyntsubstpr"


def IT(U, D):
    """The ` D ` -fold iterate of the guarded shift ` TBF ` at ` U ` ."""
    return f"( seq 0 ( ( w e. _V , z e. _V |-> ( @TBF ` w ) ) , ( NN0 X. {{ {U} }} ) ) ` {D} )"


def mval_step(pf, M, v, body, A, d="d"):
    """The closed step ` ( A e. NN0 -> ( M ` A ) = body(A) ) ` for
    ` M = ( v e. NN0 |-> body(v) ) ` , through a renaming of the bound
    variable to the dummy ` d ` , so that ` A ` may contain ` v ` ."""
    bt = T_(body)
    X = f"{v} = {d}"
    i = pf.add("id", [], imp(X, X))
    h0, bd = pf.cong(X, bt, {v: (i, d)})
    Md = f"( {d} e. NN0 |-> {R(bd)} )"
    c = pf.add("cbvmptv", [h0], f"{R(T_(M))} = {Md}")
    X = f"{d} = {R(T_(A))}"
    i = pf.add("id", [], imp(X, X))
    h, bA = pf.cong(X, bd, {d: (i, T_(A))})
    vx = g.vex(pf, bA)
    return pf.add("fvmpt", [h, c, vx], f"( {R(T_(A))} e. NN0 -> ( {R(T_(M))} "
                  f"` {R(T_(A))} ) = {R(bA)} )"), bA


def _tbval():
    pf = Pf()
    C0 = "A e. ( STerm ` N )"
    a = pf.add("id", [], imp(C0, C0))
    an = pf.use(C0, "stermelnn0", [a], A="A", N="N")
    m, bA = mval_step(pf, "@TBF", "c", "if ( c e. ( STerm ` c ) , ( TBSh ` c "
                      ") , 0 )", "A")
    v = pf.add("syl", [an, m], imp(C0, f"( {R(T_('@TBF'))} ` A ) = {R(bA)}"))
    sf = pf.use(C0, "prsynstself", [a], A="A", N="N")
    it = pf.add("iftrued", [sf], imp(C0, f"{R(bA)} = ( TBSh ` A )"))
    q = pf.trans(C0, [v, it])
    concl = imp(C0, f"( {R(T_('@TBF'))} ` A ) = ( TBSh ` A )")
    return T("prsynftbval", "Version of ~ prsyntbshval without a disjoint "
             "variable condition on the bound variable of the mapping, so "
             "that it applies to the iterates of ~ prsynfitst .", concl,
             done(pf, C0, q, concl), dv=["$d c d $.", "$d d A $."])


_tbval()


def _tsval():
    pf = Pf()
    C0 = "( K e. NN0 /\\ U e. NN0 /\\ A e. ( STerm ` N ) )"
    for v, r in (("K", "simp1"), ("U", "simp2")):
        pf.put(C0, f"{v} e. NN0", pf.add(r, [], imp(C0, f"{v} e. NN0")))
    a = pf.add("simp3", [], imp(C0, "A e. ( STerm ` N )"))
    pf.put(C0, "A e. NN0", pf.use(C0, "stermelnn0", [a], A="A", N="N"))
    X = "( ( K NCPair U ) NCPair A )"
    m, bA = mval_step(pf, "@TSUBF", "c", (
                      "if ( ( NC2nd ` c ) e. ( STerm ` ( NC2nd ` c ) ) , ( ( "
                      "( NC1st ` ( NC1st ` c ) ) TSubst ( NC2nd ` ( NC1st ` c "
                      ") ) ) ` ( NC2nd ` c ) ) , 0 )"), X)
    v = pf.add("syl", [pf.nn0(C0, X), m], imp(C0, f"( {R(T_('@TSUBF'))} ` {X} "
                                                  f") = {R(bA)}"))
    st, b3 = g.pairsimp(pf, C0, bA, [(("op", "K", "NCPair", "U"), "A"),
                                     ("K", "U")])
    sf = pf.use(C0, "prsynstself", [a], A="A", N="N")
    it = pf.add("iftrued", [sf], imp(C0, f"{R(b3)} = ( ( K TSubst U ) ` A )"))
    q = pf.trans(C0, [v] + st + [it])
    concl = imp(C0, f"( {R(T_('@TSUBF'))} ` {X} ) = ( ( K TSubst U ) ` A )")
    return T("prsynftsval", "Version of ~ prsyntsubstval without a disjoint "
             "variable condition on the bound variable of the mapping, so "
             "that it applies to the iterates of ~ prsynfitst .", concl,
             done(pf, C0, q, concl),
             dv=["$d c d $.", "$d d A $.", "$d d K $.", "$d d U $."])


_tsval()


def _itst():
    pf = Pf()
    ph = "U e. ( STerm ` M )"
    P = lambda x: f"{IT('U', x)} e. ( STerm ` ( M + {x} ) )"
    Pt = parse(P("x"), wff=True)

    def sb(v):
        X = f"x = {v}"
        i = pf.add("id", [], imp(X, X))
        h, new = pf.wcong(X, Pt, {"x": (i, T_(v))})
        assert R(new) == R(parse(P(v), wff=True))
        return h
    hs = [sb(v) for v in ("0", "y", "( y + 1 )", "D")]
    # base
    hp = pf.add("id", [], imp(ph, ph))
    pf.put(ph, "M e. NN0", pf.use(ph, "stermdm", [hp], A="U", N="M"))
    uv = pf.add("elexd", [pf.use(ph, "stermelnn0", [hp], A="U", N="M")],
                imp(ph, "U e. _V"))
    e0 = pf.use(ph, "priterwz0", [uv], A="U", S=R(T_("@TBF")), V="_V")
    m0 = pf.add("addridd", [pf.cc(ph, "M")], imp(ph, "( M + 0 ) = M"))
    f0 = pf.add("fveq2d", [m0], imp(ph, "( STerm ` ( M + 0 ) ) = "
                                        "( STerm ` M )"))
    b0 = pf.add("eleq12d", [e0, f0], imp(ph, f"( {R(parse(P('0'), wff=True))}"
                                             f" <-> {ph} )"))
    base = pf.add("mpbird", [hp, b0], imp(ph, R(parse(P("0"), wff=True))))
    # step
    W = R(T_(IT("U", "y")))
    W1 = R(T_(IT("U", "( y + 1 )")))
    S0 = f"( ( {ph} /\\ y e. NN0 ) /\\ {R(parse(P('y'), wff=True))} )"
    hw = pf.add("simpr", [], imp(S0, f"{W} e. ( STerm ` ( M + y ) )"))
    pf.put(S0, "y e. NN0", pf.add("simplr", [], imp(S0, "y e. NN0")))
    m1 = pf.add("adantr", [pf.need(ph, "M e. NN0")],
                imp(f"( {ph} /\\ y e. NN0 )", "M e. NN0"))
    pf.put(S0, "M e. NN0", pf.add("adantr", [m1], imp(S0, "M e. NN0")))
    e1 = pf.use(S0, "priterwzsuc", [pf.nn0(S0, "y")], K="y",
                S=R(T_("@TBF")), A="U")
    e2 = pf.use(S0, "prsynftbval", [hw], A=W, N="( M + y )")
    e = pf.trans(S0, [e1, e2])
    X = f"( TBSh ` {W} )"
    c1 = pf.use(S0, "stermoptbshcl", [hw], A=W, N="( M + y )")
    ad = pf.add("addassd", [pf.cc(S0, "M"), pf.cc(S0, "y"), pf.cc(S0, "1")],
                imp(S0, "( ( M + y ) + 1 ) = ( M + ( y + 1 ) )"))
    f1 = pf.add("fveq2d", [ad], imp(S0, "( STerm ` ( ( M + y ) + 1 ) ) = "
                                        "( STerm ` ( M + ( y + 1 ) ) )"))
    c2 = pf.add("eleqtrd", [c1, f1], imp(S0, f"{X} e. ( STerm ` ( M + ( y + "
                                             "1 ) ) )"))
    step = pf.add("eqeltrd", [e, c2], imp(S0, f"{W1} e. ( STerm ` ( M + ( y "
                                              "+ 1 ) ) )"))
    concl = imp(f"( {ph} /\\ D e. NN0 )", R(parse(P("D"), wff=True)))
    q = pf.add("nn0indd", hs + [base, step], concl)
    return T("prsynfitst", "The iterates of the guarded shift of bound "
             "variables ~ prsyntbshpr at a semiterm are the iterated shifts, "
             "so the ` D ` -th iterate is a semiterm with ` D ` more bound "
             "variables.", concl, done(pf, "", q, concl),
             dv=["$d x y D $.", "$d x y U $.", "$d x y M $.", "$d w x y z $.",
                 "$d c x y $.", "$d c w z $."])


_itst()


def _subnn0():
    pf = Pf()
    C0 = "( A e. ( SForm ` N ) /\\ U e. ( STerm ` M ) /\\ K e. NN0 )"
    a = pf.add("simp1", [], imp(C0, "A e. ( SForm ` N )"))
    u = pf.add("simp2", [], imp(C0, "U e. ( STerm ` M )"))
    pf.put(C0, "K e. NN0", pf.add("simp3", [], imp(C0, "K e. NN0")))
    pf.put(C0, "N e. NN0", pf.use(C0, "sfnegdm", [a], A="A", N="N"))
    pf.put(C0, "M e. NN0", pf.use(C0, "stermdm", [u], A="U", N="M"))
    L = "( N + M )"
    l1 = pf.use(C0, "nn0addge1", [pf.real(C0, "N"), pf.nn0(C0, "M")], A="N",
                N="M")
    l2 = pf.use(C0, "nn0addge2", [pf.real(C0, "M"), pf.nn0(C0, "N")], A="M",
                N="N")
    a2 = pf.use(C0, "prsynfup", [a, pf.nn0(C0, L), l1], A="A", N="N", M=L)
    u2 = pf.use(C0, "prsynstup", [u, pf.nn0(C0, L), l2], A="U", N="M", M=L)
    s = pf.use(C0, "sformopsubstcl", [a2, u2, pf.nn0(C0, "K")], A="A", U="U",
               K="K", N=L)
    q = pf.add("sselid", [pf.lem("sformss", N=L), s],
               imp(C0, "( K ( FSubst ` A ) U ) e. NN0"))
    concl = imp(C0, "( K ( FSubst ` A ) U ) e. NN0")
    return T("prsynfsubnn0", "Substitution of a semiterm into a semiformula "
             "gives a nonnegative integer, for any numbers of bound "
             "variables of the two.", concl, done(pf, C0, q, concl))


_subnn0()


def _sublt(q):
    pf = Pf()
    hy = "( A + 1 ) < P" if q else "A < P"
    C0 = f"( ( D e. NN0 /\\ Q e. NN0 ) /\\ ( A e. NN0 /\\ P e. NN0 ) /\\ {hy} )"
    s1 = pf.add("simp1", [], imp(C0, "( D e. NN0 /\\ Q e. NN0 )"))
    s2 = pf.add("simp2", [], imp(C0, "( A e. NN0 /\\ P e. NN0 )"))
    h = pf.add("simp3", [], imp(C0, hy))
    for v, s, r in (("D", s1, "simpld"), ("Q", s1, "simprd"),
                    ("A", s2, "simpld"), ("P", s2, "simprd")):
        pf.put(C0, f"{v} e. NN0", pf.add(r, [s], imp(C0, f"{v} e. NN0")))
    QA, QP = "( Q NCPair A )", "( Q NCPair P )"
    if q:
        A1 = "( A + 1 )"
        l1 = pf.mpd(pf.add("ltp1d", [pf.real(C0, "A")], imp(C0, f"A < {A1}")),
                    pf.use(C0, "ncpairlt2", [pf.nn0(C0, "Q"), pf.nn0(C0, "A"),
                           pf.nn0(C0, A1)], A="Q", B="A", C=A1))
        QA1 = f"( Q NCPair {A1} )"
        l2 = pf.add("mpbid", [l1, pf.use(C0, "nn0ltp1le", [
            pf.nn0(C0, QA), pf.nn0(C0, QA1)], M=QA, N=QA1)],
            imp(C0, f"( {QA} + 1 ) <_ {QA1}"))
        l3 = pf.mpd(h, pf.use(C0, "ncpairlt2", [pf.nn0(C0, "Q"),
                    pf.nn0(C0, A1), pf.nn0(C0, "P")], A="Q", B=A1, C="P"))
        l4 = pf.add("lelttrd", [pf.real(C0, f"( {QA} + 1 )"),
                                pf.real(C0, QA1), pf.real(C0, QP), l2, l3],
                    imp(C0, f"( {QA} + 1 ) < {QP}"))
        r = pf.use(C0, "ncpairltsuc1", [pf.nn0(C0, "D"), pf.nn0(C0, QA),
                   pf.nn0(C0, QP), l4], C="D", Q=QA, T=QP)
        concl = imp(C0, f"( ( D + 1 ) NCPair {QA} ) < ( D NCPair {QP} )")
        lab, w = "prsynfsublt", "the depth raised by one, under a quantifier"
    else:
        l1 = pf.mpd(h, pf.use(C0, "ncpairlt2", [pf.nn0(C0, "Q"),
                    pf.nn0(C0, "A"), pf.nn0(C0, "P")], A="Q", B="A", C="P"))
        r = pf.mpd(l1, pf.use(C0, "ncpairlt2", [pf.nn0(C0, "D"),
                   pf.nn0(C0, QA), pf.nn0(C0, QP)], A="D", B=QA, C=QP))
        concl = imp(C0, f"( D NCPair {QA} ) < ( D NCPair {QP} )")
        lab, w = "prsynfsublt2", "the same depth, for a connective"
    return T(lab, "Lemma for ~ prsynfsubcov :  the recursive call of the "
             f"substitution at a part of a formula, with {w}, is at a "
             "smaller argument.", concl, done(pf, C0, r, concl))


_sublt(True)
_sublt(False)


def sparts(N):
    """Depth, parameters, formula, index and term of ` N ` ."""
    N2 = f"( NC2nd ` {N} )"
    D, Q, P = f"( NC1st ` {N} )", f"( NC1st ` {N2} )", f"( NC2nd ` {N2} )"
    return D, Q, P, f"( NC1st ` {Q} )", f"( NC2nd ` {Q} )"


def SVAL(K, D, P, U):
    return f"( ( {K} + {D} ) ( FSubst ` {P} ) {IT(U, D)} )"


def SUBB(N):
    D, Q, P, K, U = sparts(N)
    return (f"if ( {P} e. ( SForm ` {P} ) , if ( {U} e. ( STerm ` {U} ) , "
            f"{SVAL(K, D, P, U)} , 0 ) , 0 )")


SUBF = R(T_(f"( q e. NN0 |-> {SUBB('q')} )"))
SUBH = ("f", f"F = {SUBF}")
MAC["@SUBF"] = norm(SUBF)
SUBDV = ["$d a b n p u v F $.", "$d a b n p u v q $.",
         "$d c q w z $.", "$d a b c n p u v w z $."]


def _subf():
    pf = Pf(hyps=[SUBH])
    X = "q e. NN0"
    pf.put(X, X, pf.add("id", [], imp(X, X)))
    D, Q, P, K, U = sparts("q")
    ps1, ps2 = f"{P} e. ( SForm ` {P} )", f"{U} e. ( STerm ` {U} )"
    K1 = pf.ext(X, ps1)
    K2 = pf.ext(K1, ps2)
    w = pf.use(K2, "prsynfitst", [pf.need(K2, ps2), pf.nn0(K2, D)], U=U, M=U,
               D=D)
    v = pf.use(K2, "prsynfsubnn0", [pf.need(K2, ps1), w,
               pf.nn0(K2, f"( {K} + {D} )")], A=P, N=P, U=R(T_(IT(U, D))),
               M=f"( {U} + {D} )", K=f"( {K} + {D} )")
    VAL = R(T_(SVAL(K, D, P, U)))
    inner = f"if ( {ps2} , {VAL} , 0 )"
    i1 = pf.add("ifclda", [v, pf.a1i(pf.ext(K1, f"-. {ps2}"),
                                     pf.lem("0nn0"))],
                imp(K1, f"{inner} e. NN0"))
    body = f"if ( {ps1} , {inner} , 0 )"
    c = pf.add("ifclda", [i1, pf.a1i(pf.ext(X, f"-. {ps1}"), pf.lem("0nn0"))],
               imp(X, f"{body} e. NN0"))
    r = pf.add("rgen", [c], f"A. q e. NN0 {body} e. NN0")
    fm_ = pf.add("fmpt", ["f"], f"( A. q e. NN0 {body} e. NN0 <-> {FF} )")
    q = pf.add("mpbi", [r, fm_], FF)
    return T("prsynfsubf", "Lemma for ~ prsynfsubpr :  the guarded "
             "substitution maps ` NN0 ` to ` NN0 ` .", FF, done(pf, "", q, FF),
             hyps=[SUBH], dv=["$d c q w z $."])


_subf()


def _subpv():
    pf = Pf(hyps=[SUBH])
    C0 = g.ctx_vars(pf, ["D", "Q", "A"])
    arg = "( D NCPair ( Q NCPair A ) )"
    v1, b2 = fvmap(pf, C0, SUBF, "q", SUBB("q"), arg, Fn="F", hyp="f")
    st, t2 = simp(pf, C0, b2)
    q = pf.trans(C0, [v1] + st)
    concl = imp(C0, f"( F ` {arg} ) = {R(t2)}")
    return T("prsynfsubpv", "Lemma for ~ prsynfsubpr :  the value of the "
             "guarded substitution at the triple of a depth ` D ` , the pair "
             "` Q ` of the index and the term, and the formula ` A ` .",
             concl, done(pf, C0, q, concl), hyps=[SUBH],
             dv=["$d c q w z $.", "$d q A $.", "$d q D $.", "$d q Q $."])


_subpv()


def sub_expr(N, HH):
    D, Q, P, K, U = sparts(N)
    Kd, W = f"( {K} + {D} )", IT(U, D)
    TG, AG, FS, SN = [R(T_(f(P))) for f in (TAGX, ARGX, FSTX, SNDX)]
    L = lambda J: lookx(N, HH, J)

    def val(k):
        o = SYM[k]
        if k in ("eq", "ne", "lt", "nlt"):
            return (f"( ( @TSUBF ` ( ( {Kd} NCPair {W} ) NCPair {FS} ) ) {o} "
                    f"( @TSUBF ` ( ( {Kd} NCPair {W} ) NCPair {SN} ) ) )")
        if k in ("top", "bot"):
            return o
        if k in ("an", "or"):
            return (f"( {L(f'( {D} NCPair ( {Q} NCPair {FS} ) )')} {o} "
                    f"{L(f'( {D} NCPair ( {Q} NCPair {SN} ) )')} )")
        return f"( {o} ` {L(f'( ( {D} + 1 ) NCPair ( {Q} NCPair {AG} ) )')} )"
    body = N
    for k, _ in reversed(KINDS):
        body = f"if ( {TG} = {TAG[k]} , {val(k)} , {body} )"
    return parse(f"if ( ( @SFF ` ( {P} NCPair {P} ) ) = 1 , if ( ( @STF ` ( "
                 f"{U} NCPair {U} ) ) = 1 , {body} , 0 ) , 0 )")


def _subcov():
    pf = Pf(hyps=[SUBH])
    ph = FF
    fs_ = pf.add("prsynfsubf", ["f"], FF)
    i = pf.add("id", [], imp(ph, ph))
    Bt, Ct = sub_expr(R(N1P), R(N2P)), sub_expr("n", R(HN))
    gq = pf.prim(ph, "p", Bt)
    s = cov_s(pf, ph, Bt, Ct)
    E0 = f"( {ph} /\\ n e. NN0 )"
    pf.put(E0, ph, pf.add("simpl", [], imp(E0, ph)))
    pf.put(E0, "n e. NN0", pf.add("simpr", [], imp(E0, "n e. NN0")))
    v1, I = fvmap(pf, E0, SUBF, "q", SUBB("q"), "n", Fn="F", hyp="f")
    D, Q, P, K, U = sparts("n")
    Kd = f"( {K} + {D} )"
    W = R(T_(IT(U, D)))
    VAL = T_(SVAL(K, D, P, U))
    ps1, ps2 = f"{P} e. ( SForm ` {P} )", f"{U} e. ( STerm ` {U} )"
    c1, X1 = Ct[1], Ct[2]
    c2, BODY = X1[1], X1[2]

    def guard(c, lab, F, A, psi):
        Fx = R(T_(F))
        s1 = pf.use(E0, lab, [pf.nn0(E0, A), pf.nn0(E0, A)],
                    hyps=[pf.add("eqid", [], f"{Fx} = {Fx}")], F=Fx, A=A, B=A)
        e1 = pf.add("eqeq1d", [s1], imp(E0, f"( {R(c)} <-> "
                                            f"{rhs_of(pf.F[s1])} = 1 )"))
        e2 = pf.a1i(E0, pf.lem("prsynif10", ph=psi))
        return pf.add("bitrd", [e1, e2], imp(E0, f"( {R(c)} <-> {psi} )"))
    b1 = guard(c1, "prsynfsfpv", "@SFF", P, ps1)
    b2 = guard(c2, "prsynstval", "@STF", U, ps2)
    t1 = pf.add("ifbid", [b1], imp(E0, f"{R(Ct)} = if ( {ps1} , {R(X1)} , "
                                       "0 )"))
    K1 = pf.ext(E0, ps1)
    t2 = pf.add("ifbid", [pf.get(K1, split_imp(pf.F[b2])[1])],
                imp(K1, f"{R(X1)} = if ( {ps2} , {R(BODY)} , 0 )"))
    K2 = pf.ext(K1, ps2)
    wst = pf.use(K2, "prsynfitst", [pf.need(K2, ps2), pf.nn0(K2, D)], U=U,
                 M=U, D=D)
    UD = f"( {U} + {D} )"
    tbw = pf.use(K2, "stermoptbshcl", [wst], A=W, N=UD)
    nq = pf.trans(K2, [pf.add("oveq2d", [pf.use(
        K2, "ncpair1st2nd", [pf.nn0(K2, "( NC2nd ` n )")], N="( NC2nd ` n )")],
        imp(K2, f"( {D} NCPair ( {Q} NCPair {P} ) ) = ( {D} NCPair ( NC2nd ` "
                "n ) )")), pf.use(K2, "ncpair1st2nd", [pf.nn0(K2, "n")],
                                  N="n")])
    WS = lambda ctx: pf.need(ctx, split_imp(pf.F[wst])[1])
    TS = lambda ctx: pf.need(ctx, split_imp(pf.F[tbw])[1])

    def core(Kx0, BODY):
        def handler(kind):
            def f(Kc, h, sh):
                a2 = ["a"] if kind in ("al", "ex") else ["a", "b"]
                if kind in ("eq", "ne", "lt", "nlt"):
                    for v in a2:
                        pf.put(Kc, f"( ( {Kd} TSubst {W} ) ` {v} ) e. NN0",
                               pf.use(Kc, "prsyntsubstcl", [pf.need(
                                   Kc, f"{v} e. ( STerm ` {P} )"),
                                   pf.nn0(Kc, Kd), pf.nn0(Kc, W)], A=v, N=P,
                                   K=Kd, U=W))
                elif kind in ("an", "or"):
                    for v in a2:
                        pf.put(Kc, f"( {Kd} ( FSubst ` {v} ) {W} ) e. NN0",
                               pf.use(Kc, "prsynfsubnn0", [pf.need(
                                   Kc, f"{v} e. ( SForm ` {P} )"), WS(Kc),
                                   pf.nn0(Kc, Kd)], A=v, N=P, U=W, M=UD,
                                   K=Kd))
                elif kind in ("al", "ex"):
                    pf.put(Kc, f"( ( {Kd} + 1 ) ( FSubst ` a ) ( TBSh ` {W} "
                               ") ) e. NN0",
                           pf.use(Kc, "prsynfsubnn0", [pf.need(
                               Kc, f"a e. ( SForm ` ( {P} + 1 ) )"), TS(Kc),
                               pf.nn0(Kc, f"( {Kd} + 1 )")], A="a",
                               N=f"( {P} + 1 )", U=f"( TBSh ` {W} )",
                               M=f"( {UD} + 1 )", K=f"( {Kd} + 1 )"))

                def rhs(Kx):
                    r1, _ = pf.cong(Kx, VAL, {T_(P): (h, T_(sh))})
                    if kind in ("eq", "ne", "lt", "nlt"):
                        ar = ["a", "b", f"( ( {Kd} TSubst {W} ) ` a )",
                              f"( ( {Kd} TSubst {W} ) ` b )"]
                    elif kind in ("an", "or"):
                        ar = ["a", "b", f"( {Kd} ( FSubst ` a ) {W} )",
                              f"( {Kd} ( FSubst ` b ) {W} )"]
                    elif kind in ("al", "ex"):
                        ar = ["a", f"( ( {Kd} + 1 ) ( FSubst ` a ) ( TBSh ` "
                                   f"{W} ) )"]
                    else:
                        ar = []
                    r2 = pf.use(Kx, f"fsubst{kind}", [pf.nn0(Kx, Kd),
                                pf.nn0(Kx, W)] + [pf.nn0(Kx, x) for x in ar],
                                K=Kd, U=W, A="a", B="b")
                    return pf.trans(Kx, [r1, r2])

                def lookval(Kx, lk):
                    J = lk[1][2]
                    q = kind in ("al", "ex")
                    if q:
                        l1 = pf.use(Kx, f"prsynf{kind}lt", [pf.nn0(Kx, "a")],
                                    A="a")
                        lt = pf.add("breqtrrd", [l1, h], imp(
                            Kx, f"( a + 1 ) < {P}"))
                        a = "a"
                        D1 = f"( {D} + 1 )"
                        lab = "prsynfsublt"
                    else:
                        a = R(J[3][3])
                        l1 = pf.use(Kx, f"fc{kind}lt" + ("1" if a == "a" else
                                                         "2"),
                                    [pf.nn0(Kx, "a"), pf.nn0(Kx, "b")],
                                    A="a", B="b")
                        lt = pf.add("breqtrrd", [l1, h], imp(Kx, f"{a} < {P}"))
                        D1 = D
                        lab = "prsynfsublt2"
                    jl = pf.use(Kx, lab, [pf.nn0(Kx, D), pf.nn0(Kx, Q),
                                pf.nn0(Kx, a), pf.nn0(Kx, P), lt], D=D, Q=Q,
                                A=a, P=P)
                    jn = pf.add("breqtrd", [jl, pf.need(Kx, split_imp(
                        pf.F[nq])[1])], imp(Kx, f"{R(J)} < n"))
                    lf = pf.use(Kx, "covlookf", [pf.need(Kx, FF),
                                pf.nn0(Kx, "n"), pf.nn0(Kx, J), jn], F="F",
                                N="n", J=R(J))
                    v = pf.use(Kx, "prsynfsubpv", [pf.nn0(Kx, D1),
                               pf.nn0(Kx, Q), pf.nn0(Kx, a)], hyps=["f"],
                               D=D1, Q=Q, A=a)
                    x = rhs_of(pf.F[v])
                    lev = f"( {P} + 1 )" if q else P
                    sf = pf.use(Kx, "prsynfself", [pf.need(
                        Kx, f"{a} e. ( SForm ` {lev} )")], A=a, N=lev)
                    xt = T_(x)
                    i1 = pf.add("iftrued", [sf], imp(Kx, f"{x} = {R(xt[2])}"))
                    i2 = pf.add("iftrued", [pf.need(Kx, ps2)],
                                imp(Kx, f"{R(xt[2])} = {R(xt[2][2])}"))
                    V = xt[2][2]
                    if not q:
                        return pf.trans(Kx, [lf, v, i1, i2]), V
                    ad = pf.add("addassd", [pf.cc(Kx, K), pf.cc(Kx, D),
                                            pf.cc(Kx, "1")],
                                imp(Kx, f"( {Kd} + 1 ) = ( {K} + {D1} )"))
                    it = pf.use(Kx, "priterwzsuc", [pf.nn0(Kx, D)], K=D,
                                S=R(T_("@TBF")), A=U)
                    tb = pf.use(Kx, "prsynftbval", [WS(Kx)], A=W, N=UD)
                    itq = pf.trans(Kx, [it, tb])
                    tgt = T_(f"( ( {Kd} + 1 ) ( FSubst ` a ) ( TBSh ` {W} ) )")
                    cw, y = pf.cong(Kx, tgt, {
                        T_(f"( {Kd} + 1 )"): (ad, T_(f"( {K} + {D1} )")),
                        T_(f"( TBSh ` {W} )"): (pf.comm(itq),
                                                 T_(IT(U, D1)))})
                    assert y == V, (R(y), R(V))
                    return pf.trans(Kx, [lf, v, i1, i2, cw]), tgt

                def extra(pf, Kx, B):
                    rep = {}
                    for t in find_fv(B, "@TSUBF", []):
                        x = t[2][3]
                        st = pf.use(Kx, "prsynftsval", [
                            pf.nn0(Kx, Kd), pf.nn0(Kx, W), pf.need(
                                Kx, f"{R(x)} e. ( STerm ` {P} )")],
                            K=Kd, U=W, A=R(x), N=P)
                        rep[t] = (st, T_(f"( ( {Kd} TSubst {W} ) ` {R(x)} )"))
                    return rep
                return op_case2(pf, Kc, h, T_(P), sh, BODY, rhs, None,
                                lookval, extra)
            return f
        H = {k: handler(k) for k, _ in KINDS}
        return sform_cases(pf, Kx0, P, P, pf.need(Kx0, ps1),
                           f"{R(BODY)} = {R(VAL)}", H)

    co = core(K2, BODY)
    ie = pf.add("ifeq1da", [co], imp(K1, f"if ( {ps2} , {R(BODY)} , 0 ) = "
                                         f"if ( {ps2} , {R(VAL)} , 0 )"))
    x1 = pf.trans(K1, [t2, ie])
    oe = pf.add("ifeq1da", [x1], imp(E0, f"if ( {ps1} , {R(X1)} , 0 ) = "
                                         f"{R(I)}"))
    e = pf.trans(E0, [v1, oe, t1])
    r = pf.add("primreccov2", [i, gq, s, e], imp(ph, "F e. PrimRec"))
    qd = pf.add("ax-mp", [fs_, r], "F e. PrimRec")
    return T("prsynfsubcov",
             "Lemma for ~ prsynfsubpr :  substitution, as a function of the "
             "triple of a depth ` D ` , the pair of the index ` K ` and the "
             "term ` U ` , and the formula, with value the substitution at "
             "index ` ( K + D ) ` of the ` D ` -th iterate of the shift of "
             "bound variables at ` U ` , is primitive recursive by "
             "course-of-values recursion ~ primreccov2 .  Under a quantifier "
             "the depth is raised by one, which is a smaller argument by "
             "~ prsynfsublt , and the iterate is shifted once more by "
             "~ priterwzsuc and ~ prsynftbval .",
             "F e. PrimRec", done(pf, "", qd, "F e. PrimRec"), hyps=[SUBH],
             dv=SUBDV)


_subcov()
from_hyp("prsynfsubpr", "Substitution in formulas, with the iterated shift "
         "of the term under quantifiers, agrees on semiformulas with a "
         "primitive recursive function of the triple of a depth, the "
         "parameters and the formula, see ~ prsynfsubval .  Foundation "
         "proves the analogous fact in "
         "Foundation/FirstOrder/Syntax/Classical/PrimrecCoding.lean.",
         "prsynfsubcov", SUBF, lambda f: f"{f} e. PrimRec",
         dv=["$d a b n p u v q $.", "$d c q w z $.",
             "$d a b c n p u v w z $."])
FNS[norm(SUBF)] = "prsynfsubpr"


def _subval():
    pf = Pf()
    C0 = "( K e. NN0 /\\ U e. ( STerm ` N ) /\\ A e. ( SForm ` N ) )"
    pf.put(C0, "K e. NN0", pf.add("simp1", [], imp(C0, "K e. NN0")))
    u = pf.add("simp2", [], imp(C0, "U e. ( STerm ` N )"))
    a = pf.add("simp3", [], imp(C0, "A e. ( SForm ` N )"))
    pf.put(C0, "U e. NN0", pf.use(C0, "stermelnn0", [u], A="U", N="N"))
    pf.put(C0, "A e. NN0", pf.add("sselid", [pf.lem("sformss", N="N"), a],
                                  imp(C0, "A e. NN0")))
    arg = "( 0 NCPair ( ( K NCPair U ) NCPair A ) )"
    v1, b2 = fvmap(pf, C0, SUBF, "q", SUBB("q"), arg)
    st, b3 = simp(pf, C0, b2)
    i1 = pf.add("iftrued", [pf.use(C0, "prsynfself", [a], A="A", N="N")],
                imp(C0, f"{R(b3)} = {R(b3[2])}"))
    i2 = pf.add("iftrued", [pf.use(C0, "prsynstself", [u], A="U", N="N")],
                imp(C0, f"{R(b3[2])} = {R(b3[2][2])}"))
    V = b3[2][2]
    k0 = pf.add("addridd", [pf.cc(C0, "K")], imp(C0, "( K + 0 ) = K"))
    i0 = pf.use(C0, "priterwz0", [pf.nn0(C0, "U")], S=R(T_("@TBF")), A="U",
                V="NN0")
    c, y = pf.cong(C0, V, {T_("( K + 0 )"): (k0, "K"),
                           T_(IT("U", "0")): (i0, "U")})
    assert R(y) == "( K ( FSubst ` A ) U )", R(y)
    q = pf.trans(C0, [v1] + st + [i1, i2, c])
    concl = imp(C0, f"( {SUBF} ` {arg} ) = ( K ( FSubst ` A ) U )")
    return T("prsynfsubval", "The primitive recursive function ~ prsynfsubpr "
             "at depth ` 0 ` agrees with the substitution on semiformulas "
             "and semiterms.", concl, done(pf, C0, q, concl),
             dv=["$d c q w z $.", "$d q A $.", "$d q K $.", "$d q N $.",
                 "$d q U $."])


_subval()


def exists_imp(label, text, fv, M, quants, prem, arg, rhs, valfn, dv=()):
    """` E. fv e. PrimRec A. x1 e. D1 ... ( prem -> ( fv ` arg ) = rhs ) `
    with the witness ` M ` (no premise if ` prem ` is None);
    ` valfn(pf, C0) ` proves ` ( C0 -> ( prem -> ( M ` arg ) = rhs ) ) ` .
    The witness is shown primitive recursive by the engine."""
    pf = Pf()
    cj = lambda qs: ("( " + " /\\ ".join(f"{v} e. {d}" for v, d in qs) + " )"
                     if len(qs) > 1 else f"{qs[0][0]} e. {qs[0][1]}")
    Q = " ".join(f"A. {v} e. {d}" for v, d in quants)
    wrap = (lambda e: f"( {prem} -> {e} )") if prem else (lambda e: e)
    body = wrap(f"( {M} ` {arg} ) = {rhs}")
    if len(quants) == 4:
        C0 = f"( {cj(quants[:2])} /\\ {cj(quants[2:])} )"
        e = valfn(pf, C0)
        Q2 = " ".join(f"A. {v} e. {d}" for v, d in quants[2:])
        e = pf.add("ralrimivva", [e], imp(cj(quants[:2]), f"{Q2} {body}"))
        rg = pf.add("rgen2", [e], f"{Q} {body}")
    else:
        C0 = cj(quants)
        e = valfn(pf, C0)
        rg = pf.add({1: "rgen", 2: "rgen2", 3: "rgen3"}[len(quants)], [e],
                    f"{Q} {body}")
    X = f"{fv} = {M}"
    s = pf.add("fveq1", [], imp(X, f"( {fv} ` {arg} ) = ( {M} ` {arg} )"))
    s = pf.add("eqeq1d", [s], imp(X, f"( ( {fv} ` {arg} ) = {rhs} <-> "
                                     f"( {M} ` {arg} ) = {rhs} )"))
    if prem:
        a, b = split_imp(pf.F[s])[1][2:-2].split(" <-> ")
        s = pf.add("imbi2d", [s], imp(X, f"( ( {prem} -> {a} ) <-> "
                                         f"( {prem} -> {b} ) )"))
    for v, d in reversed(quants):
        a, b = split_imp(pf.F[s])[1][2:-2].split(" <-> ")
        s = pf.add("ralbidv", [s], imp(X, f"( A. {v} e. {d} {a} <-> "
                                          f"A. {v} e. {d} {b} )"))
    ph = f"{Q} {wrap(f'( {fv} ` {arg} ) = {rhs}')}"
    r = pf.add("rspcev", [s], f"( ( {M} e. PrimRec /\\ {pf.F[rg]} ) -> "
                              f"E. {fv} e. PrimRec {ph} )")
    mt = M.split()
    v0 = mt[1]
    body0 = " ".join(mt[5:-1])
    mp = pf.add("mptru", [pf.prim("T.", v0, body0)], f"{M} e. PrimRec")
    concl = f"E. {fv} e. PrimRec {ph}"
    q = pf.add("mp2an", [mp, rg, r], concl)
    return T(label, text, concl, done(pf, "", q, concl), dv=dv)


SUBM = R(T_("( x e. NN0 |-> ( @SUBF ` ( 0 NCPair x ) ) )"))


def _subex_val(pf, C0):
    for v, r in (("k", "simpll"), ("u", "simplr"), ("n", "simprl")):
        pf.put(C0, f"{v} e. NN0", pf.add(r, [], imp(C0, f"{v} e. NN0")))
    p = pf.add("simprr", [], imp(C0, "p e. ( SForm ` n )"))
    pf.put(C0, "p e. NN0", pf.add("sselid", [pf.lem("sformss", N="n"), p],
                                  imp(C0, "p e. NN0")))
    K = pf.ext(C0, "u e. ( STerm ` n )")
    arg = "( ( k NCPair u ) NCPair p )"
    v1, b2 = fvmap(pf, K, SUBM, "x", "( @SUBF ` ( 0 NCPair x ) )", arg)
    w = pf.use(K, "prsynfsubval", [pf.nn0(K, "k"),
               pf.need(K, "u e. ( STerm ` n )"), pf.need(K, "p e. ( SForm ` "
                                                        "n )")],
               K="k", U="u", A="p", N="n")
    e = pf.trans(K, [v1, w])
    return pf.add("ex", [e], imp(C0, f"( u e. ( STerm ` n ) -> {pf.F[e][len(K) + 6:-2]} )"))


exists_imp("prsynfsubex", "There is a primitive recursive function that "
           "agrees with substitution on all semiformulas and semiterms, with "
           "the parameters and the formula passed as a Cantor pair, namely "
           "~ prsynfsubpr at depth ` 0 ` .", "f", SUBM,
           [("k", "NN0"), ("u", "NN0"), ("n", "NN0"),
            ("p", "( SForm ` n )")], "u e. ( STerm ` n )",
           "( ( k NCPair u ) NCPair p )", "( k ( FSubst ` p ) u )",
           _subex_val, dv=["$d c f k n p q u w x z $."])


# ===========================================================================
# 7. The two facts used by the first incompleteness theorem.
# ===========================================================================
DIAGM = R(T_("( x e. NN0 |-> ( @NEGF ` ( @SUBF ` ( 0 NCPair ( ( 0 NCPair ( "
             "Numn ` x ) ) NCPair x ) ) ) ) )"))


def _diag_val(pf, C0):
    a = pf.add("id", [], imp(C0, C0))
    pf.put(C0, "n e. NN0", pf.add("sselid", [pf.lem("sformss", N="1"), a],
                                  imp(C0, "n e. NN0")))
    body = ("( @NEGF ` ( @SUBF ` ( 0 NCPair ( ( 0 NCPair ( Numn ` x ) ) "
            "NCPair x ) ) ) )")
    v1, b2 = fvmap(pf, C0, DIAGM, "x", body, "n")
    nu = "( Numn ` n )"
    pf.put(C0, f"{nu} e. NN0", pf.use(C0, "numnnn0", [pf.nn0(C0, "n")],
                                      N="n"))
    s1 = pf.use(C0, "numnsterm", [pf.nn0(C0, "n"), pf.nn0(C0, "1")], N="n",
                M="1")
    w = pf.use(C0, "prsynfsubval", [pf.nn0(C0, "0"), s1, a], K="0", U=nu,
               A="n", N="1")
    X = f"( 0 ( FSubst ` n ) {nu} )"
    c1, y = pf.cong(C0, b2, {b2[2]: (w, T_(X))})
    e01 = pf.a1i(C0, pf.add("fveq2i", [pf.lem("0p1e1")],
                            "( SForm ` ( 0 + 1 ) ) = ( SForm ` 1 )"))
    a1 = pf.add("eleqtrrd", [a, e01], imp(C0, "n e. ( SForm ` ( 0 + 1 ) )"))
    s0 = pf.use(C0, "numnsterm", [pf.nn0(C0, "n"), pf.nn0(C0, "0")], N="n",
                M="0")
    xs = pf.use(C0, "sformopsubstlw", [a1, s0], A="n", U=nu, K="0")
    nv = pf.use(C0, "prsynfnegval", [xs], A=X, N="0")
    return pf.trans(C0, [v1, c1, nv])


exists_imp("prsynfdiag", "The diagonal negation, which maps a formula "
           "` n ` with one bound variable to the negation of its instance "
           "at its own numeral, agrees on these formulas with a primitive "
           "recursive function.  This is the first fact about coded syntax "
           "used by the first incompleteness theorem.", "g", DIAGM,
           [("n", "( SForm ` 1 )")], None, "n",
           "( FNeg ` ( 0 ( FSubst ` n ) ( Numn ` n ) ) )", _diag_val,
           dv=["$d c g n q w x z $."])


def renamed(label, text, F, d="d"):
    """` F = ( d e. NN0 |-> ... ) ` and its primitive recursiveness, for a
    function ` F = ( c e. NN0 |-> ... ) ` with a closed fact in ` FNS ` ."""
    F = norm(F)
    toks_ = F.split()
    v, body = toks_[1], " ".join(toks_[5:-1])
    pf = Pf()
    X = f"{v} = {d}"
    i = pf.add("id", [], imp(X, X))
    h, bd = pf.cong(X, T_(body), {v: (i, d)})
    F2 = f"( {d} e. NN0 |-> {R(bd)} )"
    c = pf.add("cbvmptv", [h], f"{F} = {F2}")
    q = pf.add("eqeltrri", [c, pf.lem(FNS[F])], f"{F2} e. PrimRec")
    FNS[norm(F2)] = label
    T(label, text, f"{F2} e. PrimRec", done(pf, "", q, f"{F2} e. PrimRec"),
      dv=[f"$d {v} {d} $."])
    return F2, c


SFF2, _ = renamed("prsynfsfpr2", "Version of ~ prsynfsfpr with another "
                      "bound variable.", SFF)
SHF2, _ = renamed("prsynfshpr2", "Version of ~ prsynfshpr with another "
                      "bound variable.", SHF)
MAC["@SFF2"] = norm(SFF2)
MAC["@SHF2"] = norm(SHF2)
SENTM = R(T_("( x e. NN0 |-> ( ( @SFF2 ` ( 1 NCPair x ) ) x. if ( ( @SHF2 ` "
             "x ) = x , 1 , 0 ) ) )"))


def _sent_val(pf, C0):
    pf.put(C0, C0, pf.add("id", [], imp(C0, C0)))
    body = "( ( @SFF2 ` ( 1 NCPair x ) ) x. if ( ( @SHF2 ` x ) = x , 1 , 0 ) )"
    v1, b2 = fvmap(pf, C0, SENTM, "x", body, "n")
    e1 = pf.add("eqcomi", [SFFEQ], f"{SFF2} = {SFF}")
    s1 = pf.use(C0, "prsynfsfpv", [pf.nn0(C0, "1"), pf.nn0(C0, "n")],
                hyps=[e1], F=SFF2, A="1", B="n")
    I1 = "if ( n e. ( SForm ` 1 ) , 1 , 0 )"
    c1, y = pf.cong(C0, b2, {b2[1]: (s1, T_(I1))})
    S1 = "n e. ( SForm ` 1 )"
    ps = f"( {SHF2} ` n ) = n"
    mul = pf.lem("prsynif01mul", ph=S1, ps=ps)
    f1 = pf.add("fveq1i", [pf.add("eqcomi", [SHFEQ], f"{SHF2} = {SHF}")],
                f"( {SHF2} ` n ) = ( {SHF} ` n )")
    f2 = pf.use(S1, "prsynfshval", [pf.add("id", [], imp(S1, S1))], A="n",
                N="1")
    f3 = pf.trans(S1, [pf.a1i(S1, f1), f2])
    f4 = pf.add("eqeq1d", [f3], imp(S1, f"( {ps} <-> ( FSh ` n ) = n )"))
    f5 = pf.add("pm5.32i", [f4], f"( ( {S1} /\\ {ps} ) <-> ( {S1} /\\ "
                                 "( FSh ` n ) = n ) )")
    rhs = f"if ( ( {S1} /\\ ( FSh ` n ) = n ) , 1 , 0 )"
    f6 = pf.add("ax-mp", [f5, pf.lem("ifbi", ph=f"( {S1} /\\ {ps} )",
                                     ps=f"( {S1} /\\ ( FSh ` n ) = n )",
                                     A="1", B="0")],
                f"if ( ( {S1} /\\ {ps} ) , 1 , 0 ) = {rhs}")
    f7 = pf.a1i(C0, pf.add("eqtri", [mul, f6], f"( {I1} x. if ( {ps} , 1 , 0 "
                                               f") ) = {rhs}"))
    return pf.trans(C0, [v1, c1, f7])


SFFEQ = SHFEQ = None


def _sentex():
    global SFFEQ, SHFEQ
    orig = exists_imp

    def valfn(pf, C0):
        nonlocal_eqs(pf)
        return _sent_val(pf, C0)
    return orig("prsynfsent", "The test whether a number is the code of a "
                "semiformula with one bound variable that is unchanged by the "
                "shift ` FSh ` of free variables is primitive recursive.  "
                "This is the second fact about coded syntax used by the first "
                "incompleteness theorem.", "c", SENTM, [("n", "NN0")], None,
                "n", "if ( ( n e. ( SForm ` 1 ) /\\ ( FSh ` n ) = n ) , 1 , "
                "0 )", valfn, dv=["$d c d n x $."])


def nonlocal_eqs(pf):
    """The renaming equations ` SFF = SFF2 ` and ` SHF = SHF2 ` as steps."""
    global SFFEQ, SHFEQ
    out = []
    for F in (SFF, SHF):
        toks_ = norm(F).split()
        v, bd0 = toks_[1], " ".join(toks_[5:-1])
        X = f"{v} = d"
        i = pf.add("id", [], imp(X, X))
        h, bd = pf.cong(X, T_(bd0), {v: (i, "d")})
        out.append(pf.add("cbvmptv", [h], f"{norm(F)} = ( d e. NN0 |-> "
                                          f"{R(bd)} )"))
    SFFEQ, SHFEQ = out


_sentex()
