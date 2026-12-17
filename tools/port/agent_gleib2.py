"""The general Leibniz rule for theories containing the equality axioms
` EQn ` :  for every semiformula ` A ` of level ` N ` and two substitutions
` s ` , ` r ` of closed terms for its bound variables that agree or are
equated by a member of the theory ` t ` below ` N ` , the theory ` t `
proves that the instance by ` s ` implies the instance by ` r ` .  Proved
by the structural induction ~ sformshind , whose quantifier step uses the
property for the shifted body and the rules ~ lknal and ~ lknexn ."""
import agent_gleib as GL
from agent_gleib import mpc, ex, dvl
import agent_gr0p as R
import agent_glk
from agent_glk import Pf, parse, txt, weq, eqhyp
from agent_glkd import prvbi, relex, rexat, negfin, mp

AUTHOR = "opus"

LEM = R.LEM
K = R.K
start, finish, split_top, split_eq, conj, eq, chain = (
    R.start, R.finish, R.split_top, R.split_eq, R.conj, R.eq, R.chain)
agent_glk.WEQ.setdefault("\\/", "orbi12d")
agent_glk.INFIX.add("|`")
agent_glk.CEQ.setdefault("|`", "reseq12d")

S0 = "( SForm ` 0 )"
S1 = "( SForm ` 1 )"
F = f"( ~P {S0} i^i Fin )"
H0 = R.H0
M0 = "( ( STerm ` 0 ) ^m NN0 )"
DT = f"~P {S0}"
FV0 = "( FVar ` 0 )"

LEM.update({
    "trewnbvar": "( ( S e. V /\\ A e. NN0 ) -> ( ( TRewn ` S ) ` ( BVar ` A ) ) = ( S ` A ) )",
    "trewnfvar": "( ( S e. V /\\ A e. NN0 ) -> ( ( TRewn ` S ) ` ( FVar ` A ) ) = ( FVar ` A ) )",
    "trewnzero": "( S e. V -> ( ( TRewn ` S ) ` 0n ) = 0n )",
    "trewnone": "( S e. V -> ( ( TRewn ` S ) ` 1n ) = 1n )",
    "trewnpln": "( ( S e. V /\\ A e. NN0 /\\ B e. NN0 ) -> ( ( TRewn ` S ) ` ( A +n B ) ) = ( ( ( TRewn ` S ) ` A ) +n ( ( TRewn ` S ) ` B ) ) )",
    "trewnmun": "( ( S e. V /\\ A e. NN0 /\\ B e. NN0 ) -> ( ( TRewn ` S ) ` ( A .n B ) ) = ( ( ( TRewn ` S ) ` A ) .n ( ( TRewn ` S ) ` B ) ) )",
    "trewncl": "( ( A e. ( STerm ` N ) /\\ S : NN0 --> ( STerm ` M ) ) -> ( ( TRewn ` S ) ` A ) e. ( STerm ` M ) )",
    "fex": "( ( F : A --> B /\\ A e. C ) -> F e. _V )",
    "nn0ex": "NN0 e. _V",
    "elfzo0z": "( A e. ( 0 ..^ B ) <-> ( A e. NN0 /\\ B e. ZZ /\\ A < B ) )",
    "nn0z": "( N e. NN0 -> N e. ZZ )",
    "stermdm": "( A e. ( STerm ` N ) -> N e. NN0 )",
    "stermfvar": "( ( N e. NN0 /\\ A e. NN0 ) -> ( FVar ` A ) e. ( STerm ` N ) )",
    "elmapi": "( A e. ( B ^m C ) -> A : C --> B )",
    "frewnlemmap": "( S e. ( ( STerm ` M ) ^m NN0 ) -> S e. ( NN0 ^m NN0 ) )",
    "ffn": "( F : A --> B -> F Fn A )",
    "stermzero": "( N e. NN0 -> 0n e. ( STerm ` N ) )",
    "stermone": "( N e. NN0 -> 1n e. ( STerm ` N ) )",
    "stermind": "( ( N e. NN0 /\\ ( ( A. a e. NN0 ( a < N -> ( BVar ` a ) e. S ) /\\ A. a e. NN0 ( FVar ` a ) e. S ) /\\ ( 0n e. S /\\ 1n e. S ) /\\ A. a e. ( S i^i ( STerm ` N ) ) A. b e. ( S i^i ( STerm ` N ) ) ( ( a +n b ) e. S /\\ ( a .n b ) e. S ) ) ) -> ( STerm ` N ) C_ S )",
    "elinel1": "( A e. ( B i^i C ) -> A e. B )",
    "elinel2": "( A e. ( B i^i C ) -> A e. C )",
})

ALL = []


class K2(K):
    """The context of ` agent_gr0p ` , reading compound levels correctly."""

    def sub(self, extra):
        c = K2(self.P, f"( {self.s} /\\ {extra} )", self)
        c.facts[extra] = self.P.s("simpr", [], f"|- ( {c.s} -> {extra} )")
        return c

    def level(self, x, kind):
        pre = f"{x} e. ( {kind} ` "
        k = self.find(pre)
        if k is None or not k.endswith(" )"):
            return None
        return k[len(pre):-2]

    def nn0(self, x):
        L = self.level(x, "STerm")
        if L is not None:
            self.th("stermelnn0", A=x, N=L)
            return
        L = self.level(x, "SForm")
        if L is not None:
            self.cl("sformss", f"( SForm ` {L} ) C_ NN0")
            self.add("sseldd", [f"( SForm ` {L} ) C_ NN0",
                                f"{x} e. ( SForm ` {L} )"], f"{x} e. NN0")
            return
        K.nn0(self, x)


def start2(parts):
    P = Pf()
    H = conj(parts)
    c = K2(P, H, parts=parts)
    for p in parts:
        c.splitall(p)
    return P, H, c


def register(t):
    ALL.append(t)
    LEM[t["label"]] = t["concl"][3:]
    return t


def thm(label, text, concl, steps, dv=()):
    return register(dict(label=label, lean=None, module=None, text=text,
                         hyps=[], concl=concl, steps=steps,
                         dvlines=list(dv)))


def st(x, n):
    return f"{x} e. ( STerm ` {n} )"


def sf(x, n):
    return f"{x} e. ( SForm ` {n} )"


def fto(S, M="0"):
    return f"{S} : NN0 --> ( STerm ` {M} )"


def TR(S, x):
    return f"( ( TRewn ` {S} ) ` {x} )"


def FR(A, S):
    return f"( ( FRewn ` {A} ) ` {S} )"


def LS(S):
    return f"( ( BVar ` 0 ) Consn ( TBSh o. {S} ) )"


def imp(x, y):
    return f"( {x} ->n {y} )"


def fneg(x):
    return f"( FNeg ` {x} )"


def fset(c, S):
    """` S e. _V ` from ` S : NN0 --> ( STerm `` M ) ` ."""
    r = f"{S} e. _V"
    if c.has(r):
        return r
    k = c.find(f"{S} : NN0 --> ")
    if not c.has("NN0 e. _V"):
        c.cl("nn0ex", "NN0 e. _V")
    t = k.split()
    cod = " ".join(t[t.index("-->") + 1:])
    c.th("fex", F=S, A="NN0", B=cod, C="_V")
    return r


def trcl(c, S, x, M="0"):
    """` ( ( TRewn `` S ) `` x ) e. ( STerm `` M ) ` ."""
    r = st(TR(S, x), M)
    if c.has(r):
        return r
    k = c.find(f"{x} e. ( STerm ` ")
    c.th("trewncl", A=x, N=k.split()[-2], S=S, M=M)
    return r


# Terms.

def termlem():
    """Provable equality of the substituted terms, by ~ stermind ."""
    hyp = "A. j e. ( 0 ..^ N ) T |-n ( ( S ` j ) =n ( R ` j ) )"
    parts = [H0, conj([st("A", "N"), conj([fto("S"), fto("R")])]), hyp]
    P, H, c = start2(parts)
    c.th("stermdm", A="A", N="N")
    for v in ("S", "R"):
        fset(c, v)

    def px(X):
        return f"T |-n ( {TR('S', X)} =n {TR('R', X)} )"
    SET = f"{{ x e. NN0 | {px('x')} }}"

    def tin(X):
        new, e = eqhyp(P, px("x"), "x", X)
        assert new == px(X)
        return P.s("elrab", [e],
                   f"|- ( {X} e. {SET} <-> ( {X} e. NN0 /\\ {px(X)} ) )")

    def memb(d, X):
        d.need(f"{X} e. NN0")
        cj = f"( {X} e. NN0 /\\ {px(X)} )"
        d.add("jca", [f"{X} e. NN0", px(X)], cj)
        r = f"{X} e. {SET}"
        d.facts[r] = d.P.s("sylibr", [d.get(cj), tin(X)],
                           f"|- ( {d.s} -> {r} )")
        return r

    def unmemb(d, X):
        cj = f"( {X} e. NN0 /\\ {px(X)} )"
        d.facts[cj] = d.P.s("sylib", [d.get(f"{X} e. {SET}"), tin(X)],
                            f"|- ( {d.s} -> {cj} )")
        d.add("simprd", [cj], px(X))
        return px(X)

    def refl(d, X, eu, ev):
        d.th("eqthnprefl", T="T", A=X)
        e = eq(f"( {TR('S', X)} =n {TR('R', X)} )", f"( {X} =n {X} )")
        d.add("oveq12d", [eu, ev], e)
        d.add("breqtrrd", [f"T |-n ( {X} =n {X} )", e], px(X))
        return memb(d, X)

    # Bound variables below the level.
    c1 = c.sub("a e. NN0")
    c2 = c1.sub("a < N")
    c2.th("nn0z", N="N")
    c2.need("( a e. NN0 /\\ N e. ZZ /\\ a < N )")
    bi = c2.th("elfzo0z", A="a", B="N")
    c2.add("mpbird", ["( a e. NN0 /\\ N e. ZZ /\\ a < N )", bi],
           "a e. ( 0 ..^ N )")
    h = c2.inst(hyp, ["a"])
    ba = "( BVar ` a )"
    eu = c2.th("trewnbvar", S="S", V="_V", A="a")
    ev = c2.th("trewnbvar", S="R", V="_V", A="a")
    e = eq(f"( {TR('S', ba)} =n {TR('R', ba)} )", h[len("T |-n "):])
    c2.add("oveq12d", [eu, ev], e)
    c2.add("breqtrrd", [h, e], px(ba))
    m = memb(c2, ba)
    i1 = ex(c2, "a < N", m)
    hb = R.rr(c1, i1, "a", "NN0")
    # Free variables.
    c1 = c.sub("a e. NN0")
    fa = "( FVar ` a )"
    c1.th("stermfvar", N="0", A="a")
    eu = c1.th("trewnfvar", S="S", V="_V", A="a")
    ev = c1.th("trewnfvar", S="R", V="_V", A="a")
    hf = R.rr(c1, refl(c1, fa, eu, ev), "a", "NN0")
    # Constants.
    hc = []
    for X, k in (("0n", "zero"), ("1n", "one")):
        c.th(f"sterm{k}", N="0")
        eu = c.th(f"trewn{k}", S="S", V="_V")
        ev = c.th(f"trewn{k}", S="R", V="_V")
        hc.append(refl(c, X, eu, ev))
    # Sums and products.
    UU = f"( {SET} i^i ( STerm ` N ) )"
    ab = f"( a e. {UU} /\\ b e. {UU} )"
    d = c.sub(ab)
    d.splitall(ab)
    for v in ("a", "b"):
        d.th("elinel1", A=v, B=SET, C="( STerm ` N )")
        d.th("elinel2", A=v, B=SET, C="( STerm ` N )")
        unmemb(d, v)
        trcl(d, "S", v)
        trcl(d, "R", v)
    ms = []
    for o, k, lab in (("+n", "pln", "eqthnpadd"), (".n", "mun", "eqthnpmul")):
        X = f"( a {o} b )"
        eu = d.th(f"trewn{k}", S="S", V="_V", A="a", B="b")
        ev = d.th(f"trewn{k}", S="R", V="_V", A="a", B="b")
        im = d.th(lab, T="T", A=TR("S", "a"), B=TR("R", "a"),
                  C=TR("S", "b"), D=TR("R", "b"))
        r = mpc(d, im)
        e = eq(f"( {TR('S', X)} =n {TR('R', X)} )", r[len("T |-n "):])
        d.add("oveq12d", [eu, ev], e)
        d.add("breqtrrd", [r, e], px(X))
        ms.append(memb(d, X))
    both = f"( {ms[0]} /\\ {ms[1]} )"
    d.add("jca", ms, both)
    ho = f"A. a e. {UU} A. b e. {UU} {both}"
    c.facts[ho] = P.s("ralrimivva", [d.get(both)], f"|- ( {H} -> {ho} )")
    ss = c.th("stermind", N="N", S=SET)
    r = f"A e. {SET}"
    c.add("sseldd", [ss, st("A", "N")], r)
    goal = unmemb(c, "A")
    return thm(
        "prvnletm",
        "Leibniz rule for simultaneous substitution in terms:  if a theory "
        "containing the equality axioms proves ` ( ( S `` j ) =n ( R `` j ) ) "
        "` for every bound variable ` j ` below the level of the term ` A ` , "
        "it proves that the two substituted terms are equal.  Proved by "
        "induction with ~ stermind , using ~ eqthnpadd and ~ eqthnpmul .",
        finish(P, H, goal), P.steps,
        dvl(["a", "b", "j", "x"], ["A", "N", "R", "S", "T"]))

LEM.update({
    "frewneq": "( ( S e. ( NN0 ^m NN0 ) /\\ ( A e. NN0 /\\ B e. NN0 ) /\\ ( ( ( TRewn ` S ) ` A ) e. NN0 /\\ ( ( TRewn ` S ) ` B ) e. NN0 ) ) -> ( ( FRewn ` ( A =n B ) ) ` S ) = ( ( ( TRewn ` S ) ` A ) =n ( ( TRewn ` S ) ` B ) ) )",
    "frewnne": "( ( S e. ( NN0 ^m NN0 ) /\\ ( A e. NN0 /\\ B e. NN0 ) /\\ ( ( ( TRewn ` S ) ` A ) e. NN0 /\\ ( ( TRewn ` S ) ` B ) e. NN0 ) ) -> ( ( FRewn ` ( A =/=n B ) ) ` S ) = ( ( ( TRewn ` S ) ` A ) =/=n ( ( TRewn ` S ) ` B ) ) )",
    "frewnlt": "( ( S e. ( NN0 ^m NN0 ) /\\ ( A e. NN0 /\\ B e. NN0 ) /\\ ( ( ( TRewn ` S ) ` A ) e. NN0 /\\ ( ( TRewn ` S ) ` B ) e. NN0 ) ) -> ( ( FRewn ` ( A <n B ) ) ` S ) = ( ( ( TRewn ` S ) ` A ) <n ( ( TRewn ` S ) ` B ) ) )",
    "frewnnlt": "( ( S e. ( NN0 ^m NN0 ) /\\ ( A e. NN0 /\\ B e. NN0 ) /\\ ( ( ( TRewn ` S ) ` A ) e. NN0 /\\ ( ( TRewn ` S ) ` B ) e. NN0 ) ) -> ( ( FRewn ` ( A -.<n B ) ) ` S ) = ( ( ( TRewn ` S ) ` A ) -.<n ( ( TRewn ` S ) ` B ) ) )",
    "frewntop": "( S e. ( NN0 ^m NN0 ) -> ( ( FRewn ` T.n ) ` S ) = T.n )",
    "frewnbot": "( S e. ( NN0 ^m NN0 ) -> ( ( FRewn ` F.n ) ` S ) = F.n )",
    "frewnan": "( ( S e. ( NN0 ^m NN0 ) /\\ ( A e. NN0 /\\ B e. NN0 ) /\\ ( ( ( FRewn ` A ) ` S ) e. NN0 /\\ ( ( FRewn ` B ) ` S ) e. NN0 ) ) -> ( ( FRewn ` ( A /\\n B ) ) ` S ) = ( ( ( FRewn ` A ) ` S ) /\\n ( ( FRewn ` B ) ` S ) ) )",
    "frewnor": "( ( S e. ( NN0 ^m NN0 ) /\\ ( A e. NN0 /\\ B e. NN0 ) /\\ ( ( ( FRewn ` A ) ` S ) e. NN0 /\\ ( ( FRewn ` B ) ` S ) e. NN0 ) ) -> ( ( FRewn ` ( A \\/n B ) ) ` S ) = ( ( ( FRewn ` A ) ` S ) \\/n ( ( FRewn ` B ) ` S ) ) )",
    "frewnal": "( ( S e. ( NN0 ^m NN0 ) /\\ A e. NN0 /\\ ( ( FRewn ` A ) ` ( ( BVar ` 0 ) Consn ( TBSh o. S ) ) ) e. NN0 ) -> ( ( FRewn ` ( A.n ` A ) ) ` S ) = ( A.n ` ( ( FRewn ` A ) ` ( ( BVar ` 0 ) Consn ( TBSh o. S ) ) ) ) )",
    "frewnex": "( ( S e. ( NN0 ^m NN0 ) /\\ A e. NN0 /\\ ( ( FRewn ` A ) ` ( ( BVar ` 0 ) Consn ( TBSh o. S ) ) ) e. NN0 ) -> ( ( FRewn ` ( E.n ` A ) ) ` S ) = ( E.n ` ( ( FRewn ` A ) ` ( ( BVar ` 0 ) Consn ( TBSh o. S ) ) ) ) )",
    "elfzonn0": "( K e. ( 0 ..^ N ) -> K e. NN0 )",
    "rsp": "( A. x e. A ph -> ( x e. A -> ph ) )",
    "eqthnpsfeq": "( ( A e. ( STerm ` N ) /\\ B e. ( STerm ` N ) ) -> ( A =n B ) e. ( SForm ` N ) )",
    "eqthnpsflt": "( ( A e. ( STerm ` N ) /\\ B e. ( STerm ` N ) ) -> ( A <n B ) e. ( SForm ` N ) )",
    "fnegne": "( ( A e. NN0 /\\ B e. NN0 ) -> ( FNeg ` ( A =/=n B ) ) = ( A =n B ) )",
    "fnegnlt": "( ( A e. NN0 /\\ B e. NN0 ) -> ( FNeg ` ( A -.<n B ) ) = ( A <n B ) )",
    "sformaln": "( ( N e. NN0 /\\ A e. NN0 ) -> ( ( A.n ` A ) e. ( SForm ` N ) <-> A e. ( SForm ` ( N + 1 ) ) ) )",
    "sformexn": "( ( N e. NN0 /\\ A e. NN0 ) -> ( ( E.n ` A ) e. ( SForm ` N ) <-> A e. ( SForm ` ( N + 1 ) ) ) )",
    "frewncl": "( ( A e. ( SForm ` N ) /\\ S : NN0 --> ( STerm ` M ) ) -> ( ( FRewn ` A ) ` S ) e. ( SForm ` M ) )",
    "frewnliftf": "( S : NN0 --> ( STerm ` M ) -> ( ( BVar ` 0 ) Consn ( TBSh o. S ) ) : NN0 --> ( STerm ` ( M + 1 ) ) )",
    "peano2nn0": "( N e. NN0 -> ( N + 1 ) e. NN0 )",
    "sfnegdm": "( A e. ( SForm ` N ) -> N e. NN0 )",
})


def sentence_facts(c, T):
    """` T e. _V ` from ` T C_ ( SForm `` 0 ) ` ."""
    if not c.has(f"{T} e. _V"):
        c.th("ssexg", A=T, B=S0, C="_V")


def dedr(c, T, X, goal):
    """From ` ( T u. { X } ) |-n goal ` , ` T |-n ( X ->n goal ) ` ."""
    im = c.th("prvnddedr", A=X, T=T, B=goal)
    return mpc(c, im)


def lid():
    P, H, c = start2([f"T C_ {S0}", sf("A", "0")])
    sentence_facts(c, "T")
    tp = R.ext(c, "T", "A")
    goal = dedr(c, "T", "A", "A")
    return thm("prvnleid",
               "Every formula implies itself:  ` T ` proves ` ( A ->n A ) ` , "
               "by the deduction theorem ~ prvnddedr .",
               finish(P, H, goal), P.steps)


def lcon():
    P, H, c = start2([f"T C_ {S0}", conj([sf("A", "0"), sf("B", "0")]),
                      f"T |-n {imp('A', 'B')}"])
    sentence_facts(c, "T")
    nb = fneg("B")
    c.th("sfnegcl", A="B", N="0")
    tp = R.ext(c, "T", nb)
    R.lift(c, "T", tp, imp("A", "B"))
    c.th("eqthnpmt", T=tp, A="A", B="B")
    goal = dedr(c, "T", nb, fneg("A"))
    return thm("prvnlecon",
               "Contraposition:  if ` T ` proves ` ( A ->n B ) ` , it proves "
               "the implication from the negation of ` B ` to the negation "
               "of ` A ` , by ~ eqthnpmt and the deduction theorem "
               "~ prvnddedr .",
               finish(P, H, goal), P.steps)


def latomi(label, op):
    terms = conj([conj([st("A", "0"), st("B", "0")]),
                  conj([st("C", "0"), st("D", "0")])])
    P, H, c = start2([H0, terms,
                      conj(["T |-n ( A =n C )", "T |-n ( B =n D )"])])
    sentence_facts(c, "T")
    X = f"( A {op} B )"
    tp = R.ext(c, "T", X)
    c.add("sstrd", ["EQn C_ T", f"T C_ {tp}"], f"EQn C_ {tp}")
    R.lift(c, "T", tp, "( A =n C )")
    R.lift(c, "T", tp, "( B =n D )")
    if op == "=n":
        mpc(c, c.th("eqthnpsym", T=tp, A="A", B="C"))
        mpc(c, c.th("eqthnptr", T=tp, A="C", B="A", C="B"))
        mpc(c, c.th("eqthnptr", T=tp, A="C", B="B", C="D"))
    else:
        mpc(c, c.th("eqthnplt", T=tp, A="A", B="C", C="B", D="D"))
    goal = dedr(c, "T", X, f"( C {op} D )")
    word = "equation" if op == "=n" else "order atom"
    how = ("~ eqthnpsym and ~ eqthnptr" if op == "=n" else "~ eqthnplt")
    return thm(label,
               f"Congruence of the {word} of closed terms for provable "
               f"equality:  if ` T ` proves ` ( A =n C ) ` and "
               f"` ( B =n D ) ` , it proves ` ( ( A {op} B ) ->n "
               f"( C {op} D ) ) ` , by {how} and the deduction theorem "
               "~ prvnddedr .",
               finish(P, H, goal), P.steps)


def lbini(label, op):
    forms = conj([conj([sf("A", "0"), sf("B", "0")]),
                  conj([sf("C", "0"), sf("D", "0")])])
    P, H, c = start2([f"T C_ {S0}", forms,
                      conj([f"T |-n {imp('A', 'C')}",
                            f"T |-n {imp('B', 'D')}"])])
    sentence_facts(c, "T")
    X = f"( A {op} B )"
    tp = R.ext(c, "T", X)
    R.lift(c, "T", tp, imp("A", "C"))
    R.lift(c, "T", tp, imp("B", "D"))
    if op == "/\\n":
        c.th("eqthnpan1", A="A", B="B", T=tp)
        c.th("eqthnpan2", A="A", B="B", T=tp)
        c.th("prvndmp", B="C", T=tp, A="A")
        c.th("prvndmp", B="D", T=tp, A="B")
        c.th("prvnlani", T=tp, A="C", B="D")
        how = "~ eqthnpan1 , ~ eqthnpan2 , ~ prvndmp and ~ prvnlani"
    else:
        c.th("prvnlorm", T=tp, A="A", B="B", C="C", D="D")
        how = "~ prvnlorm"
    goal = dedr(c, "T", X, f"( C {op} D )")
    word = "conjunction" if op == "/\\n" else "disjunction"
    return thm(label,
               f"Monotonicity of {word} under provable implication:  if "
               "` T ` proves ` ( A ->n C ) ` and ` ( B ->n D ) ` , it proves "
               f"` ( ( A {op} B ) ->n ( C {op} D ) ) ` , by {how} and the "
               "deduction theorem ~ prvnddedr .",
               finish(P, H, goal), P.steps)


# The property and the condition.

def CI(N, t="t", s="s", r="r", i="i"):
    return (f"A. {i} e. ( 0 ..^ {N} ) ( ( {s} ` {i} ) = ( {r} ` {i} ) \\/ "
            f"( ( {s} ` {i} ) =n ( {r} ` {i} ) ) e. {t} )")


def COND(N, t="t", s="s", r="r", i="i"):
    return f"( EQn C_ {t} /\\ {CI(N, t, s, r, i)} )"


def EQS(N, T, S, Rr, i="j"):
    return f"A. {i} e. ( 0 ..^ {N} ) {T} |-n ( ( {S} ` {i} ) =n ( {Rr} ` {i} ) )"


def GOAL(A, t="t", s="s", r="r"):
    return f"{t} |-n {imp(FR(A, s), FR(A, r))}"


def PP(N, A, t="t", s="s", r="r", i="i"):
    return (f"A. {t} e. {DT} A. {s} e. {M0} A. {r} e. {M0} "
            f"( {COND(N, t, s, r, i)} -> {GOAL(A, t, s, r)} )")


def lcnd():
    parts = [H0, conj([fto("S"), fto("R")]), CI("N", "T", "S", "R")]
    P, H, c = start2(parts)
    sentence_facts(c, "T")
    c1 = c.sub("j e. ( 0 ..^ N )")
    c1.th("elfzonn0", K="j", N="N")
    si, ri = "( S ` j )", "( R ` j )"
    c1.add("ffvelcdmd", [fto("S"), "j e. NN0"], st(si, "0"))
    c1.add("ffvelcdmd", [fto("R"), "j e. NN0"], st(ri, "0"))
    d = c1.inst(CI("N", "T", "S", "R"), ["j"])
    a, b = split_top(d, "\\/")
    goal = f"T |-n ( {si} =n {ri} )"
    cl = c1.sub(a)
    cl.th("eqthnprefl", T="T", A=si)
    e = eq(f"( {si} =n {si} )", f"( {si} =n {ri} )")
    cl.add("oveq2d", [a], e)
    cl.add("breqtrd", [f"T |-n ( {si} =n {si} )", e], goal)
    cr = c1.sub(b)
    cr.th("prvnax", T="T", V="_V", A=f"( {si} =n {ri} )")
    c1.facts[goal] = P.s("mpjaodan", [cl.get(goal), cr.get(goal), c1.get(d)],
                         f"|- ( {c1.s} -> {goal} )")
    g2 = mpc(c1, c1.th("eqthnpsym", T="T", A=si, B=ri))
    r1 = R.rr(c1, goal, "j", "( 0 ..^ N )")
    r2 = R.rr(c1, g2, "j", "( 0 ..^ N )")
    both = conj([r1, r2])
    c.add("jca", [r1, r2], both)
    return thm("prvnlecnd",
               "The condition of the Leibniz rule gives provable equations:  "
               "if every pair of values below ` N ` is equal or its equation "
               "is a member of ` T ` , then ` T ` proves the equations in "
               "both directions, by ~ eqthnprefl , ~ prvnax and "
               "~ eqthnpsym .",
               finish(P, H, both), P.steps,
               dvl(["i", "j"], ["N", "R", "S", "T"]))


def spec(c, fact, v):
    """From ` A. v e. D body ` and ` v e. D ` in context, ` body ` ."""
    n = parse(fact)
    assert n[0] == "ral" and n[2] == v, fact
    dom, body = txt(n[3]), txt(n[4])
    s = c.P.s("rsp", [], f"|- ( {fact} -> ( {v} e. {dom} -> {body} ) )")
    c.add("syl", [fact, s], f"( {v} e. {dom} -> {body} )")
    c.add("mpd", [f"{v} e. {dom}", f"( {v} e. {dom} -> {body} )"], body)
    return body


def usepp(c, N, A, t, s, r):
    """From ` PP ( N , A ) ` in the context of ~ gen , ` GOAL ( A ) ` for
    the context names ` t ` , ` s ` , ` r ` ."""
    f = c.inst(PP(N, A), [t, s, r])
    return mpc(c, f)


def gen(c, N, A, bodyf):
    """Proves ` PP ( N , A ) ` in context ` c ` ; ` bodyf ( d , t , s , r ) `
    proves ` GOAL ( A ) ` in the context with names ` u ` , ` v ` , ` w ` and
    the condition, where the facts of the condition are recorded.  The
    names are renamed to ` t ` , ` s ` , ` r ` at the end."""
    P = c.P
    t, s, r = "u", "v", "w"
    c1 = c.sub(f"{t} e. {DT}")
    c2 = c1.sub(f"{s} e. {M0}")
    c3 = c2.sub(f"{r} e. {M0}")
    cond = COND(N, t, s, r)
    d = c3.sub(cond)
    d.splitall(cond)
    d.th("elpwi", A=t, B=S0)
    d.th("vex", t=t)
    for v in (s, r):
        d.th("elmapi", A=v, B="( STerm ` 0 )", C="NN0")
        d.th("frewnlemmap", S=v, M="0")
        d.th("vex", t=v)
    both = d.th("prvnlecnd", T=t, S=s, R=r, N=N)
    d.splitall(both)
    goal = bodyf(d, t, s, r)
    assert goal == GOAL(A, t, s, r), (goal, GOAL(A, t, s, r))
    i1 = ex(d, cond, goal)
    a1 = R.rr(c3, i1, r, M0)
    a2 = R.rr(c2, a1, s, M0)
    a3 = R.rr(c1, a2, t, DT)
    body = [f"( {COND(N, *x)} -> {GOAL(A, *x)} )"
            for x in (("u", "v", "w"), ("t", "v", "w"), ("t", "s", "w"),
                      ("t", "s", "r"))]
    hs = [eqhyp(P, body[0], "u", "t")[1], eqhyp(P, body[1], "v", "s")[1],
          eqhyp(P, body[2], "w", "r")[1]]
    goal = PP(N, A)
    bi = P.s("cbvral3vw", hs, f"|- ( {a3} <-> {goal} )")
    c.add("sylib", [a3, bi], goal)
    return goal


def rwgoal(d, got, ex_s, ex_r, t="u"):
    """From ` t |-n ( X ->n Y ) ` and ` X' = X ` , ` Y' = Y ` , the goal
    ` t |-n ( X' ->n Y' ) ` ."""
    xs, x = split_eq(ex_s)
    ys, y = split_eq(ex_r)
    assert got == f"{t} |-n {imp(x, y)}", (got, x, y)
    e = eq(imp(xs, ys), imp(x, y))
    d.add("oveq12d", [ex_s, ex_r], e)
    g = f"{t} |-n {imp(xs, ys)}"
    d.add("breqtrrd", [got, e], g)
    return g


BVS = ["i", "j", "r", "s", "t", "u", "v", "w"]


def latom():
    parts = ["N e. NN0", conj([st("A", "N"), st("B", "N")])]
    P, H, c = start2(parts)
    goals = []
    for op, base, neg, fneq in (("=n", "eqi", "=/=n", "fnegeq"),
                                ("<n", "lti", "-.<n", "fneglt")):
        for X, negd in ((f"( A {op} B )", False), (f"( A {neg} B )", True)):
            def bodyf(d, t, s, r, op=op, base=base, neg=neg, fneq=fneq,
                      X=X, negd=negd):
                for v in (s, r):
                    for x in ("A", "B"):
                        trcl(d, v, x)
                for x in ("A", "B"):
                    d.th("prvnletm", T=t, A=x, N="N", S=s, R=r)
                    d.th("prvnletm", T=t, A=x, N="N", S=r, R=s)
                sA, sB, rA, rB = (TR(s, "A"), TR(s, "B"), TR(r, "A"),
                                  TR(r, "B"))
                lab = "prvnle" + base
                stem = {"=n": "eq", "<n": "lt", "=/=n": "ne",
                        "-.<n": "nlt"}
                if not negd:
                    g = d.th(lab, T=t, A=sA, B=sB, C=rA, D=rB)
                    es = d.th("frewn" + stem[op], S=s, A="A", B="B")
                    er = d.th("frewn" + stem[op], S=r, A="A", B="B")
                    return rwgoal(d, g, es, er, t)
                g = d.th(lab, T=t, A=rA, B=rB, C=sA, D=sB)
                g = d.th("prvnlecon", T=t, A=f"( {rA} {op} {rB} )",
                         B=f"( {sA} {op} {sB} )")
                eqs = []
                for v, a, b in ((s, sA, sB), (r, rA, rB)):
                    e1 = d.th("frewn" + stem[neg], S=v, A="A", B="B")
                    e2 = d.th(fneq, A=a, B=b)
                    e3 = eq(FR(X, v), fneg(f"( {a} {op} {b} )"))
                    d.add("eqtr4d", [e1, e2], e3)
                    eqs.append(e3)
                return rwgoal(d, g, eqs[0], eqs[1], t)
            goals.append(gen(c, "N", X, bodyf))
    g1 = conj(goals[:2])
    g2 = conj(goals[2:])
    c.add("jca", goals[:2], g1)
    c.add("jca", goals[2:], g2)
    goal = conj([g1, g2])
    c.add("jca", [g1, g2], goal)
    return thm("prvnleat",
               "The Leibniz property holds for the four kinds of atomic "
               "formulas of two terms of level ` N ` :  the terms are "
               "provably equal by ~ prvnletm , ~ prvnleeqi and ~ prvnlelti "
               "give the implications, and ~ prvnlecon those for the "
               "negated atoms.",
               finish(P, H, goal), P.steps, dvl(BVS, ["A", "B", "N"]))


def lconst():
    P, H, c = start2(["N e. NN0"])
    goals = []
    for X, k in (("T.n", "top"), ("F.n", "bot")):
        def bodyf(d, t, s, r, X=X, k=k):
            if X == "T.n":
                d.th("sformtop", N="0")
            g = d.th("prvnleid", T=t, A=X)
            es = d.th("frewn" + k, S=s)
            er = d.th("frewn" + k, S=r)
            return rwgoal(d, g, es, er, t)
        goals.append(gen(c, "N", X, bodyf))
    goal = conj(goals)
    c.add("jca", goals, goal)
    return thm("prvnlecst",
               "The Leibniz property holds for the true and the false "
               "formula, which substitution does not change, by "
               "~ prvnleid .",
               finish(P, H, goal), P.steps, dvl(BVS, ["N"]))


def fr0(c, A, S):
    r = sf(FR(A, S), "0")
    if not c.has(r):
        c.th("frewncl", A=A, N=c.level(A, "SForm"), S=S, M="0")
    return r


def lbin():
    parts = ["N e. NN0", conj([sf("A", "N"), sf("B", "N")])]
    P, H, c = start2(parts)
    hy = conj([PP("N", "A"), PP("N", "B")])
    c = c.sub(hy)
    c.splitall(hy)
    goals = []
    for op, k, lab in (("/\\n", "an", "prvnleani"), ("\\/n", "or", "prvnleori")):
        X = f"( A {op} B )"

        def bodyf(d, t, s, r, op=op, k=k, lab=lab):
            for v in (s, r):
                for x in ("A", "B"):
                    fr0(d, x, v)
            usepp(d, "N", "A", t, s, r)
            usepp(d, "N", "B", t, s, r)
            g = d.th(lab, T=t, A=FR("A", s), B=FR("B", s),
                     C=FR("A", r), D=FR("B", r))
            es = d.th("frewn" + k, S=s, A="A", B="B")
            er = d.th("frewn" + k, S=r, A="A", B="B")
            return rwgoal(d, g, es, er, t)
        goals.append(gen(c, "N", X, bodyf))
    goal = conj(goals)
    c.add("jca", goals, goal)
    i = ex(c, hy, goal)
    return thm("prvnlebin",
               "The Leibniz property is preserved by conjunction and "
               "disjunction, by ~ prvnleani and ~ prvnleori .",
               finish(P, start2(parts)[1], i), P.steps,
               dvl(BVS, ["A", "B", "N"]))


# The quantifier step.

LEM.update({
    "funimass4": "( ( Fun F /\\ A C_ dom F ) -> ( ( F \" A ) C_ B <-> A. x e. A ( F ` x ) e. B ) )",
    "fndm": "( F Fn A -> dom F = A )",
    "fnfun": "( F Fn A -> Fun F )",
    "fshfn": "FSh Fn NN0",
    "fnegfn": "FNeg Fn NN0",
    "sformopshcl": "( A e. ( SForm ` N ) -> ( FSh ` A ) e. ( SForm ` N ) )",
    "fvelimab": "( ( F Fn A /\\ B C_ A ) -> ( C e. ( F \" B ) <-> E. x e. B ( F ` x ) = C ) )",
    "fnssres": "( ( F Fn A /\\ B C_ A ) -> ( F |` B ) Fn B )",
    "resima2": "( B C_ C -> ( ( A |` C ) \" B ) = ( A \" B ) )",
    "df-ima": "( A \" B ) = ran ( A |` B )",
    "fipreima": "( ( F Fn B /\\ A C_ ran F /\\ A e. Fin ) -> E. c e. ( ~P B i^i Fin ) ( F \" c ) = A )",
    "sfnegopsh": "( A e. ( SForm ` N ) -> ( FSh ` ( FNeg ` A ) ) = ( FNeg ` ( FSh ` A ) ) )",
    "imaundi": "( A \" ( B u. C ) ) = ( ( A \" B ) u. ( A \" C ) )",
    "unass": "( ( A u. B ) u. C ) = ( A u. ( B u. C ) )",
    "un23": "( ( A u. B ) u. C ) = ( ( A u. C ) u. B )",
    "prcom": "{ A , B } = { B , A }",
    "df-pr": "{ A , B } = ( { A } u. { B } )",
    "lknor": "( ( S e. ( ~P ( SForm ` 0 ) i^i Fin ) /\\ A e. ( SForm ` 0 ) /\\ B e. ( SForm ` 0 ) ) -> ( ( S u. { A , B } ) e. LKn -> ( S u. { ( A \\/n B ) } ) e. LKn ) )",
    "lknal": "( ( S e. ( ~P ( SForm ` 0 ) i^i Fin ) /\\ A e. ( SForm ` 1 ) ) -> ( ( ( FSh \" S ) u. { ( 0 ( FSubst ` ( FSh ` A ) ) ( FVar ` 0 ) ) } ) e. LKn -> ( S u. { ( A.n ` A ) } ) e. LKn ) )",
    "lknexn": "( ( S e. ( ~P ( SForm ` 0 ) i^i Fin ) /\\ A e. ( SForm ` 1 ) /\\ U e. ( STerm ` 0 ) ) -> ( ( S u. { ( 0 ( FSubst ` A ) U ) } ) e. LKn -> ( S u. { ( E.n ` A ) } ) e. LKn ) )",
    "fshex": "( ( A e. NN0 /\\ ( FSh ` A ) e. NN0 ) -> ( FSh ` ( E.n ` A ) ) = ( E.n ` ( FSh ` A ) ) )",
    "fshal": "( ( A e. NN0 /\\ ( FSh ` A ) e. NN0 ) -> ( FSh ` ( A.n ` A ) ) = ( A.n ` ( FSh ` A ) ) )",
    "fnegal": "( A e. NN0 -> ( FNeg ` ( A.n ` A ) ) = ( E.n ` ( FNeg ` A ) ) )",
    "fnegex": "( A e. NN0 -> ( FNeg ` ( E.n ` A ) ) = ( A.n ` ( FNeg ` A ) ) )",
    "imafi": "( ( Fun F /\\ X e. Fin ) -> ( F \" X ) e. Fin )",
    "unfi": "( ( A e. Fin /\\ B e. Fin ) -> ( A u. B ) e. Fin )",
    "snfi": "{ A } e. Fin",
    "fcexnn0": "( A e. NN0 -> ( E.n ` A ) e. NN0 )",
    "0p1e1": "( 0 + 1 ) = 1",
})


def imsh():
    P, H, c = start2(["W C_ ( SForm ` N )"])
    SN = "( SForm ` N )"
    c.cl("sformss", f"{SN} C_ NN0")
    c.add("sstrd", [f"W C_ {SN}", f"{SN} C_ NN0"], "W C_ NN0")
    gs = []
    for Fn, lab in (("FSh", "sformopshcl"), ("FNeg", "sfnegcl")):
        c.th(Fn.lower() + "fn")
        c.th("fnfun", F=Fn, A="NN0")
        c.th("fndm", F=Fn, A="NN0")
        c.add("sseqtrrd", ["W C_ NN0", f"dom {Fn} = NN0"], f"W C_ dom {Fn}")
        bi = c.th("funimass4", F=Fn, A="W", B=SN)
        d = c.sub("x e. W")
        d.add("sseldd", [f"W C_ {SN}", "x e. W"], sf("x", "N"))
        d.th(lab, A="x", N="N")
        al = R.rr(d, sf(f"( {Fn} ` x )", "N"), "x", "W")
        g = f'( {Fn} " W ) C_ {SN}'
        c.add("mpbird", [al, bi], g)
        gs.append(g)
    goal = conj(gs)
    c.add("jca", gs, goal)
    return thm("prvnleimsh",
               "The images of a set of semiformulas of level ` N ` under the "
               "shift ` FSh ` and under the negation ` FNeg ` are sets of "
               "semiformulas of level ` N ` , by ~ sformopshcl and "
               "~ sfnegcl .",
               finish(P, H, goal), P.steps, dvl(["x"], ["N", "W"]))


def negsh():
    SN = "( SForm ` N )"
    P, H, c = start2([f"W C_ {SN}"])
    both = c.th("prvnleimsh", W="W", N="N")
    c.splitall(both)
    c.cl("sformss", f"{SN} C_ NN0")
    for X in ('( FSh " W )', '( FNeg " W )', "W"):
        c.add("sstrd", [f"{X} C_ {SN}", f"{SN} C_ NN0"], f"{X} C_ NN0")
    c.th("fshfn")
    c.th("fnegfn")
    d = c
    L = '( FNeg " ( FSh " W ) )'
    Rr = '( FSh " ( FNeg " W ) )'
    b1 = d.th("fvelimab", F="FNeg", A="NN0", B='( FSh " W )', C="x", x="y")
    e1 = split_top(b1, "<->")[1]
    _, h = eqhyp(P, "( FNeg ` y ) = x", "y", "( FSh ` z )")
    m1 = "E. z e. W ( FNeg ` ( FSh ` z ) ) = x"
    b2 = f"( {e1} <-> {m1} )"
    d.app("rexima", ["FSh Fn NN0", "W C_ NN0"], b2, hyps=[h])
    m2 = "E. z e. W ( FSh ` ( FNeg ` z ) ) = x"
    dz = d.sub("z e. W")
    dz.add("sseldd", [f"W C_ {SN}", "z e. W"], sf("z", "N"))
    e = dz.th("sfnegopsh", A="z", N="N")
    l, r = split_eq(e)
    dz.add("eqcomd", [e], eq(r, l))
    inner = f"( ( FNeg ` ( FSh ` z ) ) = x <-> ( FSh ` ( FNeg ` z ) ) = x )"
    dz.add("eqeq1d", [eq(r, l)], inner)
    b3 = f"( {m1} <-> {m2} )"
    d.facts[b3] = P.s("rexbidva", [dz.get(inner)], f"|- ( {d.s} -> {b3} )")
    b5 = d.th("fvelimab", F="FSh", A="NN0", B='( FNeg " W )', C="x", x="y")
    e5 = split_top(b5, "<->")[1]
    _, h2 = eqhyp(P, "( FSh ` y ) = x", "y", "( FNeg ` z )")
    b4 = f"( {e5} <-> {m2} )"
    d.app("rexima", ["FNeg Fn NN0", "W C_ NN0"], b4, hyps=[h2])
    x1 = f"( x e. {L} <-> {m1} )"
    d.add("bitrd", [b1, b2], x1)
    x2 = f"( x e. {L} <-> {m2} )"
    d.add("bitrd", [x1, b3], x2)
    x3 = f"( x e. {L} <-> {e5} )"
    d.add("bitr4d", [x2, b4], x3)
    x4 = f"( x e. {L} <-> x e. {Rr} )"
    d.add("bitr4d", [x3, b5], x4)
    goal = eq(L, Rr)
    c.facts[goal] = P.s("eqrdv", [c.get(x4)], f"|- ( {H} -> {goal} )")
    return thm("prvnlenegsh",
               "Negation commutes with the shift on images of sets of "
               "semiformulas, by ~ sfnegopsh .",
               finish(P, H, goal), P.steps, dvl(["x", "y", "z"], ["N", "W"]))


def lfi():
    FT = '( FSh " T )'
    P, H, c = start2(["T C_ NN0", f"U e. ( ~P {FT} i^i Fin )"])
    c.unfpw("U", FT)
    c.th("fshfn")
    RT = "( FSh |` T )"
    c.th("fnssres", F="FSh", A="NN0", B="T")
    c.cl("df-ima", f"{FT} = ran {RT}")
    c.add("sseqtrd", [f"U C_ {FT}", f"{FT} = ran {RT}"], f"U C_ ran {RT}")
    ex1 = c.th("fipreima", F=RT, B="T", A="U")
    d = c.sub("c e. ( ~P T i^i Fin )")
    d.unfpw("c", "T")
    e = d.th("resima2", B="c", C="T", A="FSh")
    d2 = d.sub(f'( {RT} " c ) = U')
    d2.add("eqtr3d", [e, f'( {RT} " c ) = U'], '( FSh " c ) = U')
    d2.add("eqcomd", ['( FSh " c ) = U'], 'U = ( FSh " c )')
    i1 = ex(d2, f'( {RT} " c ) = U', 'U = ( FSh " c )')
    rim = f"( {ex1} -> E. c e. ( ~P T i^i Fin ) U = ( FSh \" c ) )"
    c.facts[rim] = P.s("reximdva", [d.get(i1)], f"|- ( {H} -> {rim} )")
    goal = mpc(c, rim)
    return thm("prvnlefi",
               "A finite subset of the image of a set of natural numbers "
               "under the shift ` FSh ` is the image of a finite subset, by "
               "~ fipreima .",
               finish(P, H, goal), P.steps, dvl(["c"], ["T", "U"]))


def IS(X):
    return f"( 0 ( FSubst ` ( FSh ` {X} ) ) {FV0} )"


def rwl(c, have, e):
    """From ` X e. LKn ` and ` X = Y ` or ` Y = X ` , ` Y e. LKn ` ."""
    l, r = split_eq(e)
    if l == have:
        c.add("eqeltrrd", [e, f"{have} e. LKn"], f"{r} e. LKn")
        return r
    assert r == have, (have, e)
    c.add("eqeltrd", [e, f"{have} e. LKn"], f"{l} e. LKn")
    return l


def addsn(c, base, x):
    """` ( base u. { x } ) e. F ` from ` base e. F ` and ` x e. S0 ` ."""
    su = f"( {base} u. {{ {x} }} )"
    r = f"{su} e. {F}"
    if c.has(r):
        return su
    if not c.has(f"{base} C_ {S0}"):
        c.unfpw(base, S0)
    c.need(sf(x, "0"))
    c.add("snssd", [sf(x, "0")], f"{{ {x} }} C_ {S0}")
    c.add("unssd", [f"{base} C_ {S0}", f"{{ {x} }} C_ {S0}"], f"{su} C_ {S0}")
    if not c.has(f"{{ {x} }} e. Fin"):
        c.cl("snfi", f"{{ {x} }} e. Fin")
    c.th("unfi", A=base, B=f"{{ {x} }}")
    c.fpw(su, S0)
    return su


def eqtr(c, *fs):
    """Chains equalities, each given in either orientation."""
    cur = fs[0]
    for f in fs[1:]:
        a, b = split_eq(cur)
        x, y = split_eq(f)
        if b == x:
            new = eq(a, y)
            c.add("eqtrd", [cur, f], new)
        elif b == y:
            new = eq(a, x)
            c.add("eqtr4d", [cur, f], new)
        elif a == x:
            new = eq(b, y)
            c.add("eqtr3d", [cur, f], new)
        else:
            assert a == y, (cur, f)
            c.add("eqcomd", [f], eq(y, x))
            new = eq(b, x)
            c.add("eqtr3d", [cur, eq(y, x)], new)
        cur = new
    return cur


def comm(c, e):
    l, r = split_eq(e)
    c.add("eqcomd", [e], eq(r, l))
    return eq(r, l)


def seqlem(label, q):
    nI = fneg(IS("A"))
    prem = f'( ( FSh " S ) u. {{ {nI} , {IS("B")} }} ) e. LKn'
    parts = [f"S e. {F}", conj([sf("A", "1"), sf("B", "1")]), prem]
    P, H, c = start2(parts)
    c.unfpw("S", S0)
    nA = fneg("A")
    c.th("sfnegcl", A="A", N="1")
    for X in ("A", "B", nA):
        c.th("sformopshcl", A=X, N="1")
    c.th("stermfvar", N="0", A="0")
    for X in ("A", "B", nA):
        c.need(sf(IS(X), "0"))
    # ( FNeg ` I ( A ) ) = I ( FNeg ` A ) .
    e1 = c.th("sfnegopsubst", A="( FSh ` A )", U=FV0, K="0", N="1")
    e2 = c.th("sfnegopsh", A="A", N="1")
    e3 = eq(f"( FSubst ` ( FSh ` {nA} ) )",
            f"( FSubst ` ( FNeg ` ( FSh ` A ) ) )")
    c.add("fveq2d", [e2], e3)
    e4 = eq(IS(nA), f"( 0 ( FSubst ` ( FNeg ` ( FSh ` A ) ) ) {FV0} )")
    c.add("oveqd", [e3], e4)
    eI = eqtr(c, e4, e1)
    G = '( FSh " S )'
    both = c.th("prvnleimsh", W="S", N="0")
    c.splitall(both)
    c.th("fshfn")
    c.th("fnfun", F="FSh", A="NN0")
    c.th("imafi", F="FSh", X="S")
    c.fpw(G, S0)
    pr0 = f"{{ {nI} , {IS('B')} }}"
    c.add("preq1d", [eI], f"{{ {IS(nA)} , {IS('B')} }} = {pr0}")
    if q == "A.n":
        first, second = IS("B"), IS(nA)
        c.cl("prcom", f"{{ {IS(nA)} , {IS('B')} }} = "
                      f"{{ {first} , {second} }}")
        pr1 = eqtr(c, comm(c, f"{{ {IS(nA)} , {IS('B')} }} = {pr0}"),
                   f"{{ {IS(nA)} , {IS('B')} }} = {{ {first} , {second} }}")
    else:
        first, second = IS(nA), IS("B")
        pr1 = comm(c, f"{{ {IS(nA)} , {IS('B')} }} = {pr0}")
    c.cl("df-pr", f"{{ {first} , {second} }} = "
                  f"( {{ {first} }} u. {{ {second} }} )")
    pr2 = eqtr(c, pr1, f"{{ {first} , {second} }} = "
                       f"( {{ {first} }} u. {{ {second} }} )")
    big = f"( {G} u. ( {{ {first} }} u. {{ {second} }} ) )"
    c.add("uneq2d", [pr2], f"( {G} u. {pr0} ) = {big}")
    S1_ = f"( {G} u. {{ {first} }} )"
    c.cl("unass", f"( {S1_} u. {{ {second} }} ) = {big}")
    e = eqtr(c, f"( {G} u. {pr0} ) = {big}",
             f"( {S1_} u. {{ {second} }} ) = {big}")
    seq = rwl(c, f"( {G} u. {pr0} )", e)
    addsn(c, G, first)
    # The existential rule on the second formula, at the free variable 0.
    if q == "A.n":
        W, fW = nA, "( A.n ` A )"
        Z = fneg(fW)
        ez = c.th("fnegal", A="A")
    else:
        W, fW = "B", None
        Z = "( E.n ` B )"
        ez = None
    imp1 = c.th("lknexn", S=S1_, A=f"( FSh ` {W} )", U=FV0)
    seq = mpc(c, imp1)[:-len(" e. LKn")]
    # ( E.n ` ( FSh ` W ) ) = ( FSh ` Z ) .
    ex1 = c.th("fshex", A=W)
    if q == "A.n":
        c.add("fveq2d", [ez], eq(f"( FSh ` {Z} )", f"( FSh ` ( E.n ` {W} ) )"))
        ez2 = eqtr(c, eq(f"( FSh ` {Z} )", f"( FSh ` ( E.n ` {W} ) )"), ex1)
    else:
        ez2 = ex1
    exw = f"( E.n ` ( FSh ` {W} ) )"
    c.add("sneqd", [ez2], f"{{ ( FSh ` {Z} ) }} = {{ {exw} }}")
    c.add("uneq2d", [f"{{ ( FSh ` {Z} ) }} = {{ {exw} }}"],
          f"( {S1_} u. {{ ( FSh ` {Z} ) }} ) = {seq}")
    seq = rwl(c, seq, f"( {S1_} u. {{ ( FSh ` {Z} ) }} ) = {seq}")
    s3 = f"( ( {G} u. {{ ( FSh ` {Z} ) }} ) u. {{ {first} }} )"
    c.cl("un23", f"{seq} = {s3}")
    seq = rwl(c, seq, f"{seq} = {s3}")
    # Z is a sentence formula.
    c.th("0p1e1")
    up = R.up
    if q == "A.n":
        up(c, "A", 0)
        c.need("A e. NN0")
        bi = c.th("sformaln", N="0", A="A")
        c.add("mpbird", ["A e. ( SForm ` ( 0 + 1 ) )", bi], sf(fW, "0"))
        c.th("sfnegcl", A=fW, N="0")
    else:
        up(c, "B", 0)
        c.need("B e. NN0")
        bi = c.th("sformexn", N="0", A="B")
        c.add("mpbird", ["B e. ( SForm ` ( 0 + 1 ) )", bi], sf(Z, "0"))
    c.need(f"{Z} e. NN0")
    SZ = f"( S u. {{ {Z} }} )"
    e = c.add("fnimasnd", ["FSh Fn NN0", f"{Z} e. NN0"],
              f'( FSh " {{ {Z} }} ) = {{ ( FSh ` {Z} ) }}')
    c.cl("imaundi", f'( FSh " {SZ} ) = ( {G} u. ( FSh " {{ {Z} }} ) )')
    c.add("uneq2d", [f'( FSh " {{ {Z} }} ) = {{ ( FSh ` {Z} ) }}'],
          f'( {G} u. ( FSh " {{ {Z} }} ) ) = ( {G} u. {{ ( FSh ` {Z} ) }} )')
    e = eqtr(c, f'( FSh " {SZ} ) = ( {G} u. ( FSh " {{ {Z} }} ) )',
             f'( {G} u. ( FSh " {{ {Z} }} ) ) = ( {G} u. {{ ( FSh ` {Z} ) }} )')
    c.add("uneq1d", [e], f'( ( FSh " {SZ} ) u. {{ {first} }} ) = {seq}')
    seq = rwl(c, seq, f'( ( FSh " {SZ} ) u. {{ {first} }} ) = {seq}')
    addsn(c, "S", Z)
    # The universal rule.
    if q == "A.n":
        V = "B"
        fV = "( A.n ` B )"
        X, Y = Z, fV
    else:
        V = nA
        fV = f"( A.n ` {nA} )"
        X, Y = None, Z
    imp2 = c.th("lknal", S=SZ, A=V)
    seq = mpc(c, imp2)[:-len(" e. LKn")]
    if q == "A.n":
        Xf, Yf = Z, fV
        s4 = f"( S u. ( {{ {Z} }} u. {{ {fV} }} ) )"
        c.cl("unass", f"{seq} = {s4}")
        seq = rwl(c, seq, f"{seq} = {s4}")
    else:
        # A.n ` ( FNeg ` A ) is the negation of E.n ` A .
        c.need("A e. NN0")
        en = c.th("fnegex", A="A")
        Xf = fneg("( E.n ` A )")
        Yf = Z
        c.add("sneqd", [en], f"{{ {Xf} }} = {{ {fV} }}")
        c.add("uneq2d", [f"{{ {Xf} }} = {{ {fV} }}"],
              f"( {SZ} u. {{ {Xf} }} ) = {seq}")
        seq = rwl(c, seq, f"( {SZ} u. {{ {Xf} }} ) = {seq}")
        s4 = f"( ( S u. {{ {Xf} }} ) u. {{ {Z} }} )"
        c.cl("un23", f"{seq} = {s4}")
        seq = rwl(c, seq, f"{seq} = {s4}")
        s5 = f"( S u. ( {{ {Xf} }} u. {{ {Z} }} ) )"
        c.cl("unass", f"{seq} = {s5}")
        seq = rwl(c, seq, f"{seq} = {s5}")
    pr = f"{{ {Xf} , {Yf} }}"
    c.cl("df-pr", f"{pr} = ( {{ {Xf} }} u. {{ {Yf} }} )")
    c.add("uneq2d", [f"{pr} = ( {{ {Xf} }} u. {{ {Yf} }} )"],
          f"( S u. {pr} ) = {seq}")
    seq = rwl(c, seq, f"( S u. {pr} ) = {seq}")
    if q == "A.n":
        up(c, "B", 0)
        c.need("B e. NN0")
        bi = c.th("sformaln", N="0", A="B")
        c.add("mpbird", ["B e. ( SForm ` ( 0 + 1 ) )", bi], sf(Yf, "0"))
    else:
        up(c, "A", 0)
        bi = c.th("sformexn", N="0", A="A")
        c.add("mpbird", ["A e. ( SForm ` ( 0 + 1 ) )", bi],
              sf("( E.n ` A )", "0"))
        c.th("sfnegcl", A="( E.n ` A )", N="0")
    imp3 = c.th("lknor", S="S", A=Xf, B=Yf)
    seq = mpc(c, imp3)[:-len(" e. LKn")]
    qa, qb = f"( {q} ` A )", f"( {q} ` B )"
    c.need(f"{qa} e. NN0")
    c.need(f"{qb} e. NN0")
    ei = c.th("lkndimval", A=qa, B=qb)
    l, r = split_eq(ei)
    assert r == f"( {Xf} \\/n {Yf} )", (r, Xf, Yf)
    c.add("sneqd", [ei], f"{{ {l} }} = {{ {r} }}")
    c.add("uneq2d", [f"{{ {l} }} = {{ {r} }}"],
          f"( S u. {{ {l} }} ) = {seq}")
    seq = rwl(c, seq, f"( S u. {{ {l} }} ) = {seq}")
    goal = f"{seq} e. LKn"
    word = "universal" if q == "A.n" else "existential"
    return thm(label,
               f"The sequent step for the {word} quantifier in the Leibniz "
               "rule:  if the sequent with the shifted set ` S ` , the "
               "negation of the free instance of the shifted ` A ` and the "
               "free instance of the shifted ` B ` is derivable, then so is "
               f"the sequent of ` S ` and ` ( ( {q} `` A ) ->n ( {q} `` B ) ) "
               "` .  Proved by ~ lknexn , ~ lknal and ~ lknor .",
               finish(P, H, goal), P.steps)


LEM.update({
    "consn0": "( ( A e. V /\\ B e. W ) -> ( ( A Consn B ) ` 0 ) = A )",
    "consnp1": "( ( A e. V /\\ B e. W /\\ K e. NN0 ) -> ( ( A Consn B ) ` ( K + 1 ) ) = ( B ` K ) )",
    "consncl": "( ( A e. X /\\ B e. ( X ^m NN0 ) ) -> ( A Consn B ) e. ( X ^m NN0 ) )",
    "elmapg": "( ( A e. V /\\ B e. W ) -> ( C e. ( A ^m B ) <-> C : B --> A ) )",
    "fnfvima": "( ( F Fn A /\\ S C_ A /\\ X e. S ) -> ( F ` X ) e. ( F \" S ) )",
    "eqthnsent": "EQn C_ Sentn",
    "fsheq": "( ( ( A e. NN0 /\\ B e. NN0 ) /\\ ( ( TSh ` A ) e. NN0 /\\ ( TSh ` B ) e. NN0 ) ) -> ( FSh ` ( A =n B ) ) = ( ( TSh ` A ) =n ( TSh ` B ) ) )",
    "stermoptshcl": "( A e. ( STerm ` N ) -> ( TSh ` A ) e. ( STerm ` N ) )",
    "frewnlemfzo": "( ( N e. NN0 /\\ K e. ( 0 ..^ ( N + 1 ) ) /\\ K =/= 0 ) -> ( K - 1 ) e. ( 0 ..^ N ) )",
    "npcan1": "( A e. CC -> ( ( A - 1 ) + 1 ) = A )",
    "nn0cn": "( A e. NN0 -> A e. CC )",
    "fvco3": "( ( G : A --> B /\\ C e. A ) -> ( ( F o. G ) ` C ) = ( F ` ( G ` C ) ) )",
    "frewnxtshf": "( S : NN0 --> ( STerm ` M ) -> ( TSh o. S ) : NN0 --> ( STerm ` M ) )",
    "frewnxlifttsh": "( S : NN0 --> ( STerm ` M ) -> ( TSh o. ( ( BVar ` 0 ) Consn ( TBSh o. S ) ) ) = ( ( BVar ` 0 ) Consn ( TBSh o. ( TSh o. S ) ) ) )",
    "frewnxfsh": "( ( A e. ( SForm ` N ) /\\ S : NN0 --> ( STerm ` M ) ) -> ( FSh ` ( ( FRewn ` A ) ` S ) ) = ( ( FRewn ` ( FSh ` A ) ) ` ( TSh o. S ) ) )",
    "frewnxinst": "( ( A e. ( SForm ` N ) /\\ S : NN0 --> ( STerm ` 0 ) /\\ W e. ( STerm ` 0 ) ) -> ( 0 ( FSubst ` ( ( FRewn ` A ) ` ( ( BVar ` 0 ) Consn ( TBSh o. S ) ) ) ) W ) = ( ( FRewn ` A ) ` ( W Consn S ) ) )",
    "ovex": "( A F B ) e. _V",
    "elpwg": "( A e. V -> ( A e. ~P B <-> A C_ B ) )",
})


def SH(S):
    return f"( {FV0} Consn ( TSh o. {S} ) )"


def lalim():
    TP = '( FSh " T )'
    X = imp(IS("A"), IS("B"))
    parts = [f"T C_ {S0}", conj([sf("A", "1"), sf("B", "1")]),
             f"{TP} |-n {X}"]
    P, H, c = start2(parts)
    sentence_facts(c, "T")
    c.cl("sformss", f"{S0} C_ NN0")
    c.add("sstrd", [f"T C_ {S0}", f"{S0} C_ NN0"], "T C_ NN0")
    relex(P, c, TP, X)
    bi, body = prvbi(c, TP, X)
    c.add("mpbid", [f"{TP} |-n {X}", bi], body)
    dom = f"( ~P {TP} i^i Fin )"
    sq0 = f'( ( FNeg " s ) u. {{ {X} }} ) e. LKn'
    c1 = c.sub(f"s e. {dom}")
    c2 = c1.sub(sq0)
    for v in ("A", "B"):
        c2.th("sformopshcl", A=v, N="1")
    c2.th("stermfvar", N="0", A="0")
    c2.need(sf(IS("A"), "0"))
    c2.need(sf(IS("B"), "0"))
    c2.th("sfnegcl", A=IS("A"), N="0")
    c2.unfpw("s", TP)
    negfin(c2, "s", X)
    e = c2.th("lkndimval", A=IS("A"), B=IS("B"))
    c2.add("sneqd", [e], f"{{ {X} }} = {{ {split_eq(e)[1]} }}")
    ns = '( FNeg " s )'
    c2.add("uneq2d", [f"{{ {X} }} = {{ {split_eq(e)[1]} }}"],
           f"( {ns} u. {{ {X} }} ) = ( {ns} u. {{ {split_eq(e)[1]} }} )")
    seq = rwl(c2, f"( {ns} u. {{ {X} }} )",
              f"( {ns} u. {{ {X} }} ) = ( {ns} u. {{ {split_eq(e)[1]} }} )")
    seq = mpc(c2, c2.th("lkndorinv", S=ns, A=fneg(IS("A")), B=IS("B")))
    seq = seq[:-len(" e. LKn")]
    exc = c2.th("prvnlefi", T="T", U="s")
    c3 = c2.sub("c e. ( ~P T i^i Fin )")
    c4 = c3.sub('s = ( FSh " c )')
    c4.unfpw("c", "T")
    c4.add("sstrd", ["c C_ T", f"T C_ {S0}"], f"c C_ {S0}")
    e1 = c4.th("prvnlenegsh", W="c", N="0")
    c4.add("imaeq2d", ['s = ( FSh " c )'], f'{ns} = ( FNeg " ( FSh " c ) )')
    e2 = eqtr(c4, f'{ns} = ( FNeg " ( FSh " c ) )', e1)
    pr = f"{{ {fneg(IS('A'))} , {IS('B')} }}"
    c4.add("uneq1d", [e2], f"{seq} = ( {split_eq(e2)[1]} u. {pr} )")
    sq = rwl(c4, seq, f"{seq} = ( {split_eq(e2)[1]} u. {pr} )")
    both = c4.th("prvnleimsh", W="c", N="0")
    c4.splitall(both)
    c4.th("fnegfn")
    c4.th("fnfun", F="FNeg", A="NN0")
    c4.th("imafi", F="FNeg", X="c")
    nc = '( FNeg " c )'
    c4.fpw(nc, S0)
    goals = []
    for q, lab in (("A.n", "prvnleseqal"), ("E.n", "prvnleseqex")):
        g = f"( ( {q} ` A ) ->n ( {q} ` B ) )"
        c4.th(lab, S=nc, A="A", B="B")
        rexat(c4, "T", g, "c")
        c4.cl("ovex", f"{g} e. _V")
        bi2, _ = prvbi(c4, "T", g)
        r = f"T |-n {g}"
        c4.add("mpbird", [split_top(bi2, "<->")[1], bi2], r)
        goals.append(r)
    goal = conj(goals)
    c4.add("jca", goals, goal)
    c2.facts[goal] = P.s("r19.29a", [c4.get(goal), c2.get(exc)],
                         f"|- ( {c2.s} -> {goal} )")
    c.facts[goal] = P.s("r19.29a", [c2.get(goal), c.get(body)],
                        f"|- ( {H} -> {goal} )")
    return thm("prvnlealim",
               "Quantifier step of the Leibniz rule at the level of "
               "provability:  if the shifted theory proves that the free "
               "instance of the shifted ` A ` implies that of the shifted "
               "` B ` , then ` T ` proves ` ( ( A.n `` A ) ->n ( A.n `` B ) ) "
               "` and ` ( ( E.n `` A ) ->n ( E.n `` B ) ) ` .  The finitely "
               "many members used are shifts of members of ` T ` by "
               "~ prvnlefi , and ~ prvnleseqal , ~ prvnleseqex conclude.",
               finish(P, H, goal), P.steps,
               dvl(["c", "s"], ["A", "B", "T"]))


def lfree():
    P, H, c = start2([sf("A", "N"), fto("S")])
    L = c.th("frewnliftf", S="S", M="0")
    Ls = LS("S")
    e1 = c.th("frewnxfsh", A="A", N="N", S=Ls, M="( 0 + 1 )")
    e2 = c.th("frewnxlifttsh", S="S", M="0")
    fa = "( FRewn ` ( FSh ` A ) )"
    e3 = eq(f"( {fa} ` ( TSh o. {Ls} ) )", f"( {fa} ` {LS('( TSh o. S )')} )")
    c.add("fveq2d", [e2], e3)
    e4 = eqtr(c, e1, e3)
    l, r = split_eq(e4)
    c.add("fveq2d", [e4], eq(f"( FSubst ` {l} )", f"( FSubst ` {r} )"))
    e5 = eq(f"( 0 ( FSubst ` {l} ) {FV0} )", f"( 0 ( FSubst ` {r} ) {FV0} )")
    c.add("oveqd", [eq(f"( FSubst ` {l} )", f"( FSubst ` {r} )")], e5)
    c.th("sformopshcl", A="A", N="N")
    c.th("frewnxtshf", S="S", M="0")
    c.th("stermfvar", N="0", A="0")
    e6 = c.th("frewnxinst", A="( FSh ` A )", N="N", S="( TSh o. S )", W=FV0)
    goal = eqtr(c, e5, e6)
    return thm("prvnlefree",
               "The free instance of the shift of a body substituted by the "
               "lift of ` S ` is the shifted body substituted by the "
               "free variable zero followed by the shifted values of ` S ` , "
               "by ~ frewnxfsh , ~ frewnxlifttsh and ~ frewnxinst .",
               finish(P, H, goal), P.steps)


def lcsh():
    parts = [conj(["N e. NN0", f"T C_ {S0}"]), conj([fto("S"), fto("R")]),
             COND("N", "T", "S", "R")]
    P, H, c = start2(parts)
    TP = '( FSh " T )'
    c.cl("sformss", f"{S0} C_ NN0")
    c.add("sstrd", [f"T C_ {S0}", f"{S0} C_ NN0"], "T C_ NN0")
    c.th("fshfn")
    # The equality axioms are sentences, fixed by the shift.
    d = c.sub("x e. EQn")
    d.add("sseldd", ["EQn C_ T", "x e. EQn"], "x e. T")
    d.th("eqthnsent")
    d.add("sseldd", ["EQn C_ Sentn", "x e. EQn"], "x e. Sentn")
    SENT = "{ p e. ( SForm ` 0 ) | ( FSh ` p ) = p }"
    cj = f"( x e. {S0} /\\ ( FSh ` x ) = x )"
    df = P.s("df-sentn", [], f"|- Sentn = {SENT}")
    b1 = P.s("eleq2i", [df], f"|- ( x e. Sentn <-> x e. {SENT} )")
    _, h = eqhyp(P, "( FSh ` p ) = p", "p", "x")
    b2 = P.s("elrab", [h], f"|- ( x e. {SENT} <-> {cj} )")
    b3 = P.s("bitri", [b1, b2], f"|- ( x e. Sentn <-> {cj} )")
    d.add("sylib", ["x e. Sentn", b3], cj)
    d.splitall(cj)
    d.th("fnfvima", F="FSh", A="NN0", S="T", X="x")
    d.add("eqeltrrd", ["( FSh ` x ) = x", f"( FSh ` x ) e. {TP}"],
          f"x e. {TP}")
    i = ex(d, "x e. EQn", f"x e. {TP}")
    c.facts[f"EQn C_ {TP}"] = P.s("ssrdv", [c.get(i)],
                                  f"|- ( {H} -> EQn C_ {TP} )")
    # The values.
    SP, RP = SH("S"), SH("R")
    for v in ("S", "R"):
        c.th("frewnxtshf", S=v, M="0")
        fset(c, f"( TSh o. {v} )")
    c.th("fvex", F="FVar", A="0")

    def D(k):
        return (f"( ( {SP} ` {k} ) = ( {RP} ` {k} ) \\/ ( ( {SP} ` {k} ) =n "
                f"( {RP} ` {k} ) ) e. {TP} )")
    d = c.sub("k e. ( 0 ..^ ( N + 1 ) )")
    d.th("elfzonn0", K="k", N="( N + 1 )")
    d0 = d.sub("k = 0")
    es = []
    for V in (SP, RP):
        a = d0.add("fveq2d", ["k = 0"], eq(f"( {V} ` k )", f"( {V} ` 0 )"))
        w = V.split(" Consn ")[1][:-2]
        b = d0.th("consn0", A=FV0, V="_V", B=w, W="_V")
        es.append(eqtr(d0, eq(f"( {V} ` k )", f"( {V} ` 0 )"), b))
    e = eqtr(d0, es[0], es[1])
    a, b = split_top(D("k"), "\\/")
    d0.add("orcd", [e], D("k"))
    i0 = ex(d0, "k = 0", D("k"))
    d1 = d.sub("k =/= 0")
    j = "( k - 1 )"
    d1.th("frewnlemfzo", N="N", K="k")
    d1.th("elfzonn0", K=j, N="N")
    d1.th("nn0cn", A="k")
    n1 = d1.th("npcan1", A="k")
    vals = []
    for V, v in ((SP, "S"), (RP, "R")):
        w = f"( TSh o. {v} )"
        a1 = eq(f"( {V} ` k )", f"( {V} ` ( {j} + 1 ) )")
        d1.add("fveq2d", [comm(d1, n1)], a1)
        b1 = d1.th("consnp1", A=FV0, V="_V", B=w, W="_V", K=j)
        c1_ = d1.th("fvco3", G=v, A="NN0", B="( STerm ` 0 )", C=j, F="TSh")
        vals.append(eqtr(d1, a1, b1, c1_))
    dj = d1.inst(CI("N", "T", "S", "R"), [j])
    a, b = split_top(dj, "\\/")
    dl = d1.sub(a)
    sj, rj = f"( S ` {j} )", f"( R ` {j} )"
    dl.add("fveq2d", [a], eq(f"( TSh ` {sj} )", f"( TSh ` {rj} )"))
    e = eqtr(dl, vals[0], eq(f"( TSh ` {sj} )", f"( TSh ` {rj} )"), vals[1])
    dl.add("orcd", [e], D("k"))
    dr = d1.sub(b)
    for v, x in (("S", sj), ("R", rj)):
        dr.add("ffvelcdmd", [fto(v), f"{j} e. NN0"], st(x, "0"))
        dr.th("stermoptshcl", A=x, N="0")
    ef = dr.th("fsheq", A=sj, B=rj)
    dr.th("fnfvima", F="FSh", A="NN0", S="T", X=f"( {sj} =n {rj} )")
    lhs = f"( ( {SP} ` k ) =n ( {RP} ` k ) )"
    e = eq(lhs, f"( ( TSh ` {sj} ) =n ( TSh ` {rj} ) )")
    dr.add("oveq12d", [vals[0], vals[1]], e)
    e2 = eqtr(dr, e, comm(dr, ef))
    dr.add("eqeltrd", [e2, f"( FSh ` ( {sj} =n {rj} ) ) e. {TP}"],
           f"{lhs} e. {TP}")
    dr.add("olcd", [f"{lhs} e. {TP}"], D("k"))
    d1.facts[D("k")] = P.s("mpjaodan", [dl.get(D("k")), dr.get(D("k")),
                                        d1.get(dj)],
                           f"|- ( {d1.s} -> {D('k')} )")
    i1 = ex(d1, "k =/= 0", D("k"))
    d.facts[D("k")] = P.s("pm2.61dne", [d.get(i0), d.get(i1)],
                          f"|- ( {d.s} -> {D('k')} )")
    al = R.rr(d, D("k"), "k", "( 0 ..^ ( N + 1 ) )")
    _, h = eqhyp(P, D("k"), "k", "i")
    goal2 = CI("( N + 1 )", TP, SP, RP)
    bi = P.s("cbvralvw", [h], f"|- ( {al} <-> {goal2} )")
    c.add("sylib", [al, bi], goal2)
    goal = COND("( N + 1 )", TP, SP, RP)
    c.add("jca", [f"EQn C_ {TP}", goal2], goal)
    return thm("prvnlecsh",
               "The condition of the Leibniz rule passes to the shifted "
               "theory and the shifted substitutions with the free variable "
               "zero in front:  the equality axioms are fixed by the shift "
               "by ~ eqthnsent , index zero has equal values, and the "
               "equation at index ` k ` is the shift of the one at "
               "` ( k - 1 ) ` by ~ fsheq .",
               finish(P, H, goal), P.steps,
               dvl(["i", "k", "p", "x"], ["N", "R", "S", "T"]))


def lquant():
    parts = ["N e. NN0", sf("A", "( N + 1 )")]
    P, H, c0 = start2(parts)
    hy = PP("( N + 1 )", "( FSh ` A )")
    c = c0.sub(hy)
    goals = []
    for q, lab in (("A.n", "frewnal"), ("E.n", "frewnex")):
        X = f"( {q} ` A )"

        def bodyf(d, t, s, r, q=q, lab=lab):
            TP = f'( FSh " {t} )'
            both = d.th("prvnleimsh", W=t, N="0")
            d.splitall(both)
            d.th("ssexg", A=TP, B=S0, C="_V")
            bi = d.th("elpwg", A=TP, V="_V", B=S0)
            d.add("mpbird", [f"{TP} C_ {S0}", bi], f"{TP} e. {DT}")
            d.th("stermfvar", N="0", A="0")
            if not d.has("NN0 e. _V"):
                d.cl("nn0ex", "NN0 e. _V")
            for v in (s, r):
                w = f"( TSh o. {v} )"
                d.th("frewnxtshf", S=v, M="0")
                bi = d.th("elmapg", A="( STerm ` 0 )", V="_V", B="NN0",
                          W="_V", C=w)
                d.add("mpbird", [fto(w), bi], f"{w} e. {M0}")
                d.th("consncl", A=FV0, X="( STerm ` 0 )", B=w)
            d.th("prvnlecsh", N="N", T=t, S=s, R=r)
            f = d.inst(hy, [TP, SH(s), SH(r)])
            got = mpc(d, f)
            ee = []
            for v in (s, r):
                ee.append(d.th("prvnlefree", A="A", N="( N + 1 )", S=v))
            g1 = rwgoal(d, got, ee[0], ee[1], TP)
            if not d.has("( SForm ` ( 0 + 1 ) ) = ( SForm ` 1 )"):
                d.cl("0p1e1", "( 0 + 1 ) = 1")
                d.add("fveq2d", ["( 0 + 1 ) = 1"],
                      "( SForm ` ( 0 + 1 ) ) = ( SForm ` 1 )")
            bb = []
            for v in (s, r):
                d.th("frewnliftf", S=v, M="0")
                d.th("frewncl", A="A", N="( N + 1 )", S=LS(v), M="( 0 + 1 )")
                b = FR("A", LS(v))
                d.add("eleqtrd", [sf(b, "( 0 + 1 )"),
                                  "( SForm ` ( 0 + 1 ) ) = ( SForm ` 1 )"],
                      sf(b, "1"))
                bb.append(b)
            both = d.th("prvnlealim", T=t, A=bb[0], B=bb[1])
            d.splitall(both)
            g = f"{t} |-n ( ( {q} ` {bb[0]} ) ->n ( {q} ` {bb[1]} ) )"
            es = d.th(lab, S=s, A="A")
            er = d.th(lab, S=r, A="A")
            return rwgoal(d, g, es, er, t)
        goals.append(gen(c, "N", X, bodyf))
    goal = conj(goals)
    c.add("jca", goals, goal)
    i = ex(c, hy, goal)
    return thm("prvnlequa",
               "The Leibniz property passes from the shift of the body "
               "` A ` at level ` ( N + 1 ) ` to the quantified formulas "
               "` ( A.n `` A ) ` and ` ( E.n `` A ) ` at level ` N ` :  the "
               "property of the shifted body is applied to the shifted "
               "theory and substitutions ( ~ prvnlecsh ), the instances are "
               "identified by ~ prvnlefree , and ~ prvnlealim concludes.",
               finish(P, H, i), P.steps, dvl(BVS, ["A", "N"]))


# The main theorem.

_pclass = agent_glk.pclass
_ceq = agent_glk.ceq


def pclass2(t, i):
    """The class parser of ` agent_glk ` , also reading ordered pairs and
    (as opaque atoms) class abstractions of ordered pairs."""
    if t[i] == "<.":
        j, a = pclass2(t, i + 1)
        assert t[j] == ","
        k, b = pclass2(t, j + 1)
        assert t[k] == ">.", t[i:k + 1]
        return k + 1, ("op", t[i:k + 1], a, b)
    if t[i] == "ran":
        j, a = pclass2(t, i + 1)
        return j, ("atom", t[i:j])
    if t[i] == "(" and i + 2 < len(t) and t[i + 2] == "e.":
        e = agent_glk.close(t, i, "(", ")")
        return e + 1, ("atom", t[i:e + 1])
    if t[i] == "{" and t[i + 1] == "<.":
        e = agent_glk.close(t, i, "{", "}")
        return e + 1, ("atom", t[i:e + 1])
    return _pclass(t, i)


def ceq2(P, ph, n, var, val):
    if n[0] == "op" and var in n[1]:
        old = txt(n)
        new = agent_glk.sub(old, var, val)
        h = [ceq2(P, ph, c, var, val)[1] for c in n[2:4]]
        return new, P.s("opeq12d", h, f"|- ( {ph} -> {old} = {new} )")
    return _ceq(P, ph, n, var, val)


agent_glk.pclass = pclass2
agent_glk.ceq = ceq2
GL.pclass = pclass2
R.pclass = pclass2

LEM.update({
    "sformshind": "( ( ( A. n e. NN0 A. a e. ( STerm ` n ) A. b e. ( STerm ` n ) ( ( <. n , ( a =n b ) >. e. R /\\ <. n , ( a =/=n b ) >. e. R ) /\\ ( <. n , ( a <n b ) >. e. R /\\ <. n , ( a -.<n b ) >. e. R ) ) /\\ A. n e. NN0 ( <. n , T.n >. e. R /\\ <. n , F.n >. e. R ) ) /\\ ( A. n e. NN0 A. a e. ( SForm ` n ) A. b e. ( SForm ` n ) ( ( <. n , a >. e. R /\\ <. n , b >. e. R ) -> ( <. n , ( a /\\n b ) >. e. R /\\ <. n , ( a \\/n b ) >. e. R ) ) /\\ A. n e. NN0 A. a e. ( SForm ` ( n + 1 ) ) ( ( <. ( n + 1 ) , a >. e. R /\\ <. ( n + 1 ) , ( FSh ` a ) >. e. R ) -> ( <. n , ( A.n ` a ) >. e. R /\\ <. n , ( E.n ` a ) >. e. R ) ) ) ) -> A. n e. NN0 A. p e. ( SForm ` n ) <. n , p >. e. R )",
    "fctopnn0": "T.n e. NN0",
    "fcbotnn0": "F.n e. NN0",
})


def PPR(m, q):
    return PP(m, q, "h", "o", "l", "i")


RC = f"{{ <. m , q >. | {PPR('m', 'q')} }}"


def lrel():
    P = Pf()
    _, h1 = eqhyp(P, PPR("m", "q"), "m", "N")
    _, h2 = eqhyp(P, PPR("N", "q"), "q", "A")
    ant = "( N e. V /\\ A e. W )"
    mem = f"<. N , A >. e. {RC}"
    a = P.s("opelopabg", [h1, h2],
            f"|- ( {ant} -> ( {mem} <-> {PPR('N', 'A')} ) )")
    body = [f"( {COND('N', *x)} -> {GOAL('A', *x)} )"
            for x in (("h", "o", "l"), ("t", "o", "l"), ("t", "s", "l"),
                      ("t", "s", "r"))]
    hs = [eqhyp(P, body[0], "h", "t")[1], eqhyp(P, body[1], "o", "s")[1],
          eqhyp(P, body[2], "l", "r")[1]]
    b = P.s("cbvral3vw", hs, f"|- ( {PPR('N', 'A')} <-> {PP('N', 'A')} )")
    concl = f"|- ( {ant} -> ( {mem} <-> {PP('N', 'A')} ) )"
    P.s("bitrdi", [a, b], concl)
    return thm("prvnlerel",
               "Membership in the class of pairs of a level and a "
               "semiformula with the Leibniz property:  for every theory "
               "` t ` containing the equality axioms and all substitutions "
               "` s ` , ` r ` of closed terms whose values below ` N ` are "
               "equal or equated by a member of ` t ` , the theory proves "
               "that the instance of ` A ` by ` s ` implies the one by "
               "` r ` .",
               concl, P.steps,
               dvl(["h", "i", "l", "m", "o", "q", "r", "s", "t"], ["A", "N"]))


def vexf(c, x):
    r = f"{x} e. _V"
    if c.has(r):
        return r
    if len(x.split()) == 1 and x[0].islower():
        c.th("vex", t=x)
    elif len(x.split()) == 1 and c.find(f"{x} e. ") is not None:
        c.add("elexd", [c.find(f"{x} e. ")], r)
    elif x in ("T.n", "F.n"):
        c.th("fctopnn0" if x == "T.n" else "fcbotnn0")
        c.add("elexd", [f"{x} e. NN0"], r)
    else:
        n = R.node(x)
        if n[0] == "ov":
            c.cl("ovex", r)
        else:
            c.cl("fvex", r)
    return r


def tomem(c, n, x, lab="prvnlerel"):
    vexf(c, n)
    vexf(c, x)
    bi = c.th(lab, N=n, A=x, V="_V", W="_V")
    m, pp = split_top(bi, "<->")
    if c.has(pp):
        c.add("mpbird", [pp, bi], m)
        return m
    c.add("mpbid", [m, bi], pp)
    return pp


def mem(n, x):
    return f"<. {n} , {x} >. e. {RC}"


def lmain():
    P, H, c = start2([sf("A", "N")])
    # Atoms.
    c1 = c.sub("n e. NN0")
    c2 = c1.sub(st("a", "n"))
    c3 = c2.sub(st("b", "n"))
    r = c3.th("prvnleat", N="n", A="a", B="b")
    c3.splitall(r)
    ms = [tomem(c3, "n", f"( a {o} b )") for o in ("=n", "=/=n", "<n", "-.<n")]
    g1, g2 = conj(ms[:2]), conj(ms[2:])
    c3.add("jca", ms[:2], g1)
    c3.add("jca", ms[2:], g2)
    g = conj([g1, g2])
    c3.add("jca", [g1, g2], g)
    g = R.rr(c3, g, "b", "( STerm ` n )")
    g = R.rr(c2, g, "a", "( STerm ` n )")
    cl1 = R.rr(c1, g, "n", "NN0")
    # Constants.
    c1 = c.sub("n e. NN0")
    r = c1.th("prvnlecst", N="n")
    c1.splitall(r)
    ms = [tomem(c1, "n", x) for x in ("T.n", "F.n")]
    c1.add("jca", ms, conj(ms))
    cl2 = R.rr(c1, conj(ms), "n", "NN0")
    # Connectives.
    c1 = c.sub("n e. NN0")
    c2 = c1.sub(sf("a", "n"))
    c3 = c2.sub(sf("b", "n"))
    hy = conj([mem("n", "a"), mem("n", "b")])
    c4 = c3.sub(hy)
    c4.splitall(hy)
    ps = [tomem(c4, "n", x) for x in ("a", "b")]
    c4.add("jca", ps, conj(ps))
    im = c4.th("prvnlebin", N="n", A="a", B="b")
    r = mpc(c4, im)
    c4.splitall(r)
    ms = [tomem(c4, "n", f"( a {o} b )") for o in ("/\\n", "\\/n")]
    c4.add("jca", ms, conj(ms))
    g = ex(c4, hy, conj(ms))
    g = R.rr(c3, g, "b", "( SForm ` n )")
    g = R.rr(c2, g, "a", "( SForm ` n )")
    cl3 = R.rr(c1, g, "n", "NN0")
    # Quantifiers.
    c1 = c.sub("n e. NN0")
    c2 = c1.sub(sf("a", "( n + 1 )"))
    hy = conj([mem("( n + 1 )", "a"), mem("( n + 1 )", "( FSh ` a )")])
    c3 = c2.sub(hy)
    c3.splitall(hy)
    tomem(c3, "( n + 1 )", "( FSh ` a )")
    im = c3.th("prvnlequa", N="n", A="a")
    r = mpc(c3, im)
    c3.splitall(r)
    ms = [tomem(c3, "n", f"( {q} ` a )") for q in ("A.n", "E.n")]
    c3.add("jca", ms, conj(ms))
    g = ex(c3, hy, conj(ms))
    g = R.rr(c2, g, "a", "( SForm ` ( n + 1 ) )")
    cl4 = R.rr(c1, g, "n", "NN0")
    a1, a2 = conj([cl1, cl2]), conj([cl3, cl4])
    c.add("jca", [cl1, cl2], a1)
    c.add("jca", [cl3, cl4], a2)
    c.add("jca", [a1, a2], conj([a1, a2]))
    al = c.th("sformshind", R=RC)
    c.th("sfnegdm", A="A", N="N")
    m = c.inst(al, ["N", "A"])
    goal = tomem(c, "N", "A")
    return thm("prvnlerw",
               "The Leibniz rule for simultaneous substitution:  for a "
               "semiformula ` A ` of level ` N ` , every theory ` t ` "
               "containing the equality axioms ` EQn ` and all "
               "substitutions ` s ` , ` r ` of closed terms such that for "
               "every bound variable ` i ` below ` N ` the values "
               "` ( s `` i ) ` and ` ( r `` i ) ` are equal or their "
               "equation is a member of ` t ` , the theory ` t ` proves "
               "that the instance of ` A ` by ` s ` implies the instance by "
               "` r ` .  Proved by the structural induction ~ sformshind "
               "with the cases ~ prvnleat , ~ prvnlecst , ~ prvnlebin and "
               "~ prvnlequa .",
               finish(P, H, goal), P.steps,
               dvl(["a", "b", "h", "i", "l", "m", "n", "o", "p", "q", "r",
                    "s", "t"], ["A", "N"]))


# Corollaries.

LEM.update({
    "ssralv": "( A C_ B -> ( A. x e. B ph -> A. x e. A ph ) )",
    "vsnid": "x e. { x }",
    "elun2": "( A e. B -> A e. ( C u. B ) )",
    "lkndimcl": "( ( A e. ( SForm ` 0 ) /\\ B e. ( SForm ` 0 ) ) -> ( A ->n B ) e. ( SForm ` 0 ) )",
    "prvnsf": "( T |-n A -> A e. ( SForm ` 0 ) )",
    "mptfi": "( A e. Fin -> ( x e. A |-> B ) e. Fin )",
    "rnfi": "( A e. Fin -> ran A e. Fin )",
    "fzofi": "( M ..^ N ) e. Fin",
})


def ldis():
    P = Pf()

    def phi(x):
        return (f"( A. u e. {x} T |-n u -> A. q e. {S0} ( ( T u. {x} ) "
                f"|-n q -> T |-n q ) )")
    W1 = "( w u. { v } )"
    hs = [eqhyp(P, phi("x"), "x", v)[1]
          for v in ("(/)", "w", W1, "X")]
    a = P.s("un0", [], "|- ( T u. (/) ) = T")
    b = P.s("breq1i", [a], "|- ( ( T u. (/) ) |-n q <-> T |-n q )")
    b = P.s("biimpi", [b], "|- ( ( T u. (/) ) |-n q -> T |-n q )")
    b = P.s("a1i", [b], f"|- ( q e. {S0} -> ( ( T u. (/) ) |-n q -> "
            "T |-n q ) )")
    b = P.s("rgen", [b], f"|- A. q e. {S0} ( ( T u. (/) ) |-n q -> "
            "T |-n q )")
    h5 = P.s("a1i", [b], f"|- {phi('(/)')}")
    c = K2(P, "w e. Fin", parts=["w e. Fin"])
    c1 = c.sub(phi("w"))
    hy = f"A. u e. {W1} T |-n u"
    c2 = c1.sub(hy)
    c3 = c2.sub(f"g e. {S0}")
    c4 = c3.sub(f"( T u. {W1} ) |-n g")
    c4.cl("ssun1", f"w C_ {W1}")
    im = c4.th("ssralv", A="w", B=W1, x="u", ph="T |-n u")
    mpc(c4, im)
    al = mpc(c4, phi("w"))
    c4.th("vsnid", x="v")
    c4.th("elun2", A="v", B="{ v }", C="w")
    c4.inst(hy, ["v"])
    c4.th("prvnsf", T="T", A="v")
    TW = "( T u. w )"
    e = P.s("unass", [], f"|- ( {TW} u. {{ v }} ) = ( T u. {W1} )")
    bb = P.s("breq1i", [e], f"|- ( ( {TW} u. {{ v }} ) |-n g <-> "
             f"( T u. {W1} ) |-n g )")
    c4.add("sylibr", [f"( T u. {W1} ) |-n g", bb], f"( {TW} u. {{ v }} ) |-n g")
    c4.th("prvnsf", T=f"( T u. {W1} )", A="g")
    mpc(c4, c4.th("prvnddedr", A="v", T=TW, B="g"))
    c4.th("lkndimcl", A="v", B="g")
    mpc(c4, c4.inst(al, ["( v ->n g )"]))
    g = c4.th("prvndmp", B="g", T="T", A="v")
    i1 = ex(c4, f"( T u. {W1} ) |-n g", g)
    r = R.rr(c3, i1, "g", S0)
    _, h = eqhyp(P, i1, "g", "q")
    want = f"A. q e. {S0} ( ( T u. {W1} ) |-n q -> T |-n q )"
    bi = P.s("cbvralvw", [h], f"|- ( {r} <-> {want} )")
    c2.add("sylib", [r, bi], want)
    i2 = ex(c2, hy, want)
    i3 = ex(c1, phi("w"), i2)
    h6 = c.get(i3)
    fc = P.s("findcard2", hs + [h5, h6], f"|- ( X e. Fin -> {phi('X')} )")
    parts = ["X e. Fin", "A. u e. X T |-n u"]
    H = conj(parts)
    d = K2(P, H, parts=parts)
    d.add("syl", ["X e. Fin", fc], phi("X"))
    al = mpc(d, phi("X"))
    d2 = d.sub("( T u. X ) |-n B")
    d2.th("prvnsf", T="( T u. X )", A="B")
    g = mpc(d2, d2.inst(al, ["B"]))
    i = ex(d2, "( T u. X ) |-n B", g)
    return thm("prvnledis",
               "Discharging finitely many provable hypotheses:  if ` T ` "
               "proves every member of the finite set ` X ` , then whatever "
               "` T ` together with ` X ` proves, ` T ` proves.  Proved by "
               "induction on ` X ` with ~ findcard2 , the deduction theorem "
               "~ prvnddedr and modus ponens ~ prvndmp .",
               finish(P, H, i), P.steps,
               dvl(["g", "q", "u", "v", "w", "x"], ["B", "T", "X"]))


def lrwp():
    hyp = "A. i e. ( 0 ..^ N ) T |-n ( ( S ` i ) =n ( R ` i ) )"
    parts = [H0, conj([sf("A", "N"), conj([fto("S"), fto("R")])]), hyp]
    P, H, c = start2(parts)
    sentence_facts(c, "T")
    EQI = "( ( S ` i ) =n ( R ` i ) )"
    EQ = "( ( S ` k ) =n ( R ` k ) )"
    A0 = "( 0 ..^ N )"
    hj = f"A. k e. {A0} T |-n {EQ}"
    _, h = eqhyp(P, f"T |-n {EQI}", "i", "k")
    b = P.s("cbvralvw", [h], f"|- ( {hyp} <-> {hj} )")
    c.add("sylib", [hyp, b], hj)
    MPT = f"( k e. {A0} |-> {EQ} )"
    E = f"ran {MPT}"
    idm = P.s("eqid", [], f"|- {MPT} = {MPT}")
    c.th("fzofi", M="0", N="N")
    c.th("mptfi", A=A0, x="k", B=EQ)
    c.th("rnfi", A=MPT)
    s1 = P.s("prvnsf", [], f"|- ( T |-n {EQ} -> {EQ} e. {S0} )")
    s2 = P.s("ralimi", [s1], f"|- ( {hj} -> A. k e. {A0} {EQ} e. {S0} )")
    c.add("syl", [hj, s2], f"A. k e. {A0} {EQ} e. {S0}")
    c.app("rnmptss", [f"A. k e. {A0} {EQ} e. {S0}"],
          f"{E} C_ {S0}", hyps=[idm])
    TE = f"( T u. {E} )"
    c.add("unssd", [f"T C_ {S0}", f"{E} C_ {S0}"], f"{TE} C_ {S0}")
    c.cl("ssun1", f"T C_ {TE}")
    c.add("sstrd", ["EQn C_ T", f"T C_ {TE}"], f"EQn C_ {TE}")
    c.th("ssexg", A=TE, B=S0, C="_V")
    bi = c.th("elpwg", A=TE, V="_V", B=S0)
    c.add("mpbird", [f"{TE} C_ {S0}", bi], f"{TE} e. {DT}")
    c.cl("nn0ex", "NN0 e. _V")
    for v in ("S", "R"):
        bi = c.th("elmapg", A="( STerm ` 0 )", V="_V", B="NN0", W="_V", C=v)
        c.add("mpbird", [fto(v), bi], f"{v} e. {M0}")
    e2 = P.s("ovex", [], f"|- {EQ} e. _V")
    v1 = P.s("a1i", [e2], f"|- ( k e. {A0} -> {EQ} e. _V )")
    v2 = P.s("rgen", [v1], f"|- A. k e. {A0} {EQ} e. _V")
    ex_ = f"E. k e. {A0} {EQI} = {EQ}"
    m1 = P.s("elrnmptg", [idm], f"|- ( A. k e. {A0} {EQ} e. _V -> "
             f"( {EQI} e. {E} <-> {ex_} ) )")
    m2 = P.s("ax-mp", [v2, m1], f"|- ( {EQI} e. {E} <-> {ex_} )")
    _, h = eqhyp(P, f"{EQI} = {EQ}", "k", "i")
    m3 = P.s("rspcev", [h], f"|- ( ( i e. {A0} /\\ {EQI} = {EQI} ) -> "
             f"{ex_} )")
    m4 = P.s("eqid", [], f"|- {EQI} = {EQI}")
    m5 = P.s("mpan2", [m4, m3], f"|- ( i e. {A0} -> {ex_} )")
    e3 = P.s("sylibr", [m5, m2], f"|- ( i e. {A0} -> {EQI} e. {E} )")
    e4 = P.s("elun2", [], f"|- ( {EQI} e. {E} -> {EQI} e. {TE} )")
    e5 = P.s("syl", [e3, e4], f"|- ( i e. {A0} -> {EQI} e. {TE} )")
    ci = CI("N", TE, "S", "R")
    di = txt(parse(ci)[4])
    e6 = P.s("olcd", [e5], f"|- ( i e. {A0} -> {di} )")
    e7 = P.s("rgen", [e6], f"|- {ci}")
    c.add("a1i", [e7], ci)
    cond = COND("N", TE, "S", "R")
    c.add("jca", [f"EQn C_ {TE}", ci], cond)
    pp = c.th("prvnlerw", A="A", N="N")
    got = mpc(c, c.inst(pp, [TE, "S", "R"]))
    # The equations are provable from T .
    _, h = eqhyp(P, "T |-n u", "u", EQ)
    ru = f"A. u e. {E} T |-n u"
    v3 = P.s("ralrnmptw", [idm, h], f"|- ( A. k e. ( 0 ..^ N ) {EQ} e. _V "
             f"-> ( {ru} <-> {hj} ) )")
    v4 = P.s("ax-mp", [v2, v3], f"|- ( {ru} <-> {hj} )")
    c.add("sylibr", [hj, v4], ru)
    d = c.sub(f"T |-n {FR('A', 'S')}")
    R.lift(d, "T", TE, FR("A", "S"))
    fr0(d, "A", "R")
    g = d.th("prvndmp", B=FR("A", "R"), T=TE, A=FR("A", "S"))
    g = mpc(d, d.th("prvnledis", X=E, T="T", B=FR("A", "R")))
    i = ex(d, f"T |-n {FR('A', 'S')}", g)
    return thm("prvnlerwp",
               "The Leibniz rule for simultaneous substitution with provable "
               "equations:  if a theory containing the equality axioms "
               "proves ` ( ( S `` i ) =n ( R `` i ) ) ` for every bound "
               "variable ` i ` below the level of ` A ` , and it proves the "
               "instance of ` A ` by ` S ` , it proves the instance by "
               "` R ` .  The equations are added to the theory, ~ prvnlerw "
               "applies, and ~ prvnledis discharges them.",
               finish(P, H, i), P.steps,
               dvl(["i", "k", "r", "s", "t", "u"], ["A", "N", "R", "S", "T"]))


# Substitution fixing the bound variables below the level.

LEM.update({
    "sformind": "( ( ( A. n e. NN0 A. a e. ( STerm ` n ) A. b e. ( STerm ` n ) ( ( <. n , ( a =n b ) >. e. R /\\ <. n , ( a =/=n b ) >. e. R ) /\\ ( <. n , ( a <n b ) >. e. R /\\ <. n , ( a -.<n b ) >. e. R ) ) /\\ A. n e. NN0 ( <. n , T.n >. e. R /\\ <. n , F.n >. e. R ) ) /\\ ( A. n e. NN0 A. a e. ( SForm ` n ) A. b e. ( SForm ` n ) ( ( <. n , a >. e. R /\\ <. n , b >. e. R ) -> ( <. n , ( a /\\n b ) >. e. R /\\ <. n , ( a \\/n b ) >. e. R ) ) /\\ A. n e. NN0 A. a e. ( SForm ` ( n + 1 ) ) ( <. ( n + 1 ) , a >. e. R -> ( <. n , ( A.n ` a ) >. e. R /\\ <. n , ( E.n ` a ) >. e. R ) ) ) ) -> A. n e. NN0 A. p e. ( SForm ` n ) <. n , p >. e. R )",
    "tcbvarf": "BVar : NN0 --> NN0",
    "fconst6g": "( B e. C -> ( A X. { B } ) : A --> C )",
    "fvconst2g": "( ( B e. D /\\ C e. A ) -> ( ( A X. { B } ) ` C ) = B )",
    "fzo01": "( 0 ..^ 1 ) = { 0 }",
    "fnressn": "( ( F Fn A /\\ B e. A ) -> ( F |` { B } ) = { <. B , ( F ` B ) >. } )",
    "frewnliftel": "( S e. ( ( STerm ` M ) ^m NN0 ) -> ( ( BVar ` 0 ) Consn ( TBSh o. S ) ) e. ( ( STerm ` ( M + 1 ) ) ^m NN0 ) )",
    "trewnres": "( ( A e. ( STerm ` N ) /\\ ( S e. V /\\ R e. W ) /\\ ( S |` ( 0 ..^ N ) ) = ( R |` ( 0 ..^ N ) ) ) -> ( ( TRewn ` S ) ` A ) = ( ( TRewn ` R ) ` A ) )",
    "trewnid": "( A e. ( STerm ` N ) -> ( ( TRewn ` BVar ) ` A ) = A )",
    "frewnliftres": "( ( N e. NN0 /\\ ( S Fn NN0 /\\ R Fn NN0 ) /\\ ( S |` ( 0 ..^ N ) ) = ( R |` ( 0 ..^ N ) ) ) -> ( ( ( BVar ` 0 ) Consn ( TBSh o. S ) ) |` ( 0 ..^ ( N + 1 ) ) ) = ( ( ( BVar ` 0 ) Consn ( TBSh o. R ) ) |` ( 0 ..^ ( N + 1 ) ) ) )",
    "frewnliftbvar": "( ( BVar ` 0 ) Consn ( TBSh o. BVar ) ) = BVar",
    "frewnlift0": "( S e. V -> ( ( ( BVar ` 0 ) Consn ( TBSh o. S ) ) ` 0 ) = ( BVar ` 0 ) )",
    "frewnxconsneq": "( ( ( F Fn NN0 /\\ A e. V /\\ B e. W ) /\\ ( ( F ` 0 ) = A /\\ A. i e. NN0 ( F ` ( i + 1 ) ) = ( B ` i ) ) ) -> F = ( A Consn B ) )",
    "fnconstg": "( B e. V -> ( A X. { B } ) Fn A )",
    "0nn0": "0 e. NN0",
})


def RES(S, n):
    return f"( {S} |` ( 0 ..^ {n} ) ) = ( BVar |` ( 0 ..^ {n} ) )"


def QQ(n, p, l="l", o="o"):
    return (f"A. {l} e. NN0 A. {o} e. ( ( STerm ` {l} ) ^m NN0 ) "
            f"( {RES(o, n)} -> {FR(p, o)} = {p} )")


def bvfacts(c):
    if not c.has("BVar e. _V"):
        c.th("tcbvarf")
        c.cl("nn0ex", "NN0 e. _V")
        c.th("fex", F="BVar", A="NN0", B="NN0", C="_V")
        c.th("ffn", F="BVar", A="NN0", B="NN0")


def gen2(c, n, X, bodyf):
    """Proves ` QQ ( n , X ) ` ; ` bodyf ( d , l , o ) ` proves
    ` ( ( FRewn `` X ) `` o ) = X ` with the names ` j ` and ` w ` ."""
    P = c.P
    l, o = "j", "w"
    dom = f"( ( STerm ` {l} ) ^m NN0 )"
    c1 = c.sub(f"{l} e. NN0")
    c2 = c1.sub(f"{o} e. {dom}")
    d = c2.sub(RES(o, n))
    d.th("elmapi", A=o, B=f"( STerm ` {l} )", C="NN0")
    d.th("frewnlemmap", S=o, M=l)
    d.th("vex", t=o)
    d.th("ffn", F=o, A="NN0", B=f"( STerm ` {l} )")
    bvfacts(d)
    goal = bodyf(d, l, o)
    assert goal == eq(FR(X, o), X), goal
    i1 = ex(d, RES(o, n), goal)
    a1 = R.rr(c2, i1, o, dom)
    a2 = R.rr(c1, a1, l, "NN0")
    b0 = f"( {RES('w', n)} -> {FR(X, 'w')} = {X} )"
    b1 = f"( {RES('o', n)} -> {FR(X, 'o')} = {X} )"
    _, h = eqhyp(P, b0, "w", "o")
    i1 = P.s("cbvralvw", [h], f"|- ( A. w e. {dom} {b0} <-> "
             f"A. o e. {dom} {b1} )")
    i2 = P.s("ralbii", [i1], f"|- ( {a2} <-> A. j e. NN0 A. o e. {dom} "
             f"{b1} )")
    mid = f"A. o e. {dom} {b1}"
    _, h2 = eqhyp(P, mid, "j", "l")
    goal = QQ(n, X)
    i3 = P.s("cbvralvw", [h2], f"|- ( A. j e. NN0 {mid} <-> {goal} )")
    i4 = P.s("bitri", [i2, i3], f"|- ( {a2} <-> {goal} )")
    c.add("sylib", [a2, i4], goal)
    return goal


IBV = ["j", "l", "o", "w"]


def idatom():
    parts = ["N e. NN0", conj([st("A", "N"), st("B", "N")])]
    P, H, c = start2(parts)
    goals = []
    for op, k in (("=n", "eq"), ("=/=n", "ne"), ("<n", "lt"), ("-.<n", "nlt")):
        X = f"( A {op} B )"

        def bodyf(d, l, o, op=op, k=k, X=X):
            es = []
            for x in ("A", "B"):
                e1 = d.th("trewnres", A=x, N="N", S=o, V="_V", R="BVar",
                          W="_V")
                e2 = d.th("trewnid", A=x, N="N")
                e = eqtr(d, e1, e2)
                d.need(f"{x} e. NN0")
                d.add("eqeltrd", [e, f"{x} e. NN0"], f"{TR(o, x)} e. NN0")
                es.append(e)
            f = d.th("frewn" + k, S=o, A="A", B="B")
            d.add("oveq12d", es, eq(split_eq(f)[1], X))
            return eqtr(d, f, eq(split_eq(f)[1], X))
        goals.append(gen2(c, "N", X, bodyf))
    g1, g2 = conj(goals[:2]), conj(goals[2:])
    c.add("jca", goals[:2], g1)
    c.add("jca", goals[2:], g2)
    goal = conj([g1, g2])
    c.add("jca", [g1, g2], goal)
    return thm("prvnleidat",
               "A substitution that agrees with ` BVar ` below the level "
               "fixes the atomic formulas, by ~ trewnres and ~ trewnid .",
               finish(P, H, goal), P.steps, dvl(IBV, ["A", "B", "N"]))


def idconst():
    P, H, c = start2(["N e. NN0"])
    goals = []
    for X, k in (("T.n", "top"), ("F.n", "bot")):
        def bodyf(d, l, o, X=X, k=k):
            return d.th("frewn" + k, S=o)
        goals.append(gen2(c, "N", X, bodyf))
    goal = conj(goals)
    c.add("jca", goals, goal)
    return thm("prvnleidc",
               "A substitution fixes the true and the false formula, by "
               "~ frewntop and ~ frewnbot .",
               finish(P, H, goal), P.steps, dvl(IBV, ["N"]))


def idbin():
    parts = ["N e. NN0", conj([sf("A", "N"), sf("B", "N")])]
    P, H, c0 = start2(parts)
    hy = conj([QQ("N", "A"), QQ("N", "B")])
    c = c0.sub(hy)
    c.splitall(hy)
    goals = []
    for op, k in (("/\\n", "an"), ("\\/n", "or")):
        X = f"( A {op} B )"

        def bodyf(d, l, o, op=op, k=k, X=X):
            es = []
            for x in ("A", "B"):
                e = mpc(d, d.inst(QQ("N", x), [l, o]))
                d.need(f"{x} e. NN0")
                d.add("eqeltrd", [e, f"{x} e. NN0"], f"{FR(x, o)} e. NN0")
                es.append(e)
            f = d.th("frewn" + k, S=o, A="A", B="B")
            d.add("oveq12d", es, eq(split_eq(f)[1], X))
            return eqtr(d, f, eq(split_eq(f)[1], X))
        goals.append(gen2(c, "N", X, bodyf))
    goal = conj(goals)
    c.add("jca", goals, goal)
    i = ex(c, hy, goal)
    return thm("prvnleidb",
               "Conjunction and disjunction preserve being fixed by every "
               "substitution that agrees with ` BVar ` below the level, by "
               "~ frewnan and ~ frewnor .",
               finish(P, H, i), P.steps, dvl(IBV, ["A", "B", "N"]))


def idquant():
    N1 = "( N + 1 )"
    parts = ["N e. NN0", sf("A", N1)]
    P, H, c0 = start2(parts)
    hy = QQ(N1, "A")
    c = c0.sub(hy)
    goals = []
    for q, k in (("A.n", "al"), ("E.n", "ex")):
        X = f"( {q} ` A )"

        def bodyf(d, l, o, q=q, k=k, X=X):
            L = LS(o)
            d.th("frewnliftel", S=o, M=l)
            d.th("peano2nn0", N=l)
            e1 = d.th("frewnliftres", N="N", S=o, R="BVar")
            d.th("frewnliftbvar")
            e2 = eq(f"( {LS('BVar')} |` ( 0 ..^ {N1} ) )",
                    f"( BVar |` ( 0 ..^ {N1} ) )")
            d.add("reseq1d", [f"{LS('BVar')} = BVar"], e2)
            eqtr(d, e1, e2)
            e = mpc(d, d.inst(hy, [f"( {l} + 1 )", L]))
            d.need("A e. NN0")
            d.add("eqeltrd", [e, "A e. NN0"], f"{FR('A', L)} e. NN0")
            f = d.th("frewn" + k, S=o, A="A")
            d.add("fveq2d", [e], eq(split_eq(f)[1], X))
            return eqtr(d, f, eq(split_eq(f)[1], X))
        goals.append(gen2(c, "N", X, bodyf))
    goal = conj(goals)
    c.add("jca", goals, goal)
    i = ex(c, hy, goal)
    return thm("prvnleidq",
               "The quantifiers preserve being fixed by every substitution "
               "that agrees with ` BVar ` below the level:  the lift of such "
               "a substitution agrees with ` BVar ` below the next level, by "
               "~ frewnliftres and ~ frewnliftbvar .",
               finish(P, H, i), P.steps, dvl(IBV, ["A", "N"]))


RI = f"{{ <. h , q >. | {QQ('h', 'q')} }}"


def idrel():
    P = Pf()
    _, h1 = eqhyp(P, QQ("h", "q"), "h", "N")
    _, h2 = eqhyp(P, QQ("N", "q"), "q", "A")
    ant = "( N e. V /\\ A e. W )"
    concl = (f"|- ( {ant} -> ( <. N , A >. e. {RI} <-> {QQ('N', 'A')} ) )")
    P.s("opelopabg", [h1, h2], concl)
    return thm("prvnleidrel",
               "Membership in the class of pairs of a level and a "
               "semiformula fixed by every substitution of terms that "
               "agrees with ` BVar ` below the level.",
               concl, P.steps, dvl(["h", "l", "o", "q"], ["A", "N"]))


def idmain():
    parts = [sf("A", "N"), fto("S", "M"), RES("S", "N")]
    P, H, c = start2(parts)
    lab = "prvnleidrel"

    def mem(n, x):
        return f"<. {n} , {x} >. e. {RI}"
    c1 = c.sub("n e. NN0")
    c2 = c1.sub(st("a", "n"))
    c3 = c2.sub(st("b", "n"))
    r = c3.th("prvnleidat", N="n", A="a", B="b")
    c3.splitall(r)
    ms = [tomem(c3, "n", f"( a {o} b )", lab)
          for o in ("=n", "=/=n", "<n", "-.<n")]
    g1, g2 = conj(ms[:2]), conj(ms[2:])
    c3.add("jca", ms[:2], g1)
    c3.add("jca", ms[2:], g2)
    g = conj([g1, g2])
    c3.add("jca", [g1, g2], g)
    g = R.rr(c3, g, "b", "( STerm ` n )")
    g = R.rr(c2, g, "a", "( STerm ` n )")
    cl1 = R.rr(c1, g, "n", "NN0")
    c1 = c.sub("n e. NN0")
    r = c1.th("prvnleidc", N="n")
    c1.splitall(r)
    ms = [tomem(c1, "n", x, lab) for x in ("T.n", "F.n")]
    c1.add("jca", ms, conj(ms))
    cl2 = R.rr(c1, conj(ms), "n", "NN0")
    c1 = c.sub("n e. NN0")
    c2 = c1.sub(sf("a", "n"))
    c3 = c2.sub(sf("b", "n"))
    hy = conj([mem("n", "a"), mem("n", "b")])
    c4 = c3.sub(hy)
    c4.splitall(hy)
    ps = [tomem(c4, "n", x, lab) for x in ("a", "b")]
    c4.add("jca", ps, conj(ps))
    r = mpc(c4, c4.th("prvnleidb", N="n", A="a", B="b"))
    c4.splitall(r)
    ms = [tomem(c4, "n", f"( a {o} b )", lab) for o in ("/\\n", "\\/n")]
    c4.add("jca", ms, conj(ms))
    g = ex(c4, hy, conj(ms))
    g = R.rr(c3, g, "b", "( SForm ` n )")
    g = R.rr(c2, g, "a", "( SForm ` n )")
    cl3 = R.rr(c1, g, "n", "NN0")
    c1 = c.sub("n e. NN0")
    c2 = c1.sub(sf("a", "( n + 1 )"))
    hy = mem("( n + 1 )", "a")
    c3 = c2.sub(hy)
    tomem(c3, "( n + 1 )", "a", lab)
    r = mpc(c3, c3.th("prvnleidq", N="n", A="a"))
    c3.splitall(r)
    ms = [tomem(c3, "n", f"( {q} ` a )", lab) for q in ("A.n", "E.n")]
    c3.add("jca", ms, conj(ms))
    g = ex(c3, hy, conj(ms))
    g = R.rr(c2, g, "a", "( SForm ` ( n + 1 ) )")
    cl4 = R.rr(c1, g, "n", "NN0")
    a1, a2 = conj([cl1, cl2]), conj([cl3, cl4])
    c.add("jca", [cl1, cl2], a1)
    c.add("jca", [cl3, cl4], a2)
    c.add("jca", [a1, a2], conj([a1, a2]))
    al = c.th("sformind", R=RI)
    c.th("sfnegdm", A="A", N="N")
    c.inst(al, ["N", "A"])
    qq = tomem(c, "N", "A", lab)
    c.cl("0nn0", "0 e. NN0")
    c.add("ffvelcdmd", [fto("S", "M"), "0 e. NN0"], st("( S ` 0 )", "M"))
    c.th("stermdm", A="( S ` 0 )", N="M")
    c.cl("nn0ex", "NN0 e. _V")
    bi = c.th("elmapg", A="( STerm ` M )", V="_V", B="NN0", W="_V", C="S")
    c.add("mpbird", [fto("S", "M"), bi], "S e. ( ( STerm ` M ) ^m NN0 )")
    goal = mpc(c, c.inst(qq, ["M", "S"]))
    return thm("prvnleidr",
               "A substitution of terms that agrees with ` BVar ` below the "
               "level ` N ` of a semiformula ` A ` fixes it.  This "
               "strengthens ~ frewnid ; proved by the structural induction "
               "~ sformind .",
               finish(P, H, goal), P.steps,
               dvl(["a", "b", "h", "l", "n", "o", "p", "q"],
                   ["A", "M", "N", "S"]))


def lfsb():
    parts = [sf("A", "1"), st("U", "0")]
    P, H, c = start2(parts)
    C = "( NN0 X. { U } )"
    c.th("fconst6g", B="U", C="( STerm ` 0 )", A="NN0")
    c.cl("nn0ex", "NN0 e. _V")
    fset(c, C)
    c.th("frewnliftf", S=C, M="0")
    L = LS(C)
    c.th("ffn", F=L, A="NN0", B="( STerm ` ( 0 + 1 ) )")
    bvfacts(c)
    c.cl("0nn0", "0 e. NN0")
    c.cl("fzo01", "( 0 ..^ 1 ) = { 0 }")
    b0 = "( BVar ` 0 )"
    sides = []
    for F in (L, "BVar"):
        a = eq(f"( {F} |` ( 0 ..^ 1 ) )", f"( {F} |` {{ 0 }} )")
        c.add("reseq2d", ["( 0 ..^ 1 ) = { 0 }"], a)
        b = c.th("fnressn", F=F, A="NN0", B="0")
        sides.append(eqtr(c, a, b))
    e0 = c.th("frewnlift0", S=C, V="_V")
    c.add("opeq2d", [e0], eq(f"<. 0 , ( {L} ` 0 ) >.", f"<. 0 , {b0} >."))
    c.add("sneqd", [eq(f"<. 0 , ( {L} ` 0 ) >.", f"<. 0 , {b0} >.")],
          eq(f"{{ <. 0 , ( {L} ` 0 ) >. }}", f"{{ <. 0 , {b0} >. }}"))
    eqtr(c, sides[0], eq(f"{{ <. 0 , ( {L} ` 0 ) >. }}",
                         f"{{ <. 0 , {b0} >. }}"), sides[1])
    e1 = c.th("prvnleidr", A="A", N="1", S=L, M="( 0 + 1 )")
    c.add("fveq2d", [e1], eq(f"( FSubst ` {FR('A', L)} )", "( FSubst ` A )"))
    e2 = eq(f"( 0 ( FSubst ` {FR('A', L)} ) U )", "( 0 ( FSubst ` A ) U )")
    c.add("oveqd", [eq(f"( FSubst ` {FR('A', L)} )", "( FSubst ` A )")], e2)
    e3 = c.th("frewnxinst", A="A", N="1", S=C, W="U")
    # The constant sequence is its own cons with U .
    c.th("fnconstg", B="U", V="( STerm ` 0 )", A="NN0")
    c.add("elexd", [st("U", "0")], "U e. _V")
    f0 = c.th("fvconst2g", B="U", D="( STerm ` 0 )", C="0", A="NN0")
    d = c.sub("i e. NN0")
    d.th("peano2nn0", N="i")
    f1 = d.th("fvconst2g", B="U", D="( STerm ` 0 )", C="( i + 1 )", A="NN0")
    f2 = d.th("fvconst2g", B="U", D="( STerm ` 0 )", C="i", A="NN0")
    fi = eqtr(d, f1, f2)
    al = R.rr(d, fi, "i", "NN0")
    e4 = c.th("frewnxconsneq", F=C, A="U", V="_V", B=C, W="_V")
    c.add("fveq2d", [e4], eq(FR("A", C), FR("A", f"( U Consn {C} )")))
    goal = eqtr(c, comm(c, e2), e3,
                eq(FR("A", C), FR("A", f"( U Consn {C} )")))
    return thm("prvnlefsb",
               "Substitution of a closed term for the bound variable zero of "
               "a semiformula of level one is the simultaneous substitution "
               "by the constant sequence of that term, by ~ frewnxinst and "
               "~ prvnleidr .",
               finish(P, H, goal), P.steps, dvl(["i"], ["A", "U"]))


def lsb():
    parts = [H0, conj([sf("A", "1"), conj([st("U", "0"), st("V", "0")])])]
    P, H, c = start2(parts)
    d1 = c.sub("T |-n ( U =n V )")
    hu = f"T |-n {GL.fsb('A', 'U')}"
    d2 = d1.sub(hu)
    CU, CV = "( NN0 X. { U } )", "( NN0 X. { V } )"
    for W, CW in (("U", CU), ("V", CV)):
        d2.th("fconst6g", B=W, C="( STerm ` 0 )", A="NN0")
    eu = d2.th("prvnlefsb", A="A", U="U")
    ev = d2.th("prvnlefsb", A="A", U="V")
    d2.add("breqtrd", [hu, eu], f"T |-n {FR('A', CU)}")
    d3 = d2.sub("i e. ( 0 ..^ 1 )")
    d3.th("elfzonn0", K="i", N="1")
    gu = d3.th("fvconst2g", B="U", D="( STerm ` 0 )", C="i", A="NN0")
    gv = d3.th("fvconst2g", B="V", D="( STerm ` 0 )", C="i", A="NN0")
    e = eq(f"( ( {CU} ` i ) =n ( {CV} ` i ) )", "( U =n V )")
    d3.add("oveq12d", [gu, gv], e)
    g = f"T |-n ( ( {CU} ` i ) =n ( {CV} ` i ) )"
    d3.add("breqtrrd", ["T |-n ( U =n V )", e], g)
    R.rr(d3, g, "i", "( 0 ..^ 1 )")
    r = mpc(d2, d2.th("prvnlerwp", T="T", A="A", N="1", S=CU, R=CV))
    goal = f"T |-n {GL.fsb('A', 'V')}"
    d2.add("breqtrrd", [r, ev], goal)
    i1 = ex(d2, hu, goal)
    i2 = ex(d1, "T |-n ( U =n V )", i1)
    return thm("prvnlesb",
               "The Leibniz rule for one variable:  if a theory containing "
               "the equality axioms proves ` ( U =n V ) ` and the "
               "semiformula ` A ` of level one with ` U ` substituted for "
               "the bound variable zero, it proves ` A ` with ` V ` "
               "substituted.  By ~ prvnlefsb and ~ prvnlerwp .",
               finish(P, H, i2), P.steps, dvl(["i"], ["A", "T", "U", "V"]))


def build():
    termlem()
    lid()
    lcon()
    latomi("prvnleeqi", "=n")
    latomi("prvnlelti", "<n")
    lbini("prvnleani", "/\\n")
    lbini("prvnleori", "\\/n")
    lcnd()
    latom()
    lconst()
    lbin()
    imsh()
    negsh()
    lfi()
    seqlem("prvnleseqal", "A.n")
    seqlem("prvnleseqex", "E.n")
    lalim()
    lfree()
    lcsh()
    lquant()
    lrel()
    lmain()
    ldis()
    lrwp()
    idatom()
    idconst()
    idbin()
    idquant()
    idrel()
    idmain()
    lfsb()
    lsb()


build()
