"""The theory PA minus ` PAmn ` :  membership of each of its seventeen
axioms, elimination of members, finiteness, that its members are sentences,
the meaning of each axiom in a structure, the truth of the theory in the
standard model ` ( CCfld |`s NN0 ) ` with soundness and consistency, and
that a model of PA minus whose constants and operations stay in the base
set is a commutative semiring."""
import os

from agent_gr0m import Proof, Ctx, R, fv, ov, bv, sat, tv
from agent_gr0a import SF, FX, S, ST, NEG

AUTHOR = "opus"
MOD = None

B0, B1, B2 = bv(0), bv(1), bv(2)


def pl(a, b):
    return ov(a, "+n", b)


def mu(a, b):
    return ov(a, ".n", b)


def eq(a, b):
    return ov(a, "=n", b)


def lt(a, b):
    return ov(a, "<n", b)


def nlt(a, b):
    return ov(a, "-.<n", b)


def an(a, b):
    return ov(a, "/\\n", b)


def orr(a, b):
    return ov(a, "\\/n", b)


def imp(a, b):
    return ov(a, "->n", b)


def ex(a):
    return fv("E.n", a)


def al(a, k=1):
    for _ in range(k):
        a = fv("A.n", a)
    return a


# The seventeen axioms, in the order of ~ df-pamn and of the namespace
# PeanoMinus.Axiom of the Foundation library.
AX = [
    al(eq(pl(B0, "0n"), B0)),
    al(eq(pl(pl(B2, B1), B0), pl(B2, pl(B1, B0))), 3),
    al(eq(pl(B1, B0), pl(B0, B1)), 2),
    al(imp(lt(B1, B0), ex(an(orr(lt(B0, B1), eq(B0, B1)),
                             eq(pl(B2, B0), B1)))), 2),
    al(orr(lt("0n", B0), eq("0n", B0))),
    lt("0n", "1n"),
    al(imp(lt("0n", B0), orr(lt("1n", B0), eq("1n", B0)))),
    al(imp(lt(B2, B1), lt(pl(B2, B0), pl(B1, B0))), 3),
    al(eq(mu(B0, "0n"), "0n")),
    al(eq(mu(B0, "1n"), B0)),
    al(eq(mu(mu(B2, B1), B0), mu(B2, mu(B1, B0))), 3),
    al(eq(mu(B1, B0), mu(B0, B1)), 2),
    al(imp(an(lt(B2, B1), lt("0n", B0)), lt(mu(B2, B0), mu(B1, B0))), 3),
    al(eq(mu(B2, pl(B1, B0)), pl(mu(B2, B1), mu(B2, B0))), 3),
    al(nlt(B0, B0)),
    al(imp(an(lt(B2, B1), lt(B1, B0)), lt(B2, B0)), 3),
    al(orr(lt(B1, B0), orr(eq(B1, B0), lt(B0, B1))), 2),
]
E = [R(a) for a in AX]
NAMES = ["add0", "addass", "addcom", "addeq", "0le", "0lt1", "1le",
         "addlt", "mul0", "mul1", "mulass", "mulcom", "mullt", "distr",
         "ltirr", "lttr", "lttri"]
LEAN = ["addZero", "addAssoc", "addComm", "addEqOfLt", "zeroLe",
        "zeroLtOne", "oneLeOfZeroLt", "addLtAdd", "mulZero", "mulOne",
        "mulAssoc", "mulComm", "mulLtMul", "distr", "ltIrrefl", "ltTrans",
        "ltTri"]
SAYS = [
    "zero is a right identity for addition",
    "addition is associative",
    "addition is commutative",
    "a smaller number is completed to a larger one by adding a number not "
    "above the larger one",
    "zero is below or equal to every number",
    "zero is below one",
    "every number above zero is at least one",
    "adding a number on the right preserves the strict order",
    "multiplication by zero gives zero",
    "one is a right identity for multiplication",
    "multiplication is associative",
    "multiplication is commutative",
    "multiplying on the right by a number above zero preserves the strict "
    "order",
    "multiplication distributes over addition from the left",
    "the strict order is irreflexive",
    "the strict order is transitive",
    "the strict order is total",
]
GROUPS = [E[0:3], E[3:6], E[6:9], E[9:12], E[12:15], E[15:17]]


def setof(g):
    return "{ " + " , ".join(g) + " }"


TS = [setof(g) for g in GROUPS]
US = [TS[0]]
for _t in TS[1:]:
    US.append(f"( {US[-1]} u. {_t} )")
U6 = US[-1]
PDEF = f"PAmn = ( EQn u. {U6} )"
W0 = "( CCfld |`s NN0 )"
MW = "( ( Base ` W ) ^m NN0 )"
BW = "( Base ` W )"


def _check_def():
    """Compares the rendered axioms with the text of ~ df-pamn ."""
    src = os.environ.get("SRC")
    if not src:
        return
    text = open(src, encoding="utf-8").read()
    k = text.index("df-pamn $a |-")
    j = text.index("$.", k)
    got = " ".join(text[k + len("df-pamn $a |-"):j].split())
    if got != PDEF:
        raise ValueError("df-pamn differs from the rendered axioms")


_check_def()


def thm(label, text, concl, steps, dv=(), hyps=()):
    """Packs one theorem with no Lean counterpart."""
    if not concl.startswith("|- "):
        concl = "|- " + concl
    return dict(label=label, lean=None, module=MOD, text=text,
                hyps=list(hyps), concl=concl, steps=steps, dvlines=list(dv))


def axtext(i):
    return f"the axiom {LEAN[i]} of PA minus ~ df-pamn ({SAYS[i]})"


# Membership, elimination and finiteness.


def memthm(i):
    P = Proof()
    X = E[i]
    g, pos = divmod(i, 3)
    ref = "ovex" if AX[i][0] == "ov" else "fvex"
    x = P.raw(ref, [], f"{X} e. _V")
    kind = "pr" if g == 5 else "tp"
    s = P.raw(f"{kind}id{pos + 1}", [x], f"{X} e. {TS[g]}")
    if g > 0:
        u = P.raw("elun2", [], f"( {X} e. {TS[g]} -> {X} e. {US[g]} )")
        s = P.raw("ax-mp", [s, u], f"{X} e. {US[g]}")
    for k in range(g + 1, 6):
        u = P.raw("elun1", [], f"( {X} e. {US[k - 1]} -> {X} e. {US[k]} )")
        s = P.raw("ax-mp", [s, u], f"{X} e. {US[k]}")
    u = P.raw("elun2", [], f"( {X} e. {U6} -> {X} e. ( EQn u. {U6} ) )")
    s = P.raw("ax-mp", [s, u], f"{X} e. ( EQn u. {U6} )")
    d = P.raw("df-pamn", [], PDEF)
    P.raw("eleqtrri", [s, d], f"{X} e. PAmn")
    return thm(
        f"pamn{NAMES[i]}",
        f"The axiom {LEAN[i]} of PA minus, saying that {SAYS[i]}, is a "
        "member of the theory ~ df-pamn .  It is the constructor "
        f"{LEAN[i]} of IsPeanoMinusAxiom in the Foundation library for "
        "Lean.",
        f"{X} e. PAmn", P.steps)


def eqssthm():
    P = Proof()
    a = P.raw("ssun1", [], f"EQn C_ ( EQn u. {U6} )")
    d = P.raw("df-pamn", [], PDEF)
    P.raw("sseqtrri", [a, d], "EQn C_ PAmn")
    return thm(
        "pamneqss",
        "The equality axioms ~ df-eqthn are axioms of PA minus ~ df-pamn .  "
        "This is the constructor equal of IsPeanoMinusAxiom in the "
        "Foundation library for Lean.",
        "EQn C_ PAmn", P.steps)


def ors(g):
    return "( " + " \\/ ".join(f"A = {x}" for x in g) + " )"


def elthm():
    P = Proof()
    OS = [ors(g) for g in GROUPS]
    DS = [OS[0]]
    for o in OS[1:]:
        DS.append(f"( {DS[-1]} \\/ {o} )")
    x = P.raw("elex", [], "( A e. PAmn -> A e. _V )")
    steps = []
    for g in range(6):
        ref = "elprg" if g == 5 else "eltpg"
        t = P.raw(ref, [], f"( A e. _V -> ( A e. {TS[g]} <-> {OS[g]} ) )")
        steps.append(P.raw("syl", [x, t], f"( A e. PAmn -> ( A e. {TS[g]} "
                                          f"<-> {OS[g]} ) )"))
    cur = steps[0]
    for g in range(1, 6):
        u = P.raw("elun", [], f"( A e. {US[g]} <-> ( A e. {US[g - 1]} \\/ "
                  f"A e. {TS[g]} ) )")
        u = P.raw("a1i", [u], f"( A e. PAmn -> ( A e. {US[g]} <-> "
                  f"( A e. {US[g - 1]} \\/ A e. {TS[g]} ) ) )")
        o = P.raw("orbi12d", [cur, steps[g]], f"( A e. PAmn -> ( ( A e. "
                  f"{US[g - 1]} \\/ A e. {TS[g]} ) <-> {DS[g]} ) )")
        cur = P.raw("bitrd", [u, o], f"( A e. PAmn -> ( A e. {US[g]} <-> "
                    f"{DS[g]} ) )")
    d = P.raw("df-pamn", [], PDEF)
    b = P.raw("eleq2i", [d], f"( A e. PAmn <-> A e. ( EQn u. {U6} ) )")
    u = P.raw("elun", [], f"( A e. ( EQn u. {U6} ) <-> ( A e. EQn \\/ "
              f"A e. {U6} ) )")
    b = P.raw("bitri", [b, u], f"( A e. PAmn <-> ( A e. EQn \\/ "
              f"A e. {U6} ) )")
    i = P.raw("biimpi", [b], f"( A e. PAmn -> ( A e. EQn \\/ A e. {U6} ) )")
    o = P.raw("orbi2d", [cur], f"( A e. PAmn -> ( ( A e. EQn \\/ "
              f"A e. {U6} ) <-> ( A e. EQn \\/ {DS[5]} ) ) )")
    concl = f"( A e. PAmn -> ( A e. EQn \\/ {DS[5]} ) )"
    P.raw("mpbid", [i, o], concl)
    return thm(
        "pamnel",
        "A member of PA minus ~ df-pamn is an equality axiom or one of the "
        "seventeen axioms ~ pamnadd0 to ~ pamnlttri .  These are the "
        "constructors of IsPeanoMinusAxiom in the Foundation library for "
        "Lean.", concl, P.steps)


def fithm():
    P = Proof()
    fs = [P.raw("prfi" if g == 5 else "tpfi", [], f"{TS[g]} e. Fin")
          for g in range(6)]
    cur = fs[0]
    for g in range(1, 6):
        i = P.raw("unfi", [], f"( ( {US[g - 1]} e. Fin /\\ {TS[g]} e. Fin ) "
                  f"-> {US[g]} e. Fin )")
        cur = P.raw("mp2an", [cur, fs[g], i], f"{US[g]} e. Fin")
    e = P.raw("eqthnfi", [], "EQn e. Fin")
    i = P.raw("unfi", [], f"( ( EQn e. Fin /\\ {U6} e. Fin ) -> "
              f"( EQn u. {U6} ) e. Fin )")
    u = P.raw("mp2an", [e, cur, i], f"( EQn u. {U6} ) e. Fin")
    d = P.raw("df-pamn", [], PDEF)
    P.raw("eqeltri", [d, u], "PAmn e. Fin")
    return thm(
        "pamnfi",
        "PA minus ~ df-pamn is a finite set of sentences.  This is the "
        "lemma PeanoMinus.finite in the Foundation library for Lean.",
        "PAmn e. Fin", P.steps)


# Semiformulas and sentences.


def isterm(t):
    if isinstance(t, str):
        return True
    if t[0] == "fv":
        return t[1] == "BVar"
    return t[2] in ("+n", ".n")


class SF2(SF):
    """` SF ` of ~ agent_gr0a extended by the constructors of PA minus."""

    def isnn0(self, t, step, n):
        P = self.P
        if isterm(t):
            i = P.raw("stermelnn0", [], f"( {R(t)} e. {ST(n)} -> "
                      f"{R(t)} e. NN0 )")
            return P.raw("ax-mp", [step, i], f"{R(t)} e. NN0")
        ss = P.raw("sformss", [], f"{S(n)} C_ NN0")
        return P.raw("sselii", [ss, step], f"{R(t)} e. NN0")

    def term(self, t, n):
        if t not in ("0n", "1n"):
            return super().term(t, n)
        key = ("t", t, n)
        if key not in self.memo:
            ref = {"0n": "stermzero", "1n": "stermone"}[t]
            i = self.P.raw(ref, [], f"( {n} e. NN0 -> {t} e. {ST(n)} )")
            self.memo[key] = self.P.raw("ax-mp", [self.nn0(n), i],
                                        f"{t} e. {ST(n)}")
        return self.memo[key]

    def form(self, f, n):
        key = ("f", R(f), n)
        if key in self.memo:
            return self.memo[key]
        P = self.P
        st = f"{R(f)} e. {S(n)}"
        if f[0] == "fv":
            g = f[2]
            ref = {"A.n": "sformaln", "E.n": "sformexn"}[f[1]]
            fi = self.form(g, n + 1)
            e = P.raw(f"{n}p1e{n + 1}", [], f"( {n} + 1 ) = {n + 1}")
            fe = P.raw("fveq2i", [e], f"{S(f'( {n} + 1 )')} = {S(n + 1)}")
            fj = P.raw("eleqtrri", [fi, fe],
                       f"{R(g)} e. {S(f'( {n} + 1 )')}")
            gn = self.isnn0(g, fi, n + 1)
            bi = P.raw(ref, [], f"( ( {n} e. NN0 /\\ {R(g)} e. NN0 ) "
                       f"-> ( {st} <-> {R(g)} e. {S(f'( {n} + 1 )')} ) )")
            b = P.raw("mp2an", [self.nn0(n), gn, bi],
                      f"( {st} <-> {R(g)} e. {S(f'( {n} + 1 )')} )")
            r = P.raw("mpbir", [fj, b], st)
        elif f[2] in ("/\\n", "\\/n"):
            ref = {"/\\n": "sforman", "\\/n": "sformor"}[f[2]]
            a, b = self.form(f[1], n), self.form(f[3], n)
            an_, bn = self.isnn0(f[1], a, n), self.isnn0(f[3], b, n)
            rhs = f"( {R(f[1])} e. {S(n)} /\\ {R(f[3])} e. {S(n)} )"
            bi = P.raw(ref, [], f"( ( {n} e. NN0 /\\ {R(f[1])} e. NN0 /\\ "
                       f"{R(f[3])} e. NN0 ) -> ( {st} <-> {rhs} ) )")
            e = P.raw("mp3an", [self.nn0(n), an_, bn, bi],
                      f"( {st} <-> {rhs} )")
            c = P.raw("pm3.2i", [a, b], rhs)
            r = P.raw("mpbir", [c, e], st)
        elif f[2] == "-.<n":
            a, b = self.term(f[1], n), self.term(f[3], n)
            an_, bn = self.isnn0(f[1], a, n), self.isnn0(f[3], b, n)
            rhs = f"( {R(f[1])} e. {ST(n)} /\\ {R(f[3])} e. {ST(n)} )"
            bi = P.raw("sformnlt", [], f"( ( {n} e. NN0 /\\ {R(f[1])} e. NN0 "
                       f"/\\ {R(f[3])} e. NN0 ) -> ( {st} <-> {rhs} ) )")
            e = P.raw("mp3an", [self.nn0(n), an_, bn, bi],
                      f"( {st} <-> {rhs} )")
            c = P.raw("pm3.2i", [a, b], rhs)
            r = P.raw("mpbir", [c, e], st)
        else:
            return super().form(f, n)
        self.memo[key] = r
        return r


def sfthm(i):
    P = Proof()
    SF2(P).form(AX[i], 0)
    return thm(
        f"pamn{NAMES[i]}sf",
        f"The axiom ~ pamn{NAMES[i]} of PA minus is a semiformula of level "
        "zero, that is a formula with no free bound variable.",
        f"{E[i]} e. {S(0)}", P.steps)


def cover(target, refs, eqref):
    """Steps proving ` PAmn C_ target ` from membership of each axiom."""
    P = Proof()
    mem = [P.raw(r, [], f"{E[i]} e. {target}") for i, r in enumerate(refs)]
    subs = []
    for g in range(6):
        k = 3 * g
        if g == 5:
            a = P.raw("prssi", [], f"( ( {E[k]} e. {target} /\\ "
                      f"{E[k + 1]} e. {target} ) -> {TS[g]} C_ {target} )")
            subs.append(P.raw("mp2an", mem[k:k + 2] + [a],
                              f"{TS[g]} C_ {target}"))
        else:
            a = P.raw("tpssi", [], f"( ( {E[k]} e. {target} /\\ "
                      f"{E[k + 1]} e. {target} /\\ {E[k + 2]} e. {target} ) "
                      f"-> {TS[g]} C_ {target} )")
            subs.append(P.raw("mp3an", mem[k:k + 3] + [a],
                              f"{TS[g]} C_ {target}"))
    cur = subs[0]
    for g in range(1, 6):
        cur = P.raw("unssi", [cur, subs[g]], f"{US[g]} C_ {target}")
    e = P.raw(eqref, [], f"EQn C_ {target}")
    u = P.raw("unssi", [e, cur], f"( EQn u. {U6} ) C_ {target}")
    d = P.raw("df-pamn", [], PDEF)
    P.raw("eqsstri", [d, u], f"PAmn C_ {target}")
    return P.steps


def ssthm():
    return thm(
        "pamnss",
        "The axioms of PA minus ~ df-pamn are semiformulas of level zero, "
        "that is formulas with no free bound variable.",
        f"PAmn C_ {S(0)}",
        cover(S(0), [f"pamn{n}sf" for n in NAMES], "eqthnss"))


class FX2(FX):
    """` FX ` of ~ agent_gr0a extended by the constructors of PA minus."""

    def nn0(self, t):
        c, P = self.c, self.P
        rhs = f"{R(t)} e. NN0"
        if c.has(rhs):
            return rhs
        if t in ("0n", "1n"):
            ref = {"0n": "tczeronn0", "1n": "tconenn0"}[t]
            c.known(P.raw(ref, [], rhs), rhs)
            return rhs
        if not isinstance(t, str) and t[0] == "fv" and t[1] == "E.n":
            c.app("fcexnn0", [self.nn0(t[2])], rhs)
            return rhs
        return super().nn0(t)

    def tsh(self, t):
        if t in ("0n", "1n"):
            rhs = f"( TSh ` {t} ) = {t}"
            ref = {"0n": "tshzero", "1n": "tshone"}[t]
            self.c.known(self.P.raw(ref, [], rhs), rhs)
            return rhs
        return super().tsh(t)

    def fsh(self, f):
        c = self.c
        rhs = f"( FSh ` {R(f)} ) = {R(f)}"
        if c.has(rhs):
            return rhs
        if f[0] == "fv" and f[1] == "E.n":
            g = f[2]
            a = c.app("fshex", [self.nn0(g), self.shnn0(g, "FSh")],
                      f"( FSh ` {R(f)} ) = ( E.n ` ( FSh ` {R(g)} ) )")
            b = c.add("fveq2d", [self.fsh(g)],
                      f"( E.n ` ( FSh ` {R(g)} ) ) = {R(f)}")
            c.add("eqtrd", [a, b], rhs)
            return rhs
        if f[0] == "ov" and f[2] == "\\/n":
            mid = f"( ( FSh ` {R(f[1])} ) \\/n ( FSh ` {R(f[3])} ) )"
            a = c.app("fshor", [self.pair("FSh", f)],
                      f"( FSh ` {R(f)} ) = {mid}")
            b = c.add("oveq12d", [self.fsh(f[1]), self.fsh(f[3])],
                      f"{mid} = {R(f)}")
            c.add("eqtrd", [a, b], rhs)
            return rhs
        return super().fsh(f)

    def fneg(self, f):
        """Facts ` ( FNeg `` f ) e. NN0 ` and ` FSh ` fixes it."""
        if f[2] != "/\\n":
            return super().fneg(f)
        c = self.c
        fa = f"( FNeg ` {R(f)} )"
        rhs = f"( FSh ` {fa} ) = {fa}"
        if c.has(rhs):
            return rhs
        gs = []
        for h in (f[1], f[3]):
            self.fneg(h)
            gs.append(ov(h[1], NEG[h[2]][0], h[3]))
        g = ov(gs[0], "\\/n", gs[1])
        mid = f"( ( FNeg ` {R(f[1])} ) \\/n ( FNeg ` {R(f[3])} ) )"
        e1 = c.app("fnegan", [self.nn0(f[1]), self.nn0(f[3])],
                   f"{fa} = {mid}")
        e2 = c.add("oveq12d", [f"( FNeg ` {R(f[1])} ) = {R(gs[0])}",
                               f"( FNeg ` {R(f[3])} ) = {R(gs[1])}"],
                   f"{mid} = {R(g)}")
        e = c.add("eqtrd", [e1, e2], f"{fa} = {R(g)}")
        c.add("eqeltrd", [e, self.nn0(g)], f"{fa} e. NN0")
        v = c.add("fveq2d", [e], f"( FSh ` {fa} ) = ( FSh ` {R(g)} )")
        t = c.add("eqtrd", [v, self.fsh(g)], f"( FSh ` {fa} ) = {R(g)}")
        c.add("eqtr4d", [t, e], rhs)
        return rhs


def tru_fsh(P, f):
    """Closed step ` ( FSh `` f ) = f ` for a closed formula."""
    c = Ctx(P, "T.")
    FX2(c).fsh(f)
    return P.raw("mptru", [c.get(f"( FSh ` {R(f)} ) = {R(f)}")],
                 f"( FSh ` {R(f)} ) = {R(f)}")


def sentthm(i):
    P = Proof()
    X = E[i]
    sf = P.raw(f"pamn{NAMES[i]}sf", [], f"{X} e. {S(0)}")
    fs = tru_fsh(P, AX[i])
    cj = P.raw("pm3.2i", [sf, fs], f"( {X} e. {S(0)} /\\ "
               f"( FSh ` {X} ) = {X} )")
    bi = P.raw("rznsentel", [], f"( {X} e. Sentn <-> ( {X} e. {S(0)} /\\ "
               f"( FSh ` {X} ) = {X} ) )")
    P.raw("mpbir", [cj, bi], f"{X} e. Sentn")
    return thm(
        f"pamn{NAMES[i]}st",
        f"The axiom ~ pamn{NAMES[i]} of PA minus is a sentence in the sense "
        "of ~ df-sentn :  the shift of free variables fixes it.",
        f"{X} e. Sentn", P.steps)


def sentsthm():
    return thm(
        "pamnsent",
        "The axioms of PA minus ~ df-pamn are sentences in the sense of "
        "~ df-sentn .",
        "PAmn C_ Sentn",
        cover("Sentn", [f"pamn{n}st" for n in NAMES], "eqthnsent"))


# The meaning of each axiom in a structure ` W ` .

HYP = {
    "b": "B = ( Base ` W )",
    "p": ".+ = ( +g ` W )",
    "t": ".x. = ( .r ` W )",
    "z": ".0. = ( 0g ` W )",
    "o": ".1. = ( 1r ` W )",
    "l": ".< = ( lt ` W )",
}
CLS = {"b": "B", "p": ".+", "t": ".x.", "z": ".0.", "o": ".1.", "l": ".<"}
VARS = ["x", "y", "z"]


def hypsof(i):
    """The short names of the hypotheses used for the axiom ` i ` ."""
    need = {"b", "z"}
    toks = set(E[i].split())
    if "+n" in toks:
        need.add("p")
    if ".n" in toks:
        need.add("t")
    if "1n" in toks:
        need.add("o")
    if "<n" in toks or "-.<n" in toks:
        need.add("l")
    return [h for h in "bptzol" if h in need]


def RV(v, sub=None):
    """Renders a value tree, replacing the tokens named in ` sub ` ."""
    sub = sub or {}
    if isinstance(v, str):
        return sub.get(v, v)
    return f"( {RV(v[1], sub)} {sub.get(v[2], v[2])} {RV(v[3], sub)} )"


def RM(m, sub=None):
    """Renders a meaning tree, replacing the tokens named in ` sub ` ."""
    sub = sub or {}
    k = m[0]
    if k in ("ral", "rex"):
        q = "A." if k == "ral" else "E."
        return f"{q} {m[1]} e. {sub.get('B', 'B')} {RM(m[2], sub)}"
    if k == "not":
        return f"-. {RM(m[1], sub)}"
    if k == "eq":
        return f"{RV(m[1], sub)} = {RV(m[2], sub)}"
    if k == "lt":
        return f"{RV(m[1], sub)} {sub.get('.<', '.<')} {RV(m[2], sub)}"
    op = {"imp": "->", "or": "\\/", "an": "/\\"}[k]
    return f"( {RM(m[1], sub)} {op} {RM(m[2], sub)} )"


def bf(asg):
    return f"( {asg} e. {MW} /\\ f e. {MW} )"


class Sem:
    """Proves ` ( ph -> ( sat <-> M ) ) ` for the axioms of PA minus, with
    ` M ` an ordinary statement about the structure ` W ` ."""

    def __init__(self, P):
        self.P = P
        self.sf = SF2(P)

    def nn0(self, c, t, n):
        """The fact ` ( ph -> t e. NN0 ) ` for a code of level ` n ` ."""
        rhs = f"{R(t)} e. NN0"
        if not c.has(rhs):
            s = self.sf.term(t, n) if isterm(t) else self.sf.form(t, n)
            c.known(self.sf.isnn0(t, s, n), rhs)
        return rhs

    def at(self, c, A, vars, d, k):
        """` ( ph -> ( A_d `` k ) = v ) ` for the assignment at depth d."""
        P = self.P
        v = vars[d - 1]
        rhs = f"( {A[d]} ` {k} ) = {vars[d - 1 - k]}"
        if c.has(rhs):
            return rhs
        if k == 0:
            c.app("consn0", [f"{v} e. {BW}", f"{A[d - 1]} e. {MW}"], rhs)
            return rhs
        lab = {1: "0p1e1", 2: "1p1e2"}[k]
        e = P.raw(lab, [], f"( {k - 1} + 1 ) = {k}")
        f = P.raw("fveq2i", [e], f"( {A[d]} ` ( {k - 1} + 1 ) ) = "
                  f"( {A[d]} ` {k} )")
        c.known(P.raw(f"{k - 1}nn0", [], f"{k - 1} e. NN0"),
                f"{k - 1} e. NN0")
        s = c.app("consnp1", [f"{v} e. {BW}", f"{A[d - 1]} e. {MW}",
                              f"{k - 1} e. NN0"],
                  f"( {A[d]} ` ( {k - 1} + 1 ) ) = ( {A[d - 1]} ` {k - 1} )")
        s = c.add("eqtr3id", [f, s], f"( {A[d]} ` {k} ) = "
                  f"( {A[d - 1]} ` {k - 1} )")
        t = self.at(c, A, vars, d - 1, k - 1)
        c.add("eqtrd", [s, t], rhs)
        return rhs

    def val(self, c, t, A, vars):
        """` ( ph -> value of t = v ) ` ; returns the step and ` v ` ."""
        P = self.P
        asg = A[-1]
        T = tv(t, asg)
        BF = bf(asg)
        if t in ("0n", "1n"):
            ref, g, h, v = {"0n": ("tvalnzero", "0g", "z", ".0."),
                            "1n": ("tvalnone", "1r", "o", ".1.")}[t]
            s = c.app(ref, ["W e. _V", BF], f"{T} = ( {g} ` W )")
            return c.add("eqtr4di", [s, h], f"{T} = {v}"), v
        if t[0] == "fv":
            k = int(t[2])
            c.known(P.raw(f"{k}nn0", [], f"{k} e. NN0"), f"{k} e. NN0")
            s = c.app("tvalnbvar", ["W e. _V", BF, f"{k} e. NN0"],
                      f"{T} = ( {asg} ` {k} )")
            u = self.at(c, A, vars, len(vars), k)
            v = vars[len(vars) - 1 - k]
            return c.add("eqtrd", [s, u], f"{T} = {v}"), v
        ref, slot, h, op = {"+n": ("tvalnpln", "+g", "p", ".+"),
                            ".n": ("tvalnmun", ".r", "t", ".x.")}[t[2]]
        n = len(vars)
        cj = f"( {self.nn0(c, t[1], n)} /\\ {self.nn0(c, t[3], n)} )"
        if not c.has(cj):
            c.add("jca", [f"{R(t[1])} e. NN0", f"{R(t[3])} e. NN0"], cj)
        sa, va = self.val(c, t[1], A, vars)
        sc, vc = self.val(c, t[3], A, vars)
        Ta, Tc = tv(t[1], asg), tv(t[3], asg)
        ws = f"( {slot} ` W )"
        s1 = c.app(ref, ["W e. _V", BF, cj], f"{T} = ( {Ta} {ws} {Tc} )")
        s2 = c.add("oveq12d", [sa, sc], f"( {Ta} {ws} {Tc} ) = "
                   f"( {RV(va)} {ws} {RV(vc)} )")
        s3 = c.add("eqtrd", [s1, s2], f"{T} = ( {RV(va)} {ws} {RV(vc)} )")
        e = P.raw("oveqi", [h], f"( {RV(va)} {op} {RV(vc)} ) = "
                  f"( {RV(va)} {ws} {RV(vc)} )")
        v = ("ov", va, op, vc)
        return c.add("eqtr4di", [s3, e], f"{T} = {RV(v)}"), v

    def ltconv(self, c, t1, t3, A, vars):
        """` ( ph -> ( raw lt <-> v1 .< v3 ) ) ` ."""
        P = self.P
        asg = A[-1]
        Ta, Tc = tv(t1, asg), tv(t3, asg)
        sa, va = self.val(c, t1, A, vars)
        sc, vc = self.val(c, t3, A, vars)
        e = c.add("breq12d", [sa, sc], f"( {Ta} ( lt ` W ) {Tc} <-> "
                  f"{RV(va)} ( lt ` W ) {RV(vc)} )")
        h = P.raw("breqi", ["l"], f"( {RV(va)} .< {RV(vc)} <-> "
                  f"{RV(va)} ( lt ` W ) {RV(vc)} )")
        m = ("lt", va, vc)
        return c.add("bitr4di", [e, h], f"( {Ta} ( lt ` W ) {Tc} <-> "
                     f"{RM(m)} )"), m

    def sem(self, c, X, A, vars):
        """` ( ph -> ( sat X <-> M ) ) ` ; returns the step and ` M ` ."""
        P = self.P
        n = len(vars)
        asg = A[-1]
        BF = bf(asg)
        SX = sat(R(X), asg, "f")
        if X[0] == "fv":
            inner = X[2]
            v = VARS[n]
            c2 = c.sub(f"{v} e. {BW}")
            asg2 = f"( {v} Consn {asg} )"
            c2.app("consncl", [f"{v} e. {BW}", f"{asg} e. {MW}"],
                   f"{asg2} e. {MW}")
            c2.add("jca", [f"{asg2} e. {MW}", f"f e. {MW}"], bf(asg2))
            s2, M2 = self.sem(c2, inner, A + [asg2], vars + [v])
            S2 = sat(R(inner), asg2, "f")
            q, kind, req, rsat = {
                "A.n": ("A.", "ral", "raleqbidva", "satnalb"),
                "E.n": ("E.", "rex", "rexeqbidva", "satnexb")}[X[1]]
            M = (kind, v, M2)
            r = c.add(req, ["( Base ` W ) = B", s2],
                      f"( {q} {v} e. {BW} {S2} <-> {RM(M)} )")
            self.nn0(c, inner, n + 1)
            Q = f"{q} {v} e. {BW} {S2}"
            sa = c.app(rsat, ["W e. _V", f"{R(inner)} e. NN0"],
                       f"( {SX} <-> ( {BF} /\\ {Q} ) )")
            bt = c.add("biantrurd", [BF], f"( {Q} <-> ( {BF} /\\ {Q} ) )")
            x = c.add("bitr4d", [sa, bt], f"( {SX} <-> {Q} )")
            return c.add("bitrd", [x, r], f"( {SX} <-> {RM(M)} )"), M
        op = X[2]
        a, b = X[1], X[3]
        Sa, Sb = sat(R(a), asg, "f"), sat(R(b), asg, "f")
        if op in ("=n", "<n", "-.<n"):
            pa, pb = self.nn0(c, a, n), self.nn0(c, b, n)
            Ta, Tb = tv(a, asg), tv(b, asg)
            ref, raw = {
                "=n": ("satneqb", f"{Ta} = {Tb}"),
                "<n": ("satnltb", f"{Ta} ( lt ` W ) {Tb}"),
                "-.<n": ("satnnltb", f"-. {Ta} ( lt ` W ) {Tb}")}[op]
            n1 = c.app(ref, ["W e. _V", pa, pb],
                       f"( {SX} <-> ( {BF} /\\ {raw} ) )")
            n2 = c.add("biantrurd", [BF], f"( {raw} <-> ( {BF} /\\ {raw} ) )")
            n3 = c.add("bitr4d", [n1, n2], f"( {SX} <-> {raw} )")
            if op == "=n":
                sa, va = self.val(c, a, A, vars)
                sb, vb = self.val(c, b, A, vars)
                M = ("eq", va, vb)
                e = c.add("eqeq12d", [sa, sb], f"( {raw} <-> {RM(M)} )")
            else:
                e, M = self.ltconv(c, a, b, A, vars)
                if op == "-.<n":
                    M = ("not", M)
                    e = c.add("notbid", [e], f"( {raw} <-> {RM(M)} )")
            return c.add("bitrd", [n3, e], f"( {SX} <-> {RM(M)} )"), M
        if op in ("/\\n", "\\/n"):
            pa, pb = self.nn0(c, a, n), self.nn0(c, b, n)
            ref, kind, cong, sym = {
                "/\\n": ("satnanb", "an", "anbi12d", "/\\"),
                "\\/n": ("satnorb", "or", "orbi12d", "\\/")}[op]
            n1 = c.app(ref, ["W e. _V", pa, pb],
                       f"( {SX} <-> ( {Sa} {sym} {Sb} ) )")
            sa, Ma = self.sem(c, a, A, vars)
            sb, Mb = self.sem(c, b, A, vars)
            M = (kind, Ma, Mb)
            e = c.add(cong, [sa, sb], f"( ( {Sa} {sym} {Sb} ) <-> {RM(M)} )")
            return c.add("bitrd", [n1, e], f"( {SX} <-> {RM(M)} )"), M
        assert op == "->n"
        fa = f"{R(a)} e. {S(n)}"
        fb = f"{R(b)} e. {S(n)}"
        c.known(self.sf.form(a, n), fa)
        c.known(self.sf.form(b, n), fb)
        j1 = f"( {fa} /\\ {fb} )"
        c.add("jca", [fa, fb], j1)
        j2 = f"( W e. _V /\\ {j1} )"
        c.add("jca", ["W e. _V", j1], j2)
        pre = f"( {j2} /\\ {BF} )"
        c.add("jca", [j2, BF], pre)
        n1 = c.app("eqthnmim", [pre], f"( {SX} <-> ( {Sa} -> {Sb} ) )")
        sa, Ma = self.sem(c, a, A, vars)
        sb, Mb = self.sem(c, b, A, vars)
        M = ("imp", Ma, Mb)
        e = c.add("imbi12d", [sa, sb], f"( ( {Sa} -> {Sb} ) <-> {RM(M)} )")
        return c.add("bitrd", [n1, e], f"( {SX} <-> {RM(M)} )"), M


_MEAN = {}


def dvsof(hs, extra=()):
    vs = " ".join(["b", "f", "x", "y", "z"] + list(extra))
    return [f"$d {vs} W $."] + [f"$d {vs} {CLS[h]} $." for h in hs]


def bthm(i):
    P = Proof()
    X = E[i]
    hs = hypsof(i)
    c0 = Ctx(P, ".0. e. B", parts=[".0. e. B"])
    e1 = P.raw("eleq12i", ["z", "b"], f"( .0. e. B <-> ( 0g ` W ) e. {BW} )")
    c0.add("sylib", [".0. e. B", e1], f"( 0g ` W ) e. {BW}")
    c0.app("elfvex", [f"( 0g ` W ) e. {BW}"], "W e. _V")
    c0.known(P.raw("eqcomi", ["b"], f"{BW} = B"), f"{BW} = B")
    c0.known(P.raw(f"pamn{NAMES[i]}sf", [], f"{X} e. {S(0)}"),
             f"{X} e. {S(0)}")
    SB = sat(X, "b", "f")
    m = c0.app("modnsform", ["W e. _V", f"{X} e. {S(0)}"],
               f"( W |=n {X} <-> A. b e. {MW} A. f e. {MW} {SB} )")
    c1 = c0.sub(bf("b"))
    c1.add("simpld", [bf("b")], f"b e. {MW}")
    c1.add("simprd", [bf("b")], f"f e. {MW}")
    s, M = Sem(P).sem(c1, AX[i], ["b"], [])
    _MEAN[i] = M
    RMM = RM(M)
    r = c0.add("2ralbidva", [s], f"( A. b e. {MW} A. f e. {MW} {SB} <-> "
               f"A. b e. {MW} A. f e. {MW} {RMM} )")
    K = "( NN0 X. { ( 0g ` W ) } )"
    c0.app("fconst6g", [f"( 0g ` W ) e. {BW}"], f"{K} : NN0 --> {BW}")
    fx = P.raw("fvex", [], f"{BW} e. _V")
    nx = P.raw("nn0ex", [], "NN0 e. _V")
    el = P.raw("elmapg", [], f"( ( {BW} e. _V /\\ NN0 e. _V ) -> "
               f"( {K} e. {MW} <-> {K} : NN0 --> {BW} ) )")
    el = P.raw("mp2an", [fx, nx, el], f"( {K} e. {MW} <-> "
               f"{K} : NN0 --> {BW} )")
    c0.add("sylibr", [f"{K} : NN0 --> {BW}", el], f"{K} e. {MW}")
    c0.app("ne0i", [f"{K} e. {MW}"], f"{MW} =/= (/)")
    r1 = c0.app("r19.3rzv", [f"{MW} =/= (/)"],
                f"( {RMM} <-> A. f e. {MW} {RMM} )")
    r2 = c0.app("r19.3rzv", [f"{MW} =/= (/)"],
                f"( A. f e. {MW} {RMM} <-> A. b e. {MW} A. f e. {MW} "
                f"{RMM} )")
    x = c0.add("bitrd", [m, r], f"( W |=n {X} <-> A. b e. {MW} "
               f"A. f e. {MW} {RMM} )")
    y = c0.add("bitrd", [r1, r2], f"( {RMM} <-> A. b e. {MW} "
               f"A. f e. {MW} {RMM} )")
    concl = f"( .0. e. B -> ( W |=n {X} <-> {RMM} ) )"
    c0.add("bitr4d", [x, y], f"( W |=n {X} <-> {RMM} )")
    return thm(
        f"pamnb{NAMES[i]}",
        f"The meaning of {axtext(i)} in a structure ` W ` whose base is "
        "not empty:  ` W ` satisfies the axiom ~ " f"pamn{NAMES[i]} exactly "
        "when the statement on the right holds, where ` B ` is the base and "
        "the symbols of arithmetic are read as the components of ` W ` .",
        concl, P.steps, dv=dvsof(hs), hyps=[(h, f"|- {HYP[h]}") for h in hs])


# The standard model satisfies PA minus.

LT = f"( lt ` {W0} )"
STD = {"B": "NN0", ".+": "+", ".x.": "x.", ".0.": "0", ".1.": "1",
       ".<": LT}
STDHYP = {"b": ("stdnbas", f"NN0 = ( Base ` {W0} )"),
          "p": ("stdnadd", f"+ = ( +g ` {W0} )"),
          "t": ("stdnmul", f"x. = ( .r ` {W0} )"),
          "z": ("stdn0", f"0 = ( 0g ` {W0} )"),
          "o": ("stdn1", f"1 = ( 1r ` {W0} )"),
          "l": ("eqid", f"{LT} = {LT}")}


class Nat:
    """Facts about nonnegative integers in a context."""

    def __init__(self, c):
        self.c, self.P = c, c.P

    def nn(self, v):
        c, P = self.c, self.P
        rhs = f"{v} e. NN0"
        if c.has(rhs):
            return rhs
        if v not in ("0", "1"):
            raise KeyError(rhs)
        c.known(P.raw(f"{v}nn0", [], rhs), rhs)
        return rhs

    def nnop(self, a, op, b):
        rhs = f"( {a} {op} {b} ) e. NN0"
        if not self.c.has(rhs):
            ref = {"+": "nn0addcl", "x.": "nn0mulcl"}[op]
            self.c.app(ref, [self.nn(a), self.nn(b)], rhs)
        return rhs

    def re(self, v):
        rhs = f"{v} e. RR"
        if not self.c.has(rhs):
            self.c.app("nn0re", [self.nn(v)], rhs)
        return rhs

    def cn(self, v):
        rhs = f"{v} e. CC"
        if not self.c.has(rhs):
            self.c.app("nn0cn", [self.nn(v)], rhs)
        return rhs

    def ltc(self, a, b):
        """` ( ph -> ( a ( lt `` W0 ) b <-> a < b ) ) ` ."""
        return self.c.app("stdnlt", [self.nn(a), self.nn(b)],
                          f"( {a} {LT} {b} <-> {a} < {b} )")


def std_body(i, c):
    """Proves ` ( ph -> body ) ` for the axiom ` i ` in the standard model."""
    N = Nat(c)
    P = c.P
    if i in (0, 8, 9):
        ref, rhs = {0: ("addrid", "( x + 0 ) = x"),
                    8: ("mul01", "( x x. 0 ) = 0"),
                    9: ("mulrid", "( x x. 1 ) = x")}[i]
        return c.app(ref, [N.cn("x")], rhs)
    if i in (2, 11):
        ref, op = {2: ("addcom", "+"), 11: ("mulcom", "x.")}[i]
        return c.app(ref, [N.cn("x"), N.cn("y")],
                     f"( x {op} y ) = ( y {op} x )")
    if i in (1, 10):
        ref, op = {1: ("addass", "+"), 10: ("mulass", "x.")}[i]
        return c.app(ref, [N.cn("x"), N.cn("y"), N.cn("z")],
                     f"( ( x {op} y ) {op} z ) = ( x {op} ( y {op} z ) )")
    if i == 13:
        return c.app("adddi", [N.cn("x"), N.cn("y"), N.cn("z")],
                     "( x x. ( y + z ) ) = ( ( x x. y ) + ( x x. z ) )")
    if i == 3:
        c2 = c.sub(f"x {LT} y")
        N2 = Nat(c2)
        c2.add("mpbid", [f"x {LT} y", N2.ltc("x", "y")], "x < y")
        le = c2.app("ltle", [N2.re("x"), N2.re("y")], "( x < y -> x <_ y )")
        c2.add("mpd", ["x < y", le], "x <_ y")
        w = "( y - x )"
        s = c2.app("nn0sub", ["x e. NN0", "y e. NN0"],
                   f"( x <_ y <-> {w} e. NN0 )")
        c2.add("mpbid", ["x <_ y", s], f"{w} e. NN0")
        c2.app("nn0ge0", ["x e. NN0"], "0 <_ x")
        s = c2.app("subge02", ["y e. RR", "x e. RR"],
                   f"( 0 <_ x <-> {w} <_ y )")
        c2.add("mpbid", ["0 <_ x", s], f"{w} <_ y")
        s = c2.app("leloe", [N2.re(w), "y e. RR"],
                   f"( {w} <_ y <-> ( {w} < y \\/ {w} = y ) )")
        o = c2.add("mpbid", [f"{w} <_ y", s], f"( {w} < y \\/ {w} = y )")
        e = c2.add("orbi1d", [N2.ltc(w, "y")], f"( ( {w} {LT} y \\/ {w} = y "
                   f") <-> ( {w} < y \\/ {w} = y ) )")
        o = c2.add("mpbird", [o, e], f"( {w} {LT} y \\/ {w} = y )")
        a = c2.app("pncan3", [N2.cn("x"), N2.cn("y")], f"( x + {w} ) = y")
        ps = f"( ( {w} {LT} y \\/ {w} = y ) /\\ ( x + {w} ) = y )"
        j = c2.add("jca", [o, a], ps)
        inner = ("an", ("or", ("lt", "z", "y"), ("eq", "z", "y")),
                 ("eq", ("ov", "x", "+", "z"), "y"))
        rel = {"B": "NN0", ".<": LT}
        cg = mcong(P, inner, "z", "( y - x )", rel)
        ph = RM(inner, rel)
        r = P.raw("rspcev", [cg], f"( ( {w} e. NN0 /\\ {ps} ) -> "
                  f"E. z e. NN0 {ph} )")
        g = c2.add("syl2anc", [f"{w} e. NN0", j, r], f"E. z e. NN0 {ph}")
        return c.add("ex", [g], f"( x {LT} y -> E. z e. NN0 {ph} )")
    if i == 4:
        c.app("nn0ge0", ["x e. NN0"], "0 <_ x")
        c.known(P.raw("0re", [], "0 e. RR"), "0 e. RR")
        s = c.app("leloe", ["0 e. RR", N.re("x")],
                  "( 0 <_ x <-> ( 0 < x \\/ 0 = x ) )")
        o = c.add("mpbid", ["0 <_ x", s], "( 0 < x \\/ 0 = x )")
        e = c.add("orbi1d", [N.ltc("0", "x")], f"( ( 0 {LT} x \\/ 0 = x ) "
                  "<-> ( 0 < x \\/ 0 = x ) )")
        return c.add("mpbird", [o, e], f"( 0 {LT} x \\/ 0 = x )")
    if i == 6:
        c2 = c.sub(f"0 {LT} x")
        N2 = Nat(c2)
        c2.add("mpbid", [f"0 {LT} x", N2.ltc("0", "x")], "0 < x")
        j = c2.add("jca", ["x e. NN0", "0 < x"], "( x e. NN0 /\\ 0 < x )")
        el = P.raw("elnnnn0b", [], "( x e. NN <-> ( x e. NN0 /\\ 0 < x ) )")
        c2.add("sylibr", [j, el], "x e. NN")
        c2.app("nnge1", ["x e. NN"], "1 <_ x")
        c2.known(P.raw("1re", [], "1 e. RR"), "1 e. RR")
        s = c2.app("leloe", ["1 e. RR", N2.re("x")],
                   "( 1 <_ x <-> ( 1 < x \\/ 1 = x ) )")
        o = c2.add("mpbid", ["1 <_ x", s], "( 1 < x \\/ 1 = x )")
        e = c2.add("orbi1d", [N2.ltc("1", "x")], f"( ( 1 {LT} x \\/ 1 = x ) "
                   "<-> ( 1 < x \\/ 1 = x ) )")
        g = c2.add("mpbird", [o, e], f"( 1 {LT} x \\/ 1 = x )")
        return c.add("ex", [g], f"( 0 {LT} x -> ( 1 {LT} x \\/ 1 = x ) )")
    if i == 7:
        c2 = c.sub(f"x {LT} y")
        N2 = Nat(c2)
        c2.add("mpbid", [f"x {LT} y", N2.ltc("x", "y")], "x < y")
        s = c2.app("ltadd1", [N2.re("x"), N2.re("y"), N2.re("z")],
                   "( x < y <-> ( x + z ) < ( y + z ) )")
        a = c2.add("mpbid", ["x < y", s], "( x + z ) < ( y + z )")
        N2.nnop("x", "+", "z")
        N2.nnop("y", "+", "z")
        e = N2.ltc("( x + z )", "( y + z )")
        g = c2.add("mpbird", [a, e], f"( x + z ) {LT} ( y + z )")
        return c.add("ex", [g], f"( x {LT} y -> ( x + z ) {LT} ( y + z ) )")
    if i == 12:
        H = f"( x {LT} y /\\ 0 {LT} z )"
        c2 = c.sub(H)
        N2 = Nat(c2)
        c2.add("simpld", [H], f"x {LT} y")
        c2.add("simprd", [H], f"0 {LT} z")
        c2.add("mpbid", [f"x {LT} y", N2.ltc("x", "y")], "x < y")
        c2.add("mpbid", [f"0 {LT} z", N2.ltc("0", "z")], "0 < z")
        zz = "( z e. RR /\\ 0 < z )"
        c2.add("jca", [N2.re("z"), "0 < z"], zz)
        t3 = f"( x e. RR /\\ y e. RR /\\ {zz} )"
        c2.add("3jca", [N2.re("x"), N2.re("y"), zz], t3)
        c2.add("jca", [t3, "x < y"], f"( {t3} /\\ x < y )")
        a = c2.app("ltmul1a", [f"( {t3} /\\ x < y )"],
                   "( x x. z ) < ( y x. z )")
        N2.nnop("x", "x.", "z")
        N2.nnop("y", "x.", "z")
        e = N2.ltc("( x x. z )", "( y x. z )")
        g = c2.add("mpbird", [a, e], f"( x x. z ) {LT} ( y x. z )")
        return c.add("ex", [g], f"( {H} -> ( x x. z ) {LT} ( y x. z ) )")
    if i == 14:
        n = c.app("ltnr", [N.re("x")], "-. x < x")
        return c.add("mtbird", [n, N.ltc("x", "x")], f"-. x {LT} x")
    if i == 15:
        H = f"( x {LT} y /\\ y {LT} z )"
        c2 = c.sub(H)
        N2 = Nat(c2)
        c2.add("simpld", [H], f"x {LT} y")
        c2.add("simprd", [H], f"y {LT} z")
        c2.add("mpbid", [f"x {LT} y", N2.ltc("x", "y")], "x < y")
        c2.add("mpbid", [f"y {LT} z", N2.ltc("y", "z")], "y < z")
        j = c2.add("jca", ["x < y", "y < z"], "( x < y /\\ y < z )")
        t = c2.app("lttr", [N2.re("x"), N2.re("y"), N2.re("z")],
                   "( ( x < y /\\ y < z ) -> x < z )")
        a = c2.add("mpd", [j, t], "x < z")
        g = c2.add("mpbird", [a, N2.ltc("x", "z")], f"x {LT} z")
        return c.add("ex", [g], f"( {H} -> x {LT} z )")
    if i == 16:
        t = c.app("lttri4", [N.re("x"), N.re("y")],
                  "( x < y \\/ x = y \\/ y < x )")
        a3 = P.raw("3orass", [], "( ( x < y \\/ x = y \\/ y < x ) <-> "
                   "( x < y \\/ ( x = y \\/ y < x ) ) )")
        t = c.add("sylib", [t, a3], "( x < y \\/ ( x = y \\/ y < x ) )")
        e1 = c.add("orbi2d", [N.ltc("y", "x")], f"( ( x = y \\/ y {LT} x ) "
                   "<-> ( x = y \\/ y < x ) )")
        e = c.add("orbi12d", [N.ltc("x", "y"), e1],
                  f"( ( x {LT} y \\/ ( x = y \\/ y {LT} x ) ) <-> "
                  "( x < y \\/ ( x = y \\/ y < x ) ) )")
        return c.add("mpbird", [t, e],
                     f"( x {LT} y \\/ ( x = y \\/ y {LT} x ) )")
    raise ValueError(i)


def stdthm(i):
    P = Proof()
    X = E[i]
    M = _MEAN[i]
    MS = RM(M, STD)
    hs = [P.raw(STDHYP[h][0], [], STDHYP[h][1]) for h in hypsof(i)]
    b = P.raw(f"pamnb{NAMES[i]}", hs,
              f"( 0 e. NN0 -> ( {W0} |=n {X} <-> {MS} ) )")
    b = P.raw("ax-mp", [P.raw("0nn0", [], "0 e. NN0"), b],
              f"( {W0} |=n {X} <-> {MS} )")
    k = 0
    body = M
    while body[0] == "ral":
        k += 1
        body = body[2]
    if k == 0:
        s = P.raw("stdnlt", [], f"( ( 0 e. NN0 /\\ 1 e. NN0 ) -> "
                  f"( 0 {LT} 1 <-> 0 < 1 ) )")
        s = P.raw("mp2an", [P.raw("0nn0", [], "0 e. NN0"),
                            P.raw("1nn0", [], "1 e. NN0"), s],
                  f"( 0 {LT} 1 <-> 0 < 1 )")
        m = P.raw("mpbir", [P.raw("0lt1", [], "0 < 1"), s], MS)
    else:
        vs = VARS[:k]
        parts = [f"{v} e. NN0" for v in vs]
        ctx = parts[0] if k == 1 else "( " + " /\\ ".join(parts) + " )"
        c = Ctx(P, ctx, parts=parts)
        s = std_body(i, c)
        m = P.raw({1: "rgen", 2: "rgen2", 3: "rgen3"}[k], [s], MS)
    P.raw("mpbir", [m, b], f"{W0} |=n {X}")
    return thm(
        f"pamnstd{NAMES[i]}",
        f"The standard model of arithmetic satisfies {axtext(i)}.",
        f"{W0} |=n {X}", P.steps, dv=["$d x y z $."])


def mstdthm():
    P = Proof()
    srg = P.raw("nn0srg", [], f"{W0} e. SRing")
    a = P.raw("eqthnmall", [], f"( {W0} e. SRing -> A. p e. EQn {W0} |=n p )")
    a = P.raw("ax-mp", [srg, a], f"A. p e. EQn {W0} |=n p")
    ceq = P.raw("rspec", [a], f"( p e. EQn -> {W0} |=n p )")
    cs = []
    for i in range(17):
        t = P.raw(f"pamnstd{NAMES[i]}", [], f"{W0} |=n {E[i]}")
        br = P.raw("breq2", [], f"( p = {E[i]} -> ( {W0} |=n p <-> "
                   f"{W0} |=n {E[i]} ) )")
        cs.append(P.raw("mpbiri", [t, br], f"( p = {E[i]} -> {W0} |=n p )"))
    OS = ["( " + " \\/ ".join(f"p = {x}" for x in g) + " )" for g in GROUPS]
    gs = []
    for g in range(6):
        k = 3 * g
        ref = "jaoi" if g == 5 else "3jaoi"
        n = 2 if g == 5 else 3
        gs.append(P.raw(ref, cs[k:k + n], f"( {OS[g]} -> {W0} |=n p )"))
    D = OS[0]
    cur = gs[0]
    for g in range(1, 6):
        D = f"( {D} \\/ {OS[g]} )"
        cur = P.raw("jaoi", [cur, gs[g]], f"( {D} -> {W0} |=n p )")
    j = P.raw("jaoi", [ceq, cur], f"( ( p e. EQn \\/ {D} ) -> {W0} |=n p )")
    el = P.raw("pamnel", [], f"( p e. PAmn -> ( p e. EQn \\/ {D} ) )")
    s = P.raw("syl", [el, j], f"( p e. PAmn -> {W0} |=n p )")
    P.raw("rgen", [s], f"A. p e. PAmn {W0} |=n p")
    return thm(
        "pamnmstd",
        "The standard model of arithmetic is a model of PA minus ~ df-pamn "
        ".  This is the instance models_PeanoMinus in the Foundation "
        "library for Lean.",
        f"A. p e. PAmn {W0} |=n p", P.steps)


def sndthm():
    P = Proof()
    srg = P.raw("nn0srg", [], f"{W0} e. SRing")
    ss = P.raw("pamnss", [], "PAmn C_ ( SForm ` 0 )")
    m = P.raw("pamnmstd", [], f"A. p e. PAmn {W0} |=n p")
    s = P.raw("prvnsnd", [], f"( ( {W0} e. SRing /\\ PAmn C_ ( SForm ` 0 ) /\\ "
              f"A. p e. PAmn {W0} |=n p ) -> ( PAmn |-n A -> {W0} |=n A ) )")
    P.raw("mp3an", [srg, ss, m, s], f"( PAmn |-n A -> {W0} |=n A )")
    return thm(
        "pamnmsnd",
        "Soundness of PA minus ~ df-pamn for the standard model:  every "
        "formula provable from it is true in the standard model of "
        "arithmetic.", f"( PAmn |-n A -> {W0} |=n A )", P.steps,
        dv=["$d p A $."])


def conthm():
    P = Proof()
    srg = P.raw("nn0srg", [], f"{W0} e. SRing")
    ss = P.raw("pamnss", [], "PAmn C_ ( SForm ` 0 )")
    m = P.raw("pamnmstd", [], f"A. p e. PAmn {W0} |=n p")
    s = P.raw("prvnsndcon", [], f"( ( {W0} e. SRing /\\ PAmn C_ ( SForm ` 0 ) "
              f"/\\ A. p e. PAmn {W0} |=n p ) -> -. PAmn |-n F.n )")
    P.raw("mp3an", [srg, ss, m, s], "-. PAmn |-n F.n")
    return thm(
        "pamnmcon",
        "PA minus ~ df-pamn is consistent:  it does not prove the false "
        "formula, because the standard model of arithmetic is a model of "
        "it.", "-. PAmn |-n F.n", P.steps)


# Models of PA minus:  the axioms as ordinary statements, and semirings.

from agent_gr0a import cong as vcong, has as vhas, sub as vsub  # noqa: E402

H0 = ".0. e. B"
HM = "A. p e. PAmn W |=n p"
HH = f"( {H0} /\\ {HM} )"
CV = ["X", "Y", "Z"]


def mhas(m, v):
    k = m[0]
    if k in ("ral", "rex"):
        return m[1] != v and mhas(m[2], v)
    if k == "not":
        return mhas(m[1], v)
    if k in ("eq", "lt"):
        return vhas(m[1], v) or vhas(m[2], v)
    return mhas(m[1], v) or mhas(m[2], v)


def msub(m, v, a):
    k = m[0]
    if k in ("ral", "rex"):
        return m if m[1] == v else (k, m[1], msub(m[2], v, a))
    if k == "not":
        return (k, msub(m[1], v, a))
    if k in ("eq", "lt"):
        return (k, vsub(m[1], v, a), vsub(m[2], v, a))
    return (k, msub(m[1], v, a), msub(m[2], v, a))


def mcong(P, m, v, a, sub=None):
    """Step ` ( v = a -> ( m <-> m(a) ) ) ` for a meaning tree."""
    stmt = (f"( {v} = {RV(a, sub)} -> ( {RM(m, sub)} <-> "
            f"{RM(msub(m, v, a), sub)} ) )")
    k = m[0]
    if k in ("ral", "rex"):
        ref = {"ral": "ralbidv", "rex": "rexbidv"}[k]
        return P.raw(ref, [mcong(P, m[2], v, a, sub)], stmt)
    if k == "not":
        return P.raw("notbid", [mcong(P, m[1], v, a, sub)], stmt)
    if k in ("eq", "lt"):
        l, r = vhas(m[1], v), vhas(m[2], v)
        base = {"eq": "eqeq", "lt": "breq"}[k]
        hs = ([vcong(P, m[1], v, a)] if l else []) + \
             ([vcong(P, m[2], v, a)] if r else [])
        ref = base + ("12d" if l and r else "1d" if l else "2d")
        return P.raw(ref, hs, stmt)
    base = {"imp": "imbi", "or": "orbi", "an": "anbi"}[k]
    l, r = mhas(m[1], v), mhas(m[2], v)
    hs = ([mcong(P, m[1], v, a, sub)] if l else []) + \
         ([mcong(P, m[2], v, a, sub)] if r else [])
    ref = base + ("12d" if l and r else "1d" if l else "2d")
    return P.raw(ref, hs, stmt)


def factstmt(i):
    """The class form of the meaning of axiom ` i ` :  ` ( k , body ) ` ."""
    M = _MEAN[i]
    k = 0
    body = M
    while body[0] == "ral":
        body = body[2]
        k += 1
    for j in range(k):
        body = msub(body, VARS[j], CV[j])
    return k, body


def memconj(args):
    ms = [f"{a} e. B" for a in args]
    return ms[0] if len(ms) == 1 else "( " + " /\\ ".join(ms) + " )"


def factthm(i):
    P = Proof()
    X = E[i]
    hs = hypsof(i)
    M = _MEAN[i]
    k, body = factstmt(i)
    mem = P.raw(f"pamn{NAMES[i]}", [], f"{X} e. PAmn")
    br = P.raw("breq2", [], f"( p = {X} -> ( W |=n p <-> W |=n {X} ) )")
    rc = P.raw("rspcv", [br], f"( {X} e. PAmn -> ( {HM} -> W |=n {X} ) )")
    rc = P.raw("ax-mp", [mem, rc], f"( {HM} -> W |=n {X} )")
    bb = P.raw(f"pamnb{NAMES[i]}", hs,
               f"( {H0} -> ( W |=n {X} <-> {RM(M)} ) )")
    c = Ctx(P, HH, parts=[H0, HM])
    c.add("syl", [HM, rc], f"W |=n {X}")
    c.add("syl", [H0, bb], f"( W |=n {X} <-> {RM(M)} )")
    s1 = c.add("mpbid", [f"W |=n {X}", f"( W |=n {X} <-> {RM(M)} )"], RM(M))
    if k == 0:
        concl = f"( {HH} -> {RM(body)} )"
    else:
        inner = M
        for _ in range(k):
            inner = inner[2]
        cgs = []
        cur = inner
        for j in range(k):
            cgs.append(mcong(P, cur, VARS[j], CV[j]))
            cur = msub(cur, VARS[j], CV[j])
        mc = memconj(CV[:k])
        ref = {1: "rspcv", 2: "rspc2v", 3: "rspc3v"}[k]
        s2 = P.raw(ref, cgs, f"( {mc} -> ( {RM(M)} -> {RM(body)} ) )")
        c2 = Ctx(P, f"( {HH} /\\ {mc} )", parts=[HH, mc])
        a = c2.add("syl", [HH, s1], RM(M))
        b = c2.add("syl", [mc, s2], f"( {RM(M)} -> {RM(body)} )")
        c2.add("mpd", [a, b], RM(body))
        concl = f"( ( {HH} /\\ {mc} ) -> {RM(body)} )"
    dv = (["$d p W $."]
          + [f"$d x y z {v} $." for v in CV[:k] + [CLS[h] for h in hs]
             + ["W"]])
    return thm(
        f"pamnm{NAMES[i]}",
        f"In a model ` W ` of PA minus ~ df-pamn whose base ` B ` contains "
        f"the zero, {SAYS[i]}:  this is {axtext(i)} read in ` W ` by "
        f"~ pamnb{NAMES[i]} .",
        concl, P.steps, dv=dv, hyps=[(h, f"|- {HYP[h]}") for h in hs])


def fact(c, i, args, hyp):
    """Applies ~ pamnm.. for axiom ` i ` at the classes ` args ` in the
    context ` c ` , which knows ` HH ` and the memberships."""
    P = c.P
    k, body = factstmt(i)
    for j in range(k):
        body = msub(body, CV[j], args[j])
    hs = hypsof(i)
    mc = memconj(args)
    if len(args) > 1 and not c.has(mc):
        c.add("jca" if len(args) == 2 else "3jca",
              [f"{a} e. B" for a in args], mc)
    st = P.raw(f"pamnm{NAMES[i]}", [hyp[h] for h in hs],
               f"( ( {HH} /\\ {mc} ) -> {RM(body)} )")
    return c.add("syl2anc", [HH, mc, st], RM(body))


IX = {n: i for i, n in enumerate(NAMES)}


def cmnthm():
    P = Proof()
    hyp = {h: h for h in "bptzol"}
    c0 = Ctx(P, "ph")
    c0.facts[H0] = "h0"
    c0.facts[HM] = "hm"
    c0.add("jca", [H0, HM], HH)
    cx = c0.sub("x e. B")
    a = fact(cx, IX["addcom"], [".0.", "x"], hyp)
    b = fact(cx, IX["add0"], ["x"], hyp)
    i_ = cx.add("eqtrd", [a, b], "( .0. .+ x ) = x")
    cx2 = c0.sub("x e. B")
    j_ = fact(cx2, IX["add0"], ["x"], hyp)
    m3 = "( x e. B /\\ y e. B /\\ z e. B )"
    c3 = c0.sub(m3)
    for v, r in zip("xyz", ["simp1d", "simp2d", "simp3d"]):
        c3.add(r, [m3], f"{v} e. B")
    a_ = fact(c3, IX["addass"], ["x", "y", "z"], hyp)
    hb = c0.add("a1i", ["b"], "B = ( Base ` W )")
    hp = c0.add("a1i", ["p"], ".+ = ( +g ` W )")
    mnd = c0.add("ismndd", [hb, hp, "c", a_, "h0", i_, j_], "W e. Mnd")
    m2 = "( x e. B /\\ y e. B )"
    c2 = c0.sub(m2)
    c2.add("simpld", [m2], "x e. B")
    c2.add("simprd", [m2], "y e. B")
    cm = fact(c2, IX["addcom"], ["x", "y"], hyp)
    r = c0.add("ralrimivva", [cm], "A. x e. B A. y e. B ( x .+ y ) = "
               "( y .+ x )")
    ic = P.raw("iscmn", ["b", "p"], "( W e. CMnd <-> ( W e. Mnd /\\ "
               "A. x e. B A. y e. B ( x .+ y ) = ( y .+ x ) ) )")
    c0.add("mpbir2and", [mnd, r, c0.known(ic, f"( W e. CMnd <-> ( W e. Mnd "
                                          "/\\ A. x e. B A. y e. B ( x .+ y )"
                                          " = ( y .+ x ) ) )")], "W e. CMnd")
    hyps = [(h, f"|- {HYP[h]}") for h in "bpz"] + [
        ("c", "|- ( ( ph /\\ x e. B /\\ y e. B ) -> ( x .+ y ) e. B )"),
        ("h0", f"|- ( ph -> {H0} )"),
        ("hm", f"|- ( ph -> {HM} )")]
    return thm(
        "pamncmn",
        "A model ` W ` of PA minus ~ df-pamn whose base ` B ` contains the "
        "zero and is closed under addition is a commutative monoid for "
        "addition, with the zero as identity.",
        "( ph -> W e. CMnd )", P.steps, hyps=hyps,
        dv=["$d p W $."] + [f"$d x y z {v} $." for v in
                            ["ph", "W", "B", ".+", ".0."]])


def srgthm():
    P = Proof()
    hyp = {h: h for h in "bptzol"}
    c0 = Ctx(P, "ph")
    c0.facts["ph"] = P.raw("id", [], "( ph -> ph )")
    c0.facts[H0] = "h0"
    c0.facts[HM] = "hm"
    c0.facts[".1. e. B"] = "h1"
    c0.add("jca", [H0, HM], HH)
    cmn = P.raw("pamncmn", ["b", "p", "z", "c", "h0", "hm"],
                "( ph -> W e. CMnd )")
    G = "( mulGrp ` W )"
    # The multiplicative monoid.
    cx = c0.sub("x e. B")
    a = fact(cx, IX["mulcom"], [".1.", "x"], hyp)
    b = fact(cx, IX["mul1"], ["x"], hyp)
    i_ = cx.add("eqtrd", [a, b], "( .1. .x. x ) = x")
    cx2 = c0.sub("x e. B")
    j_ = fact(cx2, IX["mul1"], ["x"], hyp)
    m3 = "( x e. B /\\ y e. B /\\ z e. B )"
    c3 = c0.sub(m3)
    for v, r in zip("xyz", ["simp1d", "simp2d", "simp3d"]):
        c3.add(r, [m3], f"{v} e. B")
    a_ = fact(c3, IX["mulass"], ["x", "y", "z"], hyp)
    ge = P.raw("eqid", [], f"{G} = {G}")
    gb = P.raw("mgpbas", [ge, "b"], f"B = ( Base ` {G} )")
    gp = P.raw("mgpplusg", [ge, "t"], f".x. = ( +g ` {G} )")
    hb = c0.add("a1i", [gb], f"B = ( Base ` {G} )")
    hp = c0.add("a1i", [gp], f".x. = ( +g ` {G} )")
    mnd = c0.add("ismndd", [hb, hp, "d", a_, "h1", i_, j_], f"{G} e. Mnd")
    # Distributivity and multiplication by zero.
    m2 = "( y e. B /\\ z e. B )"
    c1 = c0.sub("x e. B")
    c2 = c1.sub(m2)
    c2.add("simpld", [m2], "y e. B")
    c2.add("simprd", [m2], "z e. B")
    dl = fact(c2, IX["distr"], ["x", "y", "z"], hyp)
    ph2 = c2.get("ph")
    c2.add("syl3anc", [ph2, "x e. B", "y e. B", "c"], "( x .+ y ) e. B")
    e1 = fact(c2, IX["mulcom"], ["( x .+ y )", "z"], hyp)
    e2 = fact(c2, IX["distr"], ["z", "x", "y"], hyp)
    e3 = fact(c2, IX["mulcom"], ["z", "x"], hyp)
    e4 = fact(c2, IX["mulcom"], ["z", "y"], hyp)
    e5 = c2.add("oveq12d", [e3, e4], "( ( z .x. x ) .+ ( z .x. y ) ) = "
                "( ( x .x. z ) .+ ( y .x. z ) )")
    dr = c2.add("3eqtrd", [e1, e2, e5], "( ( x .+ y ) .x. z ) = "
                "( ( x .x. z ) .+ ( y .x. z ) )")
    DL = "( x .x. ( y .+ z ) ) = ( ( x .x. y ) .+ ( x .x. z ) )"
    DR = "( ( x .+ y ) .x. z ) = ( ( x .x. z ) .+ ( y .x. z ) )"
    d2 = c2.add("jca", [dl, dr], f"( {DL} /\\ {DR} )")
    ry = c1.add("ralrimivva", [d2], f"A. y e. B A. z e. B ( {DL} /\\ {DR} )")
    z1 = fact(c1, IX["mulcom"], [".0.", "x"], hyp)
    z2 = fact(c1, IX["mul0"], ["x"], hyp)
    z3 = c1.add("eqtrd", [z1, z2], "( .0. .x. x ) = .0.")
    Z = "( ( .0. .x. x ) = .0. /\\ ( x .x. .0. ) = .0. )"
    z4 = c1.add("jca", [z3, z2], Z)
    INN = f"( A. y e. B A. z e. B ( {DL} /\\ {DR} ) /\\ {Z} )"
    w = c1.add("jca", [ry, z4], INN)
    rx = c0.add("ralrimiva", [w], f"A. x e. B {INN}")
    RHS = f"( W e. CMnd /\\ {G} e. Mnd /\\ A. x e. B {INN} )"
    j = c0.add("3jca", [cmn, mnd, rx], RHS)
    ir = P.raw("issrg", ["b", ge, "p", "t", "z"], f"( W e. SRing <-> {RHS} )")
    c0.add("sylibr", [j, ir], "W e. SRing")
    hyps = [(h, f"|- {HYP[h]}") for h in "bptzo"] + [
        ("c", "|- ( ( ph /\\ x e. B /\\ y e. B ) -> ( x .+ y ) e. B )"),
        ("d", "|- ( ( ph /\\ x e. B /\\ y e. B ) -> ( x .x. y ) e. B )"),
        ("h0", f"|- ( ph -> {H0} )"),
        ("h1", "|- ( ph -> .1. e. B )"),
        ("hm", f"|- ( ph -> {HM} )")]
    return thm(
        "pamnsrg",
        "A model ` W ` of PA minus ~ df-pamn whose base ` B ` contains the "
        "zero and the one and is closed under addition and multiplication "
        "is a semiring ~ df-srg , with the zero and the one of the model as "
        "identities.  Multiplication is moreover commutative by "
        "~ pamnmmulcom .",
        "( ph -> W e. SRing )", P.steps, hyps=hyps,
        dv=["$d p W $."] + [f"$d x y z {v} $." for v in
                            ["ph", "W", "B", ".+", ".x.", ".0.", ".1."]])


PART1 = (
    [memthm(i) for i in range(17)]
    + [eqssthm(), elthm(), fithm()]
    + [sfthm(i) for i in range(17)]
    + [ssthm()]
    + [sentthm(i) for i in range(17)]
    + [sentsthm()]
)
PART2 = [bthm(i) for i in range(17)]
PART3 = [stdthm(i) for i in range(17)] + [mstdthm(), sndthm(), conthm()]
PART4 = [factthm(i) for i in range(17)] + [cmnthm(), srgthm()]

_PARTS = {"1": PART1, "2": PART2, "3": PART3, "4": PART4}
ALL = (sum((_PARTS[k] for k in os.environ["GPAM_PART"].split(",")), [])
       if os.environ.get("GPAM_PART") else PART1 + PART2 + PART3 + PART4)
