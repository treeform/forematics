"""Preparation for the completeness of ` R0n ` for bounded formulas:  the
numeral substitution ` ( Numn o. E ) ` , ground instances of terms and
their values, completeness of ` R0n ` for the numeral instances of atomic
formulas, elimination of the bounded disjunction ` BOrn ` , the bounded
quantifier rule of ` R0n ` , and the shapes and the standard semantics of
the instances of bounded quantifiers."""
import os
import re

import agent_gr0p as R
from agent_glk import Pf, parse, weq, rr
from agent_gr0p import K, LEM, split_top, conj, chain, eq, ext, lift

AUTHOR = "opus"

S0 = "( SForm ` 0 )"
S0T = "( STerm ` 0 )"
W = "( CCfld |`s NN0 )"
M = "( NN0 ^m NN0 )"
D = f"( ( Base ` {W} ) ^m NN0 )"
NE = "( Numn o. E )"
BV = "( BVar ` 0 )"
SETV = ["i", "k", "x", "y"]

ALL = []
_TEXT = []


def lem(label):
    """Loads the statement of an existing theorem into ` LEM ` ."""
    if label not in LEM:
        if not _TEXT:
            here = os.path.dirname(os.path.abspath(__file__))
            src = os.environ.get(
                "SRC", os.path.join(here, "..", "..", "mm", "set.mm"))
            _TEXT.append(open(src, encoding="utf-8").read())
        m = re.search(r"\n +" + re.escape(label) +
                      r" \$[ap] \|- (.*?) \$[=.]", _TEXT[0], re.S)
        LEM[label] = " ".join(m.group(1).split())
    return LEM[label]


class C(K):
    """The context of ~ agent_gr0p with statements loaded on demand and
    membership in ` NN0 ` read off levels of any shape."""

    def sub(self, extra):
        c = C(self.P, f"( {self.s} /\\ {extra} )", self)
        c.facts[extra] = self.P.s("simpr", [], f"|- ( {c.s} -> {extra} )")
        return c

    def th(self, label, **m):
        lem(label)
        return K.th(self, label, **m)

    def nn0(self, x):
        rhs = f"{x} e. NN0"
        if self.has(rhs):
            return
        for kind in ("STerm", "SForm"):
            pre = f"{x} e. ( {kind} ` "
            k = self.find(pre)
            if k:
                lvl = k[len(pre):-2]
                if kind == "STerm":
                    self.th("stermelnn0", A=x, N=lvl)
                else:
                    ss = f"( SForm ` {lvl} ) C_ NN0"
                    if not self.has(ss):
                        self.cl("sformss", ss)
                    self.add("sseldd", [ss, k], rhs)
                return
        K.nn0(self, x)


def start(parts):
    P = Pf()
    H = conj(parts)
    c = C(P, H, parts=parts)
    for p in parts:
        c.splitall(p)
    return P, H, c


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


def gr(a, n="0"):
    """The term ` a ` of level ` n ` has no free variables."""
    return f"( {a} e. ( STerm ` {n} ) /\\ ( TSh ` {a} ) = {a} )"


def rw(a, s=NE):
    return f"( ( TRewn ` {s} ) ` {a} )"


def val(b, a, f):
    return f"( {b} ( ( TValn ` {W} ) ` {a} ) {f} )"


def sat(b, a, f):
    return f"{b} ( ( Satn ` {W} ) ` {a} ) {f}"


def lift_(s):
    return f"( {BV} Consn ( TBSh o. {s} ) )"


def emap(c, e):
    """From ` e : NN0 --> NN0 ` , ` e e. ( NN0 ^m NN0 ) ` ."""
    c.cl("nn0ex", "NN0 e. _V")
    bi = c.th("elmapg", A="NN0", B="NN0", C=e, V="_V", W="_V")
    c.add("mpbird", [f"{e} : NN0 --> NN0", bi], f"{e} e. {M}")


def stdmap(c, *xs):
    """From ` x e. ( NN0 ^m NN0 ) ` , the same in the standard model."""
    e = c.P.s("stdnmap", [], f"|- {M} = {D}")
    for x in xs:
        c.add("eleqtrdi", [f"{x} e. {M}", e], f"{x} e. {D}")
    c.cl("ovex", f"{W} e. _V")
    c.cl("nn0srg", f"{W} e. SRing")


def valnn0(c, b, a, f, n):
    """The value of ` a ` is a natural number."""
    v = val(b, a, f)
    c.th("tvalncl", W=W, B=b, F=f, A=a, N=n)
    e = c.P.s("stdnbas", [], f"|- NN0 = ( Base ` {W} )")
    c.add("eleqtrrdi", [f"{v} e. ( Base ` {W} )", e], f"{v} e. NN0")
    return v


# 1. The numeral substitution.

def smap():
    h = "S : NN0 --> ( STerm ` L )"
    P, H, c = start([h])
    c.cl("stermss", "( STerm ` L ) C_ NN0")
    c.app("fss", [h, "( STerm ` L ) C_ NN0"], "S : NN0 --> NN0")
    emap(c, "S")
    return thm(
        "rznsmap",
        "A sequence of semiterms is a sequence of natural numbers, an "
        "element of ` ( NN0 ^m NN0 ) ` .",
        f"|- ( {h} -> S e. {M} )", P.steps)


def numf():
    h = "E : NN0 --> NN0"
    P, H, c = start([h])
    c.cl("numnf", "Numn : NN0 --> NN0")
    c.app("fco", ["Numn : NN0 --> NN0", h], f"{NE} : NN0 --> NN0")
    c.app("ffn", [f"{NE} : NN0 --> NN0"], f"{NE} Fn NN0")
    ck = c.sub("k e. NN0")
    v = f"( {NE} ` k ) = ( Numn ` ( E ` k ) )"
    ck.app("fvco3", [h, "k e. NN0"], v)
    ck.add("ffvelcdmd", [h, "k e. NN0"], "( E ` k ) e. NN0")
    ck.th("numnsterm", N="( E ` k )", M="0")
    body = f"( {NE} ` k ) e. {S0T}"
    ck.add("eqeltrd", [v, f"( Numn ` ( E ` k ) ) e. {S0T}"], body)
    al = rr(ck, body, "k", "NN0")
    bb = P.s("ffnfv", [], f"|- ( {NE} : NN0 --> {S0T} <-> ( {NE} Fn NN0 "
             f"/\\ {al} ) )")
    goal = f"{NE} : NN0 --> {S0T}"
    c.add("sylanbrc", [f"{NE} Fn NN0", al, bb], goal)
    return thm(
        "rznsnumf",
        "The numeral substitution ` ( Numn o. E ) ` , which replaces the "
        "bound variable ` ( BVar `` k ) ` by the numeral of ` ( E `` k ) ` , "
        "is a sequence of closed terms.",
        f"|- ( {h} -> {goal} )", P.steps)


def numsh(op):
    h = "E : NN0 --> NN0"
    P, H, c = start([h])
    lab, fn, nm = (("rznsnumtsh", "tshfn", "numntsh") if op == "TSh"
                   else ("rznsnumtbsh", "tbshfn", "numntbsh"))
    c.cl("numnf", "Numn : NN0 --> NN0")
    c.app("fco", ["Numn : NN0 --> NN0", h], f"{NE} : NN0 --> NN0")
    c.app("ffn", [f"{NE} : NN0 --> NN0"], f"{NE} Fn NN0")
    c.cl(fn, f"{op} Fn NN0")
    co = f"( {op} o. {NE} )"
    c.app("fnfco", [f"{op} Fn NN0", f"{NE} : NN0 --> NN0"], f"{co} Fn NN0")
    ck = c.sub("k e. NN0")
    e1 = eq(f"( {co} ` k )", f"( {op} ` ( {NE} ` k ) )")
    ck.app("fvco3", [f"{NE} : NN0 --> NN0", "k e. NN0"], e1)
    v = f"( {NE} ` k ) = ( Numn ` ( E ` k ) )"
    ck.app("fvco3", [h, "k e. NN0"], v)
    e2 = eq(f"( {op} ` ( {NE} ` k ) )",
            f"( {op} ` ( Numn ` ( E ` k ) ) )")
    ck.add("fveq2d", [v], e2)
    ck.add("ffvelcdmd", [h, "k e. NN0"], "( E ` k ) e. NN0")
    e3 = ck.th(nm, N="( E ` k )")
    e = chain(ck, e1, e2, e3)
    last = eq(f"( {co} ` k )", f"( {NE} ` k )")
    ck.add("eqtr4d", [e, v], last)
    goal = eq(co, NE)
    P.s("eqfnfvd", [c.get(f"{co} Fn NN0"), c.get(f"{NE} Fn NN0"),
                    ck.get(last)], f"|- ( {h} -> {goal} )")
    what = "free" if op == "TSh" else "bound"
    return thm(
        lab,
        f"The numeral substitution is not changed by the shift ` {op} ` of "
        f"{what} variables, because numerals are closed, by ~ {nm} .",
        f"|- ( {h} -> {goal} )", P.steps)


# 2. Ground instances of terms.

def gnd():
    parts = ["E : NN0 --> NN0", gr("A", "N")]
    P, H, c = start(parts)
    X = rw("A")
    c.th("rznsnumf", E="E")
    c.th("trewncl", A="A", N="N", S=NE, M="0")
    e1 = c.th("trewnxtsh", A="A", N="N", S=NE, M="0")
    e2 = c.th("rznsnumtsh", E="E")
    f = eq(f"( TRewn ` ( TSh o. {NE} ) )", f"( TRewn ` {NE} )")
    c.add("fveq2d", [e2], f)
    f2 = eq(f"( ( TRewn ` ( TSh o. {NE} ) ) ` ( TSh ` A ) )", X)
    c.add("fveq12d", [f, "( TSh ` A ) = A"], f2)
    e = chain(c, e1, f2)
    goal = gr(X)
    c.add("jca", [f"{X} e. {S0T}", e], goal)
    return thm(
        "rznsgnd",
        "The numeral instance of a semiterm without free variables is a "
        "ground term:  a closed term fixed by the shift ` TSh ` , "
        "by ~ trewnxtsh and ~ rznsnumtsh .",
        f"|- ( {H} -> {goal} )", P.steps)


def gval():
    bf = f"( B e. {M} /\\ F e. {M} )"
    parts = ["E : NN0 --> NN0", "A e. ( STerm ` N )", bf]
    P, H, c = start(parts)
    X = rw("A")
    c.th("rznsnumf", E="E")
    stdmap(c, "B", "F")
    TV = f"( TValn ` {W} )"
    r = c.th("frewnstval", W=W, S=NE, L="0", B="B", F="F", A="A", N="N")
    e1 = split_top(r, "->")[1]
    c.add("mpd", ["A e. ( STerm ` N )", r], e1)
    IS = f"( k e. NN0 |-> ( B ( {TV} ` ( {NE} ` k ) ) F ) )"
    ck = c.sub("k e. NN0")
    v = f"( {NE} ` k ) = ( Numn ` ( E ` k ) )"
    ck.app("fvco3", ["E : NN0 --> NN0", "k e. NN0"], v)
    f1 = eq(f"( {TV} ` ( {NE} ` k ) )", f"( {TV} ` ( Numn ` ( E ` k ) ) )")
    ck.add("fveq2d", [v], f1)
    f2 = eq(f"( B ( {TV} ` ( {NE} ` k ) ) F )",
            f"( B ( {TV} ` ( Numn ` ( E ` k ) ) ) F )")
    ck.add("oveqd", [f1], f2)
    ck.add("ffvelcdmd", ["E : NN0 --> NN0", "k e. NN0"], "( E ` k ) e. NN0")
    f3 = ck.th("stdnnumstd", B="B", F="F", N="( E ` k )")
    f4 = chain(ck, f2, f3)
    m1 = eq(IS, "( k e. NN0 |-> ( E ` k ) )")
    c.add("mpteq2dva", [ck.get(f4)], m1)
    m2 = eq("E", "( k e. NN0 |-> ( E ` k ) )")
    c.add("feqmptd", ["E : NN0 --> NN0"], m2)
    m = eq(IS, "E")
    c.add("eqtr4d", [m1, m2], m)
    f5 = eq(f"( {IS} ( {TV} ` A ) F )", val("E", "A", "F"))
    c.add("oveq1d", [m], f5)
    goal = chain(c, e1, f5)
    return thm(
        "rznsgval",
        "The value in the standard model ` ( CCfld |``s NN0 ) ` of the "
        "numeral instance of a semiterm, under any assignments, is the "
        "value of the semiterm with ` E ` as the bound assignment, by "
        "~ frewnstval and ~ stdnnumstd .",
        f"|- ( {H} -> {goal} )", P.steps)


def gnum():
    parts = [f"( E : NN0 --> NN0 /\\ F e. {M} )", gr("A", "N")]
    P, H, c = start(parts)
    X = rw("A")
    c.th("rznsgnd", E="E", A="A", N="N")
    p = c.th("rzntnum", B="F", F="F", A=X)
    e = c.th("rznsgval", E="E", A="A", N="N", B="F", F="F")
    v = val("E", "A", "F")
    f1 = eq(f"( Numn ` {val('F', X, 'F')} )", f"( Numn ` {v} )")
    c.add("fveq2d", [e], f1)
    f2 = eq(f"( {X} =n ( Numn ` {val('F', X, 'F')} ) )",
            f"( {X} =n ( Numn ` {v} ) )")
    c.add("oveq2d", [f1], f2)
    goal = f"R0n |-n ( {X} =n ( Numn ` {v} ) )"
    c.add("breqtrd", [p, f2], goal)
    return thm(
        "rznsgnum",
        "Cobham's theory ` R0n ` proves that the numeral instance of a "
        "semiterm without free variables equals the numeral of the value "
        "of the semiterm with ` E ` as the bound assignment, by ~ rzntnum "
        "and ~ rznsgval .",
        f"|- ( {H} -> {goal} )", P.steps)


# 3. Completeness for atoms.

HS = [f"( E : NN0 --> NN0 /\\ F e. {M} )",
      f"( {gr('A', 'N')} /\\ {gr('C', 'N')} )"]


def mlem(kind):
    P, H, c = start(HS)
    X, Y = rw("A"), rw("C")
    c.th("rznsgnd", E="E", A="A", N="N")
    c.th("rznsgnd", E="E", A="C", N="N")
    op, rel, ref, beq, lab = (
        ("=n", "=", "rzntsateq", "eqeq12d", "rznsmeq") if kind == "eq"
        else ("<n", "<", "rzntsatlt", "breq12d", "rznsmlt"))
    r = c.th(ref, B="F", F="F", A=X, C=Y)
    eA = c.th("rznsgval", E="E", A="A", N="N", B="F", F="F")
    eC = c.th("rznsgval", E="E", A="C", N="N", B="F", F="F")
    vA, vC = val("E", "A", "F"), val("E", "C", "F")
    f = (f"( {val('F', X, 'F')} {rel} {val('F', Y, 'F')} <-> "
         f"{vA} {rel} {vC} )")
    c.add(beq, [eA, eC], f)
    goal = f"( {W} |=n ( {X} {op} {Y} ) <-> {vA} {rel} {vC} )"
    c.add("bitrd", [r, f], goal)
    what = "equation" if kind == "eq" else "inequality"
    return thm(
        lab,
        f"The standard model satisfies the {what} between the numeral "
        "instances of two semiterms without free variables exactly when "
        f"the {what} holds between their values with ` E ` as the bound "
        f"assignment, by ~ {ref} and ~ rznsgval .",
        f"|- ( {H} -> {goal} )", P.steps)


OPS = {"=n": ("eq", False, "satneqb", "fnegeq", "=/=n", "frewneq"),
       "=/=n": ("eq", True, "satnneb", "fnegne", "=n", "frewnne"),
       "<n": ("lt", False, "satnltb", "fneglt", "-.<n", "frewnlt"),
       "-.<n": ("lt", True, "satnnltb", "fnegnlt", "<n", "frewnnlt")}
NAMES = {"=n": "eq", "=/=n": "ne", "<n": "lt", "-.<n": "nlt"}


def atom(op, refute):
    base, negop, sref, fneg, opp, frew = OPS[op]
    P, H, c = start(HS)
    X, Y = rw("A"), rw("C")
    vA, vC = val("E", "A", "F"), val("E", "C", "F")
    st = sat("E", f"( A {op} C )", "F")
    I = f"( ( FRewn ` ( A {op} C ) ) ` {NE} )"
    emap(c, "E")
    stdmap(c, "E", "F")
    for v in ("A", "C"):
        c.th("stermelnn0", A=v, N="N")
        valnn0(c, "E", v, "F", "N")
    for v in ("A", "C"):
        c.splitall(c.th("rznsgnd", E="E", A=v, N="N"))
    # Satisfaction is the relation between the values.
    bi = c.th(sref, W=W, V="_V", A="A", C="C", B="E", F="F")
    mem = f"( E e. {D} /\\ F e. {D} )"
    rel0 = {"=n": f"{vA} = {vC}", "=/=n": f"{vA} =/= {vC}",
            "<n": f"{vA} ( lt ` {W} ) {vC}",
            "-.<n": f"-. {vA} ( lt ` {W} ) {vC}"}[op]
    c.add("biantrurd", [mem], f"( {rel0} <-> ( {mem} /\\ {rel0} ) )")
    sb = f"( {st} <-> {rel0} )"
    c.add("bitr4d", [bi, f"( {rel0} <-> ( {mem} /\\ {rel0} ) )"], sb)
    brel = f"{vA} = {vC}" if base == "eq" else f"{vA} < {vC}"
    rel = rel0
    if base == "lt":
        s = c.th("stdnlt", A=vA, B=vC)
        if negop:
            rel = f"-. {brel}"
            c.add("notbid", [s], f"( {rel0} <-> {rel} )")
            s = f"( {rel0} <-> {rel} )"
        else:
            rel = brel
        c.add("bitrd", [sb, s], f"( {st} <-> {rel} )")
        sb = f"( {st} <-> {rel} )"
    bop, nbop, mlab = (("=n", "=/=n", "rznsmeq") if base == "eq"
                       else ("<n", "-.<n", "rznsmlt"))
    mbi = c.th(mlab, E="E", F="F", A="A", C="C", N="N")
    ms = f"{W} |=n ( {X} {bop} {Y} )"
    hyp = f"-. {st}" if refute else st
    d = c.sub(hyp)
    if not refute:
        d.add("mpbid", [st, sb], rel)
    else:
        d.add("mtbid", [hyp, sb], f"-. {rel}")
    btrue = negop == refute
    if negop and not refute and base == "eq":
        d.add("neneqd", [rel], f"-. {brel}")
    if negop and refute:
        if base == "eq":
            n = P.s("nne", [], f"|- ( -. {rel} <-> {brel} )")
            d.add("sylib", [f"-. {rel}", n], brel)
        else:
            d.add("notnotrd", [f"-. {rel}"], brel)
    if btrue:
        d.add("mpbird", [brel, mbi], ms)
        cp, prem, res = ("rzntcpeq" if base == "eq" else "rzntcplt", ms,
                         f"( {X} {bop} {Y} )")
    else:
        d.add("mtbird", [f"-. {brel}", mbi], f"-. {ms}")
        cp, prem, res = ("rzntcpne" if base == "eq" else "rzntcpnlt",
                         f"-. {ms}", f"( {X} {nbop} {Y} )")
    imp = d.th(cp, A=X, C=Y)
    d.add("mpd", [prem, imp], f"R0n |-n {res}")
    c.th("rznsnumf", E="E")
    c.th("rznsmap", S=NE, L="0")
    e = c.th(frew, S=NE, A="A", B="C")
    if not refute:
        assert res == f"( {X} {op} {Y} )"
        goal = f"R0n |-n {I}"
        d.add("breqtrrd", [f"R0n |-n {res}", e], goal)
    else:
        assert res == f"( {X} {opp} {Y} )"
        f1 = eq(f"( FNeg ` {I} )", f"( FNeg ` ( {X} {op} {Y} ) )")
        c.add("fveq2d", [e], f1)
        f2 = c.th(fneg, A=X, B=Y)
        ch = chain(c, f1, f2)
        goal = f"R0n |-n ( FNeg ` {I} )"
        d.add("breqtrrd", [f"R0n |-n {res}", ch], goal)
    concl = f"|- ( {H} -> ( {hyp} -> {goal} ) )"
    P.s("ex", [d.get(goal)], concl)
    name = ("rznsr" if refute else "rznsc") + NAMES[op]
    if refute:
        what = (f"if the standard model does not satisfy ` ( A {op} C ) ` "
                "with ` E ` as the bound assignment, then ` R0n ` refutes "
                "its numeral instance")
    else:
        what = (f"if the standard model satisfies ` ( A {op} C ) ` with "
                "` E ` as the bound assignment, then ` R0n ` proves its "
                "numeral instance")
    cps = "~ rzntcpeq and ~ rzntcpne" if base == "eq" else \
        "~ rzntcplt and ~ rzntcpnlt"
    return thm(
        name,
        f"Completeness of ` R0n ` for atomic formulas:  for semiterms "
        f"` A ` and ` C ` without free variables, {what}.  This follows "
        f"from {cps} with ~ {mlab} .",
        concl, P.steps)


# 4. Elimination of the bounded disjunction.

def orel():
    parts = [f"T C_ {S0}", f"( A e. {S0} /\\ B e. {S0} /\\ C e. {S0} )",
             "( T |-n ( A ->n C ) /\\ T |-n ( B ->n C ) /\\ "
             "T |-n ( A \\/n B ) )"]
    P, H, c = start(parts)
    c.th("prvnlorm", T="T", A="A", B="B", C="C", D="C")
    e = c.th("eqthnpornim", A="C", B="C")
    nc = "( FNeg ` C )"
    c.add("breqtrrd", ["T |-n ( C \\/n C )", e], f"T |-n ( {nc} ->n C )")
    c.th("sfnegcl", A="C", N="0")
    R.theory(c)
    tp = ext(c, "T", nc)
    imp = c.th("prvnddedl", T="T", A=nc, B="C")
    c.add("mpd", [f"T |-n ( {nc} ->n C )", imp], f"{tp} |-n C")
    c.th("prvndcon", B="F.n", T=tp, A="C")
    c.th("eqthnpraa", A=nc, T="T")
    e2 = c.th("sfnegneg", A="C", N="0")
    goal = "T |-n C"
    c.add("breqtrd", [f"T |-n ( FNeg ` {nc} )", e2], goal)
    return thm(
        "rznsorel",
        "Elimination of a disjunction:  if ` ( A \\/n B ) ` is provable and "
        "both ` A ` and ` B ` imply ` C ` , then ` C ` is provable.  "
        "By ~ prvnlorm , ` ( C \\/n C ) ` is provable, and adding the "
        "negation of ` C ` gives a contradiction.",
        f"|- ( {H} -> {goal} )", P.steps)


XB = "( 0 ( FSubst ` ( BOrn ` x ) ) U )"
HB = "A. i e. ( 0 ..^ x ) T |-n ( ( U =n ( Numn ` i ) ) ->n C )"


def sbx(t, v):
    return " ".join(v if w == "x" else w for w in t.split())


def borim():
    P = Pf()
    ps = f"( {HB} -> T |-n ( {XB} ->n C ) )"
    hs = []
    for v in ("0", "y", "( y + 1 )", "K"):
        new, e = weq(P, f"x = {v}", parse(ps), "x", v)
        assert new == sbx(ps, v)
        hs.append(e)
    parts = [f"T C_ {S0}", f"U e. {S0T}", f"C e. {S0}"]
    ph = conj(parts)
    c0 = C(P, ph, parts=parts)
    x0 = sbx(XB, "0")
    c0.cl("born0", "( BOrn ` 0 ) = F.n")
    f1 = "( FSubst ` ( BOrn ` 0 ) ) = ( FSubst ` F.n )"
    c0.add("fveq2d", ["( BOrn ` 0 ) = F.n"], f1)
    f2 = eq(x0, "( 0 ( FSubst ` F.n ) U )")
    c0.add("oveqd", [f1], f2)
    e3 = c0.th("fsubstbot", K="0", U="U")
    ch = chain(c0, f2, e3)
    f4 = eq(f"( {x0} ->n C )", "( F.n ->n C )")
    c0.add("oveq1d", [ch], f4)
    R.theory(c0)
    ax = c0.th("prvndax4", T="T", V="_V", A="C")
    g0 = f"T |-n ( {x0} ->n C )"
    c0.add("breqtrrd", [ax, f4], g0)
    c0.add("a1d", [g0], sbx(ps, "0"))
    psy = sbx(ps, "y")
    hy1 = sbx(HB, "( y + 1 )")
    hy = sbx(HB, "y")
    xy = sbx(XB, "y")
    xy1 = sbx(XB, "( y + 1 )")
    cs = C(P, f"( ( {ph} /\\ y e. NN0 ) /\\ {psy} )",
           parts=[f"( {ph} /\\ y e. NN0 )", psy])
    cs.splitall(f"( {ph} /\\ y e. NN0 )")
    goal = f"T |-n ( {xy1} ->n C )"
    c1 = cs.sub(hy1)
    c1.th("fzossfzop1", N="y")
    body = "T |-n ( ( U =n ( Numn ` i ) ) ->n C )"
    imp = c1.th("ssralv", A="( 0 ..^ y )", B="( 0 ..^ ( y + 1 ) )", x="i",
                ph=body)
    c1.add("mpd", [hy1, imp], hy)
    c1.add("mpd", [hy, psy], f"T |-n ( {xy} ->n C )")
    c1.th("fzonn0p1", N="y")
    c1.inst(hy1, ["y"])
    eqy = "( U =n ( Numn ` y ) )"
    dis = f"( {xy} \\/n {eqy} )"
    c1.need(f"{xy} e. {S0}")
    c1.need(f"{eqy} e. {S0}")
    c1.need(f"{dis} e. {S0}")
    R.theory(c1)
    tp = ext(c1, "T", dis)
    lift(c1, "T", tp, f"( {xy} ->n C )")
    lift(c1, "T", tp, f"( {eqy} ->n C )")
    c1.th("rznsorel", T=tp, A=xy, B=eqy, C="C")
    imp = c1.th("prvnddedr", A=dis, T="T", B="C")
    c1.add("mpd", [f"{tp} |-n C", imp], f"T |-n ( {dis} ->n C )")
    e = c1.th("rznpborsb", N="y", U="U")
    f = eq(f"( {xy1} ->n C )", f"( {dis} ->n C )")
    c1.add("oveq1d", [e], f)
    c1.add("breqtrrd", [f"T |-n ( {dis} ->n C )", f], goal)
    st = P.s("ex", [c1.get(goal)], f"|- ( {cs.s} -> ( {hy1} -> {goal} ) )")
    concl = f"|- ( ( {ph} /\\ K e. NN0 ) -> {sbx(ps, 'K')} )"
    P.s("nn0indd", hs + [c0.get(sbx(ps, "0")), st], concl)
    return thm(
        "rznsborim",
        "If a closed term ` U ` equal to any numeral less than ` K ` "
        "implies ` C ` , then the formula ` ( BOrn `` K ) ` of ~ df-born "
        "with ` U ` substituted implies ` C ` .  Proved by induction on "
        "` K ` with ~ rznpborsb and ~ rznsorel .",
        concl, P.steps)


def borel():
    parts = [f"T C_ {S0}", f"( U e. {S0T} /\\ C e. {S0} /\\ K e. NN0 )"]
    P, H, c = start(parts)
    XK = sbx(XB, "K")
    hk = sbx(HB, "K")
    pr = f"( T |-n {XK} /\\ {hk} )"
    d = c.sub(pr)
    d.splitall(pr)
    imp = d.th("rznsborim", T="T", U="U", C="C", K="K")
    d.add("mpd", [hk, imp], f"T |-n ( {XK} ->n C )")
    goal = d.th("prvndmp", B="C", T="T", A=XK)
    concl = f"|- ( {H} -> ( {pr} -> {goal} ) )"
    P.s("ex", [d.get(goal)], concl)
    return thm(
        "rznsborel",
        "Elimination of the bounded disjunction ` ( BOrn `` K ) ` of "
        "~ df-born :  if its instance at a closed term ` U ` is provable, "
        "and ` U ` equal to any numeral less than ` K ` implies ` C ` , "
        "then ` C ` is provable, by ~ rznsborim .",
        concl, P.steps)


def bql():
    parts = [f"U e. {S0T}", "K e. NN0", f"C e. {S0}"]
    P, H, c = start(parts)
    hk = sbx(HB, "K").replace(" T |-n ", " R0n |-n ")
    XK = sbx(XB, "K")
    d = c.sub(hk)
    imp = d.th("rznsborim", T="R0n", U="U", C="C", K="K")
    d.add("mpd", [hk, imp], f"R0n |-n ( {XK} ->n C )")
    d.th("rznpborl", N="K", U="U")
    lt = "( U <n ( Numn ` K ) )"
    d.need(f"{lt} e. {S0}")
    tp = ext(d, "R0n", lt)
    lift(d, "R0n", tp, f"( {XK} ->n C )")
    lift(d, "R0n", tp, f"( {lt} ->n {XK} )")
    d.need(f"{XK} e. {S0}")
    d.th("prvndmp", B=XK, T=tp, A=lt)
    d.th("prvndmp", B="C", T=tp, A=XK)
    imp = d.th("prvnddedr", A=lt, T="R0n", B="C")
    goal = f"R0n |-n ( {lt} ->n C )"
    d.add("mpd", [f"{tp} |-n C", imp], goal)
    concl = f"|- ( {H} -> ( {hk} -> {goal} ) )"
    P.s("ex", [d.get(goal)], concl)
    return thm(
        "rznsbql",
        "The bounded quantifier rule of ` R0n ` :  if a closed term ` U ` "
        "equal to any numeral less than ` K ` implies ` C ` , then ` U ` "
        "less than the numeral of ` K ` implies ` C ` .  This is the key "
        "use of the axioms ~ rznbor , through ~ rznpborl and ~ rznsborim .",
        concl, P.steps)


# 5. Instances of bounded quantifiers.

KIND = {"al": ("-.<n", "\\/n", "A.n", "sformnlt", "sformor", "frewnnlt",
               "frewnor", "frewnal", "fsubstnlt", "fsubstor"),
        "ex": ("<n", "/\\n", "E.n", "sformlt", "sforman", "frewnlt",
               "frewnan", "frewnex", "fsubstlt", "fsubstan")}


def bvar(c, lv):
    """Proves ` ( BVar `` 0 ) e. ( STerm `` lv ) ` for ` lv = ( n + 1 ) ` ."""
    n = lv.split()[1]
    c.th("peano2nn0", N=n)
    c.th("nn0p1gt0", N=n)
    bi = c.th("stermbvar", N=lv, A="0")
    c.add("mpbird", [f"0 < {lv}", bi], f"{BV} e. ( STerm ` {lv} )")
    c.nn0(BV)


def atomcl(c, kind, tb, lv):
    """The atom ` ( ( BVar `` 0 ) rel tb ) ` is a semiformula of level
    ` lv ` ."""
    rel, _, _, sf = KIND[kind][:4]
    at = f"( {BV} {rel} {tb} )"
    c.nn0(tb)
    b2 = f"( {BV} e. ( STerm ` {lv} ) /\\ {tb} e. ( STerm ` {lv} ) )"
    c.need(b2)
    bi = c.th(sf, N=lv, A=BV, B=tb)
    c.add("mpbird", [b2, bi], f"{at} e. ( SForm ` {lv} )")
    c.nn0(at)
    return at


def bodycl(c, kind):
    """Membership facts for the body of a bounded quantifier."""
    con, sf2 = KIND[kind][1], KIND[kind][4]
    lv = "( N + 1 )"
    c.th("stermdm", A="A", N="N")
    bvar(c, lv)
    c.th("stermoptbshcl", A="A", N="N")
    at = atomcl(c, kind, "( TBSh ` A )", lv)
    body = f"( {at} {con} P )"
    c.nn0("P")
    b3 = f"( {at} e. ( SForm ` {lv} ) /\\ P e. ( SForm ` {lv} ) )"
    c.need(b3)
    bi = c.th(sf2, N=lv, A=at, B="P")
    c.add("mpbird", [b3, bi], f"{body} e. ( SForm ` {lv} )")
    c.nn0(body)
    return at, body


def shape(kind):
    rel, con, q, _, _, frel, fcon, fq = KIND[kind][:8]
    parts = ["A e. ( STerm ` N )", "P e. ( SForm ` ( N + 1 ) )",
             f"S : NN0 --> {S0T}"]
    P, H, c = start(parts)
    at, body = bodycl(c, kind)
    L = lift_("S")
    lv, lv0 = "( N + 1 )", "( 0 + 1 )"
    c.th("rznsmap", S="S", L="0")
    c.th("frewnliftf", S="S", M="0")
    c.th("frewnliftcl", S="S", M="0")
    fb, fa, fp = (f"( ( FRewn ` {x} ) ` {L} )" for x in (body, at, "P"))
    for x, y in ((body, fb), (at, fa), ("P", fp)):
        c.th("frewncl", A=x, N=lv, S=L, M=lv0)
        c.nn0(y)
    e1 = c.th(fq, S="S", A=body)
    e2 = c.th(fcon, S=L, A=at, B="P")
    tb = "( TBSh ` A )"
    tl0, tl1 = rw(BV, L), rw(tb, L)
    for x, y in ((BV, tl0), (tb, tl1)):
        c.th("trewncl", A=x, N=lv, S=L, M=lv0)
        c.nn0(y)
    e3 = c.th(frel, S=L, A=BV, B=tb)
    e4 = c.th("trewnbvar", S=L, V=M, A="0")
    e5 = c.th("frewnlift0", S="S", V=M)
    e45 = chain(c, e4, e5)
    e6 = c.th("trewnxlift", A="A", N="N", S="S", M="0")
    at2 = f"( {BV} {rel} ( TBSh ` {rw('A', 'S')} ) )"
    f1 = eq(f"( {tl0} {rel} {tl1} )", at2)
    c.add("oveq12d", [e45, e6], f1)
    ea = chain(c, e3, f1)
    body2 = f"( {at2} {con} {fp} )"
    f2 = eq(f"( {fa} {con} {fp} )", body2)
    c.add("oveq1d", [ea], f2)
    eb = chain(c, e2, f2)
    f3 = eq(f"( {q} ` {fb} )", f"( {q} ` {body2} )")
    c.add("fveq2d", [eb], f3)
    goal = chain(c, e1, f3)
    lab = "rznsalsh" if kind == "al" else "rznsexsh"
    what = ("the bounded universal quantifier, ` A.n ` applied to "
            "` ( ( ( BVar `` 0 ) -.<n ( TBSh `` A ) ) \\/n P ) ` ,"
            if kind == "al" else
            "the bounded existential quantifier, ` E.n ` applied to "
            "` ( ( ( BVar `` 0 ) <n ( TBSh `` A ) ) /\\n P ) ` ,")
    return thm(
        lab,
        f"The simultaneous substitution ` S ` of closed terms in {what} "
        "is again a bounded quantifier:  the bound is substituted with "
        "` S ` and the body with the lifted substitution, by ~ "
        f"{fq} , ~ {fcon} , ~ {frel} and ~ trewnxlift .",
        f"|- ( {H} -> {goal} )", P.steps)


def instance(kind):
    rel, con = KIND[kind][:2]
    fsrel, fscon = KIND[kind][8:10]
    parts = ["A e. ( STerm ` N )", "P e. ( SForm ` ( N + 1 ) )",
             f"( S : NN0 --> {S0T} /\\ U e. {S0T} )"]
    P, H, c = start(parts)
    L = lift_("S")
    lv, lv0 = "( N + 1 )", "( 0 + 1 )"
    a2 = rw("A", "S")
    c.th("trewncl", A="A", N="N", S="S", M="0")
    tbe = c.th("eqthnptbsh", A=a2)
    c.th("stermoptbshcl", A=a2, N="0")
    bvar(c, lv0)
    tb = f"( TBSh ` {a2} )"
    at = atomcl(c, kind, tb, lv0)
    c.th("frewnliftf", S="S", M="0")
    fp = f"( ( FRewn ` P ) ` {L} )"
    c.th("frewncl", A="P", N=lv, S=L, M=lv0)
    c.nn0(fp)
    c.nn0("U")
    for x in (at, fp):
        c.th("sformopsubstlw", A=x, U="U", K="0")
        c.nn0(f"( 0 ( FSubst ` {x} ) U )")
    e1 = c.th(fscon, K="0", U="U", A=at, B=fp)
    t0 = f"( ( 0 TSubst U ) ` {BV} )"
    t1 = f"( ( 0 TSubst U ) ` {tb} )"
    e2 = c.th("tsubstbvar", K="0", U="U")
    c.add("eqeltrd", [e2, "U e. NN0"], f"{t0} e. NN0")
    f1 = eq(t1, f"( ( 0 TSubst U ) ` {a2} )")
    c.add("fveq2d", [tbe], f1)
    e3 = c.th("eqthnptsb", A=a2, U="U", K="0")
    e13 = chain(c, f1, e3)
    c.nn0(a2)
    c.add("eqeltrd", [e13, f"{a2} e. NN0"], f"{t1} e. NN0")
    e4 = c.th(fsrel, K="0", U="U", A=BV, B=tb)
    f2 = eq(f"( {t0} {rel} {t1} )", f"( U {rel} {a2} )")
    c.add("oveq12d", [e2, e13], f2)
    ea = chain(c, e4, f2)
    e5 = c.th("frewnxinst", A="P", N=lv, S="S", W="U")
    sa, sp = (f"( 0 ( FSubst ` {x} ) U )" for x in (at, fp))
    f3 = eq(f"( {sa} {con} {sp} )",
            f"( ( U {rel} {a2} ) {con} ( ( FRewn ` P ) ` ( U Consn S ) ) )")
    c.add("oveq12d", [ea, e5], f3)
    goal = chain(c, e1, f3)
    lab = "rznsalin" if kind == "al" else "rznsexin"
    what = "universal" if kind == "al" else "existential"
    return thm(
        lab,
        f"The instance at a closed term ` U ` of the body of a bounded "
        f"{what} quantifier after a substitution ` S ` of closed terms, "
        "as given by "
        f"~ {'rznsalsh' if kind == 'al' else 'rznsexsh'} :  the bound "
        "variable becomes ` U ` and the body is substituted with "
        "` ( U Consn S ) ` , by ~ frewnxinst , ~ eqthnptbsh and "
        "~ eqthnptsb .",
        f"|- ( {H} -> {goal} )", P.steps)


def sem(kind):
    rel, con, q = KIND[kind][:3]
    parts = [f"( E e. {M} /\\ F e. {M} )", "A e. ( STerm ` N )",
             "P e. ( SForm ` ( N + 1 ) )"]
    P, H, c = start(parts)
    at, body = bodycl(c, kind)
    stdmap(c, "E", "F")
    mem = f"( E e. {D} /\\ F e. {D} )"
    c.need(mem)
    vA = valnn0(c, "E", "A", "F", "N")
    sbs = P.s("stdnbas", [], f"|- NN0 = ( Base ` {W} )")
    lhs = sat("E", f"( {q} ` {body} )", "F")
    iE = "( i Consn E )"
    sbody = sat(iE, body, "F")
    qn = "A." if kind == "al" else "E."
    e1 = c.th("satnalb" if kind == "al" else "satnexb", W=W, V="_V", A=body,
              B="E", F="F", a="i")
    ci = c.sub("i e. NN0")
    ci.add("eleqtrdi", ["i e. NN0", sbs], f"i e. ( Base ` {W} )")
    ci.th("consncl", A="i", X=f"( Base ` {W} )", B="E")
    satat, satp = sat(iE, at, "F"), sat(iE, "P", "F")
    e2 = ci.th("satnorb" if kind == "al" else "satnanb", W=W, V="_V", A=at,
               C="P", B=iE, F="F")
    tb = "( TBSh ` A )"
    e3 = ci.th("satnnltb" if kind == "al" else "satnltb", W=W, V="_V", A=BV,
               C=tb, B=iE, F="F")
    e4 = ci.th("tvalnbvar", W=W, V="_V", B=iE, F="F", A="0")
    e5 = ci.th("consn0", A="i", B="E", V="NN0", W=M)
    ex = chain(ci, e4, e5)
    e6 = ci.th("tvalnsbsh", W=W, V="_V", B="E", F="F", X="i", A="A", N="N")
    x, y = val(iE, BV, "F"), val(iE, tb, "F")
    ci.add("eqcomd", [e6], eq(y, vA))
    lt = f"( lt ` {W} )"
    b1 = f"( {x} {lt} {y} <-> i {lt} {vA} )"
    ci.add("breq12d", [ex, eq(y, vA)], b1)
    b2 = ci.th("stdnlt", A="i", B=vA)
    b3 = f"( {x} {lt} {y} <-> i < {vA} )"
    ci.add("bitrd", [b1, b2], b3)
    rel0 = f"{x} {lt} {y}"
    r = f"i < {vA}"
    if kind == "al":
        ci.add("notbid", [b3], f"( -. {rel0} <-> -. {r} )")
        b3 = f"( -. {rel0} <-> -. {r} )"
        rel0, r = f"-. {rel0}", f"-. {r}"
    memi = f"( {iE} e. {D} /\\ F e. {D} )"
    ci.need(memi)
    bt = f"( {rel0} <-> ( {memi} /\\ {rel0} ) )"
    ci.add("biantrurd", [memi], bt)
    ci.add("bitr4d", [e3, bt], f"( {satat} <-> {rel0} )")
    ci.add("bitrd", [f"( {satat} <-> {rel0} )", b3], f"( {satat} <-> {r} )")
    if kind == "al":
        o = f"( ( {satat} \\/ {satp} ) <-> ( {r} \\/ {satp} ) )"
        ci.add("orbi1d", [f"( {satat} <-> {r} )"], o)
        ci.add("bitrd", [e2, o], f"( {sbody} <-> ( {r} \\/ {satp} ) )")
        fin = f"( i < {vA} -> {satp} )"
        im = P.s("imor", [], f"|- ( {fin} <-> ( {r} \\/ {satp} ) )")
        ci.add("bitr4di", [f"( {sbody} <-> ( {r} \\/ {satp} ) )", im],
               f"( {sbody} <-> {fin} )")
    else:
        o = f"( ( {satat} /\\ {satp} ) <-> ( {r} /\\ {satp} ) )"
        ci.add("anbi1d", [f"( {satat} <-> {r} )"], o)
        fin = f"( {r} /\\ {satp} )"
        ci.add("bitrd", [e2, o], f"( {sbody} <-> {fin} )")
    rb = f"( {qn} i e. NN0 {sbody} <-> {qn} i e. NN0 {fin} )"
    c.add("ralbidva" if kind == "al" else "rexbidva",
          [ci.get(f"( {sbody} <-> {fin} )")], rb)
    qd = f"{qn} i e. ( Base ` {W} ) {sbody}"
    bq = f"( {qd} <-> ( {mem} /\\ {qd} ) )"
    c.add("biantrurd", [mem], bq)
    c.add("bitr4d", [e1, bq], f"( {lhs} <-> {qd} )")
    rq = P.s("raleqi" if kind == "al" else "rexeqi", [sbs],
             f"|- ( {qn} i e. NN0 {sbody} <-> {qd} )")
    c.add("bitr4di", [f"( {lhs} <-> {qd} )", rq],
          f"( {lhs} <-> {qn} i e. NN0 {sbody} )")
    goal = f"( {lhs} <-> {qn} i e. NN0 {fin} )"
    c.add("bitrd", [f"( {lhs} <-> {qn} i e. NN0 {sbody} )", rb], goal)
    lab = "rznsalsat" if kind == "al" else "rznsexsat"
    what = ("a bounded universal quantifier holds in the standard model "
            "exactly when the body holds for every ` i ` below the value of "
            "the bound" if kind == "al" else
            "a bounded existential quantifier holds in the standard model "
            "exactly when the body holds for some ` i ` below the value of "
            "the bound")
    return thm(
        lab,
        f"Semantics of bounded quantifiers:  {what}, with ` i ` put in "
        "front of the bound assignment, by ~ "
        f"{'satnalb' if kind == 'al' else 'satnexb'} , ~ tvalnsbsh and "
        "~ stdnlt .",
        f"|- ( {H} -> {goal} )", P.steps)


smap()
numf()
numsh("TSh")
numsh("TBSh")
gnd()
gval()
gnum()
mlem("eq")
mlem("lt")
for _op in ("=n", "=/=n", "<n", "-.<n"):
    atom(_op, False)
    atom(_op, True)
orel()
borim()
borel()
bql()
shape("al")
shape("ex")
instance("al")
instance("ex")
sem("al")
sem("ex")
