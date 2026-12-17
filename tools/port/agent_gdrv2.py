"""Inversion of coded derivations ` Drvn ` :  accessors of a derivation
step, the inversion theorem (every code of a derivation is built by one of
the eight clauses of ~ df-drvn from codes of derivations), its converse, and
the quantifier-free recursion equation of ` Drvn ` in terms of accessors."""
from agent_gdrv1 import (Pf, Ctx, parse, txt, sub, subs, pclass, eqhyp,
                         ceqhyp, nn0fact, rulestmt, RULES, intro, phi, rw,
                         flat, conjt, S0, CLASSES)
import agent_gdrv1 as g1

AUTHOR = "opus"
MOD = g1.MOD
BOUND = g1.BOUND + ["n", "f", "r"]
RN = list(RULES)
GUARD = f"( LSetn ` G ) C_ {S0}"
SD = "( DConcn ` D )"
X = "( NC2nd ` ( D - 1 ) )"
# Letters of the data components in the statements.
LET = {"D": "x", "E": "y", "G": "m", "H": "n", "A": "a", "B": "b", "U": "t"}
# Letters of the witnesses after opening the quantifiers (as in df-drvn).
REN = {"x": "d", "y": "e", "m": "g", "n": "h", "a": "p", "b": "q", "t": "u"}
# Letters of the clause variables of df-drvn.
LOW = {"S": "s", "G": "g", "H": "h", "A": "p", "B": "q", "U": "u",
       "D": "d", "E": "e"}
WHAT = ["identity", "verum", "weakening", "disjunction", "conjunction",
        "universal quantifier", "existential quantifier", "cut"]


def dvs(theorem):
    words = set(theorem["concl"].split())
    for _, h in theorem["hyps"]:
        words.update(h.split())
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


def thm(label, text, concl, steps, hyps=()):
    t = dict(label=label, lean=None, module=MOD, text=text,
             hyps=list(hyps), concl=concl, steps=steps)
    t["dvlines"] = dvs(t)
    return t


# The statements ` Kk ` and ` Ck ` .

def ruleinfo(k):
    """Hypothesis, clause hypothesis, code, data, ordered components with
    domains, and the body (guard and clause hypothesis) of rule ` k ` ."""
    rule = RN[k]
    H, hyp, code, _ = rulestmt(rule)
    mem = txt(parse(H)[2])
    dom = {}
    for a in flat(mem):
        n = parse(a)
        if n[2] == "e.":
            dom[txt(n[3])] = txt(n[4])
    data = txt(pclass(code.split(), 0)[1][4])
    inner = txt(pclass(data.split(), 0)[1][4])
    order = [w for w in inner.split() if w in LET]
    comps = [(L, dom[L]) for L in order]
    body = f"( {GUARD} /\\ {hyp} )" if "G" in dom else hyp
    return H, hyp, code, data, comps, body


def kstmt(k, main="D"):
    """The statement ` Kk ` :  ` main ` is a correct step of kind ` k ` ."""
    H, hyp, code, data, comps, body = ruleinfo(k)
    sig = {"S": "( DConcn ` Q )"}
    sig.update(LET)
    t = subs(f"( Q = {code} /\\ {body} )", sig.items())
    for L, d in reversed(comps):
        t = f"E. {LET[L]} e. {d} {t}"
    return sub(t, "Q", main)


GROUPS = [[0, 1, 2], [3, 4], [5, 6, 7]]


def orall(parts):
    return "( " + " \\/ ".join(parts) + " )"


def disj(f):
    return orall([orall([f(k) for k in g]) for g in GROUPS])


def DISJ(main="D"):
    return disj(lambda k: kstmt(k, main))


def ys(n):
    """The accessors ` Y1 ` ... ` Yn ` of the data of ` D ` ."""
    out = [X]
    for _ in range(n):
        out.append(f"( NC2nd ` {out[-1]} )")
    return out


def vals(k):
    """The accessor expressions of the data components of rule ` k ` ."""
    comps = ruleinfo(k)[4]
    n = len(comps)
    Y = ys(n)
    return [f"( NC1st ` {Y[i]} )" for i in range(1, n)] + (
        [Y[n]] if n else [])


def cstmt_w(k, letters):
    """` Ck ` with the components still named by ` letters ` ."""
    H, hyp, code, data, comps, body = ruleinfo(k)
    sig = {"S": SD}
    sig.update({L: letters[LET[L]] for L, _ in comps})
    rest = subs(body, sig.items())
    groups = []
    for L, d in comps:
        if d == "NN0":
            continue
        a = f"{letters[LET[L]]} e. {d}"
        if groups and groups[-1][0] == d:
            groups[-1][1].append(a)
        else:
            groups.append((d, [a]))
    parts = [f"( NC1st ` {X} ) = {k}"]
    if groups:
        parts.append(conjt([conjt(g[1]) for g in groups]))
    if k == 1:
        parts.append(f"( NC2nd ` {X} ) = 0")
    parts.append(rest)
    return conjt(parts)


def cstmt(k):
    comps = ruleinfo(k)[4]
    v = vals(k)
    letters = {LET[L]: v[i] for i, (L, _) in enumerate(comps)}
    return cstmt_w(k, letters)


# Helpers.

def rexchain(c, ex, vs):
    """Proves ` ex ` from witnesses ` vs ` and the instantiated body."""
    texts = [ex]
    for v in vs:
        n = parse(texts[-1])
        assert n[0] == "rex"
        texts.append(sub(txt(n[4]), n[2], v))
    c.conj(texts[-1])
    for i in range(len(vs) - 1, -1, -1):
        c.rexi(texts[i], vs[i])
    return ex


def openrex(c, ex, ws, fn):
    """Opens the leading restricted existentials of the known ` ex ` with
    the new names ` ws ` ; ` fn(c, body) ` proves the goal."""
    if not ws:
        return fn(c, ex)
    n = parse(ex)
    body = sub(txt(n[4]), n[2], ws[0])
    return c.rexe(ex, lambda c2: openrex(c2, body, ws[1:], fn), w=ws[0])


def transport(c, cur, pairs):
    """From the known ` cur ` and known ` v = w ` , the fact with each
    ` w ` replaced by ` v ` ."""
    for w, v in pairs:
        new, e = eqhyp(c.P, cur, w, v)
        c.eq(w, v)
        bi = f"( {cur} <-> {new} )"
        c.add("syl", [f"{w} = {v}", e], bi)
        c.add("mpbid", [cur, bi], new)
        cur = new
    return cur


# Accessors.

def drvnicon():
    P = Pf()
    c = Ctx(P, "D e. NN", parts=["D e. NN"])
    _, e = ceqhyp(P, "( NC1st ` ( d - 1 ) )", "d", "D")
    df = P.s("df-dconcn", [], "|- DConcn = ( d e. NN |-> "
             "( NC1st ` ( d - 1 ) ) )")
    f = P.s("fvex", [], "|- ( NC1st ` ( D - 1 ) ) e. _V")
    rhs = f"{SD} = ( NC1st ` ( D - 1 ) )"
    c.app("fvmpt", ["D e. NN"], rhs, hyps=[e, df, f])
    return thm("drvnicon", "The conclusion accessor ` DConcn ` of a "
               "positive integer.", f"|- ( D e. NN -> {rhs} )", P.steps)


def drvnicl():
    P = Pf()
    c = Ctx(P, "D e. NN", parts=["D e. NN"])
    c.app("nnm1nn0", ["D e. NN"], "( D - 1 ) e. NN0")
    c.app("nc1stcl", ["( D - 1 ) e. NN0"], "( NC1st ` ( D - 1 ) ) e. NN0")
    c.app("nc2ndcl", ["( D - 1 ) e. NN0"], f"{X} e. NN0")
    c.app("drvnicon", ["D e. NN"], f"{SD} = ( NC1st ` ( D - 1 ) )")
    c.add("eqeltrd", [f"{SD} = ( NC1st ` ( D - 1 ) )",
                      "( NC1st ` ( D - 1 ) ) e. NN0"], f"{SD} e. NN0")
    rhs = f"( {SD} e. NN0 /\\ {X} e. NN0 )"
    c.conj(rhs)
    return thm("drvnicl", "The accessors of a positive integer ` D ` "
               "viewed as a derivation step:  its conclusion "
               "` ( DConcn `` D ) ` and its data "
               "` ( NC2nd `` ( D - 1 ) ) ` are nonnegative integers.",
               f"|- ( D e. NN -> {rhs} )", P.steps)


def drvnidcn():
    P = Pf()
    c = Ctx(P, "D e. NN", parts=["D e. NN"])
    F1 = "( NC1st ` ( D - 1 ) )"
    c.app("nnm1nn0", ["D e. NN"], "( D - 1 ) e. NN0")
    c.app("nc1stcl", ["( D - 1 ) e. NN0"], f"{F1} e. NN0")
    c.app("nc2ndcl", ["( D - 1 ) e. NN0"], f"{X} e. NN0")
    c.app("drvnicon", ["D e. NN"], f"{SD} = {F1}")
    c.add("oveq1d", [f"{SD} = {F1}"], f"( {SD} Dcn {X} ) = ( {F1} Dcn {X} )")
    Q = f"( {F1} NCPair {X} )"
    c.app("dcnval", [f"{F1} e. NN0", f"{X} e. NN0"],
          f"( {F1} Dcn {X} ) = ( {Q} + 1 )")
    c.app("ncpair1st2nd", ["( D - 1 ) e. NN0"], f"{Q} = ( D - 1 )")
    c.add("oveq1d", [f"{Q} = ( D - 1 )"],
          f"( {Q} + 1 ) = ( ( D - 1 ) + 1 )")
    c.app("nncn", ["D e. NN"], "D e. CC")
    c.cl("ax-1cn", "1 e. CC")
    c.app("npcan", ["D e. CC", "1 e. CC"], "( ( D - 1 ) + 1 ) = D")
    c.trans(f"( {SD} Dcn {X} )", f"( {F1} Dcn {X} )", f"( {Q} + 1 )",
            "( ( D - 1 ) + 1 )", "D")
    rhs = f"D = ( {SD} Dcn {X} )"
    c.eq("D", f"( {SD} Dcn {X} )")
    return thm("drvnidcn", "Every positive integer ` D ` is the derivation "
               "step with conclusion ` ( DConcn `` D ) ` and data "
               "` ( NC2nd `` ( D - 1 ) ) ` .  The data is the pair of a tag "
               "` ( NC1st `` X ) ` and further data ` ( NC2nd `` X ) ` by "
               "~ ncpair1st2nd .", f"|- ( D e. NN -> {rhs} )", P.steps)


def drvnidat():
    P = Pf()
    c = g1.dcnctx(P)
    DCV = "( ( S NCPair X ) + 1 )"
    C = "( S Dcn X )"
    c.add("oveq1d", [f"{C} = {DCV}"], f"( {C} - 1 ) = ( {DCV} - 1 )")
    c.app("nn0cn", ["( S NCPair X ) e. NN0"], "( S NCPair X ) e. CC")
    c.cl("ax-1cn", "1 e. CC")
    c.app("pncan", ["( S NCPair X ) e. CC", "1 e. CC"],
          f"( {DCV} - 1 ) = ( S NCPair X )")
    c.trans(f"( {C} - 1 )", f"( {DCV} - 1 )", "( S NCPair X )")
    c.add("fveq2d", [f"( {C} - 1 ) = ( S NCPair X )"],
          f"( NC2nd ` ( {C} - 1 ) ) = ( NC2nd ` ( S NCPair X ) )")
    c.app("nc2ndpair", ["S e. NN0", "X e. NN0"],
          "( NC2nd ` ( S NCPair X ) ) = X")
    c.trans(f"( NC2nd ` ( {C} - 1 ) )", "( NC2nd ` ( S NCPair X ) )", "X")
    return thm("drvnidat", "The data accessor recovers the data of a "
               "derivation step.  Together with ~ dcncon this makes the "
               "decomposition of ~ drvnidcn unique.",
               f"|- ( {c.s} -> ( NC2nd ` ( {C} - 1 ) ) = X )", P.steps)


def drvnidlt():
    P = Pf()
    c = Ctx(P, "D e. NN", parts=["D e. NN"])
    c.app("drvnicl", ["D e. NN"], f"( {SD} e. NN0 /\\ {X} e. NN0 )")
    c.split(f"( {SD} e. NN0 /\\ {X} e. NN0 )")
    c.app("drvnidcn", ["D e. NN"], f"D = ( {SD} Dcn {X} )")
    C = f"( {SD} Dcn {X} )"
    c.app("dcnlt", [f"{SD} e. NN0", f"{X} e. NN0"], f"{X} < {C}")
    c.add("breqtrrd", [f"{X} < {C}", f"D = {C}"], f"{X} < D")
    Q = f"( {SD} NCPair {X} )"
    c.app("ncpairge1", [f"{SD} e. NN0", f"{X} e. NN0"], f"{SD} <_ {Q}")
    c.app("ncpaircl", [f"{SD} e. NN0", f"{X} e. NN0"], f"{Q} e. NN0")
    c.app("nn0re", [f"{Q} e. NN0"], f"{Q} e. RR")
    c.app("nn0re", [f"{SD} e. NN0"], f"{SD} e. RR")
    c.app("ltp1", [f"{Q} e. RR"], f"{Q} < ( {Q} + 1 )")
    c.app("peano2nn0", [f"{Q} e. NN0"], f"( {Q} + 1 ) e. NN0")
    c.app("nn0re", [f"( {Q} + 1 ) e. NN0"], f"( {Q} + 1 ) e. RR")
    c.add("lelttrd", [f"{SD} e. RR", f"{Q} e. RR", f"( {Q} + 1 ) e. RR",
                      f"{SD} <_ {Q}", f"{Q} < ( {Q} + 1 )"],
          f"{SD} < ( {Q} + 1 )")
    c.app("dcnval", [f"{SD} e. NN0", f"{X} e. NN0"], f"{C} = ( {Q} + 1 )")
    c.trans("D", C, f"( {Q} + 1 )")
    c.add("breqtrrd", [f"{SD} < ( {Q} + 1 )", f"D = ( {Q} + 1 )"],
          f"{SD} < D")
    rhs = f"( {SD} < D /\\ {X} < D )"
    c.conj(rhs)
    return thm("drvnidlt", "The conclusion and the data of a derivation "
               "step ` D ` are less than ` D ` , which allows "
               "course-of-values recursion on codes of derivations.",
               f"|- ( D e. NN -> {rhs} )", P.steps)


def drvnilt():
    P = Pf()
    parts = ["D e. NN", "A e. NN0", "A < D"]
    c = Ctx(P, conjt(parts), parts=parts)
    c.app("nnre", ["D e. NN"], "D e. RR")
    c.app("nn0re", ["A e. NN0"], "A e. RR")
    out = []
    for f, le in (("NC1st", "nc1stle"), ("NC2nd", "nc2ndle")):
        t = f"( {f} ` A )"
        c.app(f.lower() + "cl", ["A e. NN0"], f"{t} e. NN0")
        c.app("nn0re", [f"{t} e. NN0"], f"{t} e. RR")
        c.app(le, ["A e. NN0"], f"{t} <_ A")
        c.add("lelttrd", [f"{t} e. RR", "A e. RR", "D e. RR", f"{t} <_ A",
                          "A < D"], f"{t} < D")
        out.append(f"{t} < D")
    rhs = conjt(out)
    c.conj(rhs)
    return thm("drvnilt", "The components of a nonnegative integer less "
               "than ` D ` are less than ` D ` .  With ~ drvnidlt every "
               "component of nested data of a derivation step is less than "
               "the step.", f"|- ( {conjt(parts)} -> {rhs} )", P.steps)


# A clause produces a step of its kind.

def drvnik(k):
    P = Pf()
    H, hyp, code, data, comps, body = ruleinfo(k)
    c = Ctx(P, H, parts=[H])
    c.splitall(H)
    nn0fact(c, "S")
    nn0fact(c, data)
    DC = f"( DConcn ` {code} )"
    c.app("dcncon", ["S e. NN0", f"{data} e. NN0"], f"{DC} = S")
    rw(c, f"( {DC} Dcn {data} )", {DC: "S"})
    c.eq(code, f"( {DC} Dcn {data} )")
    c.conj(body)
    transport(c, body, [("S", DC)])
    goal = kstmt(k, code)
    rexchain(c, goal, [L for L, _ in comps])
    return thm(
        f"drvnik{k}",
        f"The clause of ~ df-drvn with tag {k} ({WHAT[k]}) produces a "
        f"derivation step of kind {k} in the sense of ~ drvniinv .  Lemma "
        "for ~ drvniinv .", f"|- ( {H} -> {goal} )", P.steps)


# A step of its kind is a derivation.

def drvnir(k):
    P = Pf()
    H, hyp, code, data, comps, body = ruleinfo(k)
    K = kstmt(k)
    c = Ctx(P, f"( D e. NN /\\ {K} )", parts=["D e. NN", K])
    c.app("drvnicl", ["D e. NN"], f"( {SD} e. NN0 /\\ {X} e. NN0 )")
    c.split(f"( {SD} e. NN0 /\\ {X} e. NN0 )")
    ws = [REN[LET[L]] for L, _ in comps]
    sig = {"S": SD}
    sig.update({L: REN[LET[L]] for L in LET})

    def fin(cc, b):
        cc.splitall(b)
        Hs = subs(H, sig.items())
        cs = subs(code, sig.items())
        cc.appc(f"drvn{RN[k]}", Hs, f"{cs} e. Drvn")
        cc.add("eqeltrd", [f"D = {cs}", f"{cs} e. Drvn"], "D e. Drvn")
        return "D e. Drvn"
    openrex(c, K, ws, fin)
    return thm(
        f"drvnir{k}",
        f"A derivation step of kind {k} ({WHAT[k]}) is a code of a "
        f"derivation, by ~ drvn{RN[k]} .", f"|- ( {c.s} -> D e. Drvn )",
        P.steps)


# Inversion.

PSIL = {"S": "c", "D": "i", "E": "j", "G": "k", "H": "l", "A": "f",
        "B": "r", "U": "z"}


def psipart(k, R="R"):
    """Clause ` k ` with premises in ` Drvn ` and conclusion in ` R ` ,
    closed with unrestricted quantifiers."""
    H, hyp, code, data, comps, body = ruleinfo(k)
    t = f"( {subs(H, PSIL.items())} -> {subs(code, PSIL.items())} e. {R} )"
    vs = ["S"] + [L for L, _ in comps]
    for L in reversed(vs):
        t = f"A. {PSIL[L]} {t}"
    return t, [PSIL[L] for L in vs]


def psi(R="R"):
    return conjt([conjt([psipart(k, R)[0] for k in g]) for g in GROUPS])


def drvniind():
    P = Pf()
    RD = "( R i^i Drvn )"
    PS = psi()
    c0 = Ctx(P, PS, parts=[PS])
    c0.splitall(PS)

    def leaf(cc, text):
        code = text[:-len(f" e. {RD}")]
        d = pclass(code.split(), 0)[1][4]
        k = int(txt(d).split()[1])
        for z in ("d", "e"):
            if cc.has(f"{z} e. {RD}"):
                cc.app("elinel2", [f"{z} e. {RD}"], f"{z} e. Drvn")
        cur, vs = psipart(k)
        ren = {PSIL[L]: LOW[L] for L in PSIL}
        for v in vs:
            n = parse(cur)
            assert n[0] == "al" and n[2] == v
            new, e = eqhyp(P, txt(n[3]), v, ren[v])
            cc.app("spvv", [cur], new, hyps=[e])
            cur = new
        cc.mp(cur)
        Hl = subs(ruleinfo(k)[0], LOW.items())
        cc.appc(f"drvn{RN[k]}", Hl, f"{code} e. Drvn")
        cc.add("elind", [f"{code} e. R", f"{code} e. Drvn"], text)
    intro(c0, phi(RD), leaf)
    b = P.s("drvnind2", [], f"|- ( {phi(RD)} -> Drvn C_ R )")
    c0.add("syl", [phi(RD), b], "Drvn C_ R")
    return thm(
        "drvniind",
        "Inversion principle for coded derivations:  if every step built "
        "by a clause of ~ df-drvn from codes of derivations is in ` R ` , "
        "then every code of a derivation is in ` R ` .  Unlike ~ drvnind2 "
        "the premises need not be in ` R ` .",
        f"|- ( {PS} -> Drvn C_ R )", P.steps)


def drvniab():
    P = Pf()
    W = DISJ("w")
    new, e = eqhyp(P, W, "w", "D")
    rhs = f"( D e. {{ w | {W} }} <-> {new} )"
    P.s("elabg", [e], f"|- ( D e. V -> {rhs} )")
    return thm("drvniab", "Membership in the class of derivation steps "
               "of one of the eight kinds.  Lemma for ~ drvniinv .",
               f"|- ( D e. V -> {rhs} )", P.steps)


def drvniinv():
    P = Pf()
    W = DISJ("w")
    RA = f"{{ w | {W} }}"
    names = []
    for k in range(8):
        H, hyp, code, *_ = ruleinfo(k)
        Hl = subs(H, PSIL.items())
        cl = subs(code, PSIL.items())
        Kc = kstmt(k, cl)
        a = P.s(f"drvnik{k}", [], f"|- ( {Hl} -> {Kc} )")
        gi = next(i for i, g in enumerate(GROUPS) if k in g)
        g = GROUPS[gi]
        G = orall([kstmt(j, cl) for j in g])
        ref = (["3mix1", "3mix2", "3mix3"] if len(g) == 3
               else ["orc", "olc"])[g.index(k)]
        b = P.s(ref, [], f"|- ( {Kc} -> {G} )")
        Dc = DISJ(cl)
        b2 = P.s(["3mix1", "3mix2", "3mix3"][gi], [], f"|- ( {G} -> {Dc} )")
        s1 = P.s("syl", [a, b], f"|- ( {Hl} -> {G} )")
        s2 = P.s("syl", [s1, b2], f"|- ( {Hl} -> {Dc} )")
        o = P.s("ovex", [], f"|- {cl} e. _V")
        ab = P.s("drvniab", [], f"|- ( {cl} e. _V -> ( {cl} e. {RA} <-> "
                 f"{Dc} ) )")
        e = P.s("ax-mp", [o, ab], f"|- ( {cl} e. {RA} <-> {Dc} )")
        t = f"( {Hl} -> {cl} e. {RA} )"
        cur = P.s("sylibr", [s2, e], f"|- {t}")
        for v in reversed(psipart(k)[1]):
            t = f"A. {v} {t}"
            cur = P.s("ax-gen", [cur], f"|- {t}")
        names.append((cur, t))
    gs = []
    for g in GROUPS:
        ts = [names[k][1] for k in g]
        gs.append((P.s("3pm3.2i" if len(g) == 3 else "pm3.2i",
                       [names[k][0] for k in g], f"|- {conjt(ts)}"),
                   conjt(ts)))
    PS = psi(RA)
    pa = P.s("3pm3.2i", [x[0] for x in gs], f"|- {PS}")
    ind = P.s("drvniind", [], f"|- ( {PS} -> Drvn C_ {RA} )")
    ss = P.s("ax-mp", [pa, ind], f"|- Drvn C_ {RA}")
    c = Ctx(P, "D e. Drvn", parts=["D e. Drvn"])
    c.add("sseli", [ss], f"D e. {RA}")
    ab = P.s("drvniab", [], f"|- ( D e. Drvn -> ( D e. {RA} <-> "
             f"{DISJ()} ) )")
    c.add("mpbid", [f"D e. {RA}", ab], DISJ())
    return thm(
        "drvniinv",
        "Inversion of coded derivations:  every code of a derivation is "
        "built by one of the eight clauses of ~ df-drvn from codes of "
        "derivations.  The disjuncts are the kinds 0 (identity) to 7 (cut); "
        "the conclusion of ` D ` is ` ( DConcn `` D ) ` .  The converse is "
        "~ drvnieq .", f"|- ( D e. Drvn -> {DISJ()} )", P.steps)


def caseor(c, d, g, leafs):
    """Proves ` ( d -> g ) ` in ` c ` for a disjunction of the ` Kk ` ."""
    n = parse(d)
    rhs = f"( {d} -> {g} )"
    if c.has(rhs):
        return rhs
    if n[0] in ("\\/", "or3"):
        ps = [txt(x) for x in n[2:]]
        for p in ps:
            caseor(c, p, g, leafs)
        c.add("jaod" if n[0] == "\\/" else "3jaod",
              [f"( {p} -> {g} )" for p in ps], rhs)
        return rhs
    raise KeyError(d)


def drvnieq():
    P = Pf()
    a = P.s("drvniinv", [], f"|- ( D e. Drvn -> {DISJ()} )")
    b = P.s("drvnnn", [], "|- ( D e. Drvn -> D e. NN )")
    rhs = f"( D e. NN /\\ {DISJ()} )"
    f = P.s("jca", [b, a], f"|- ( D e. Drvn -> {rhs} )")
    c = Ctx(P, "D e. NN", parts=["D e. NN"])
    for k in range(8):
        K = kstmt(k)
        r = P.s(f"drvnir{k}", [], f"|- ( ( D e. NN /\\ {K} ) -> D e. Drvn )")
        c.add("ex", [r], f"( {K} -> D e. Drvn )")
    caseor(c, DISJ(), "D e. Drvn", None)
    g = P.s("imp", [c.get(f"( {DISJ()} -> D e. Drvn )")],
            f"|- ( {rhs} -> D e. Drvn )")
    P.s("impbii", [f, g], f"|- ( D e. Drvn <-> {rhs} )")
    return thm(
        "drvnieq",
        "A positive integer is a code of a derivation exactly when it is a "
        "derivation step of one of the eight kinds of ~ drvniinv :  "
        "~ drvniinv and ~ drvnir0 to ~ drvnir7 .",
        f"|- ( D e. Drvn <-> {rhs} )", P.steps)


# Computed forms.

def drvnic(k):
    P = Pf()
    H, hyp, code, data, comps, body = ruleinfo(k)
    K = kstmt(k)
    C = cstmt(k)
    n = len(comps)
    v = vals(k)
    Y = ys(n)
    c = Ctx(P, "D e. NN", parts=["D e. NN"])
    c.app("drvnicl", ["D e. NN"], f"( {SD} e. NN0 /\\ {X} e. NN0 )")
    c.split(f"( {SD} e. NN0 /\\ {X} e. NN0 )")
    c.app("drvnidcn", ["D e. NN"], f"D = ( {SD} Dcn {X} )")
    for i in range(1, n + 1):
        c.app("nc2ndcl", [f"{Y[i - 1]} e. NN0"], f"{Y[i]} e. NN0")
    for i in range(1, n):
        c.app("nc1stcl", [f"{Y[i]} e. NN0"], f"{v[i - 1]} e. NN0")
    ws = [REN[LET[L]] for L, _ in comps]
    TTg = txt(pclass(code.split(), 0)[1][4])
    # Forward.
    cf = c.sub(K)

    def fwd(cc, b):
        cc.splitall(b)
        sig = {L: REN[LET[L]] for L in LET}
        TT = subs(TTg, sig.items())
        cc.trans(f"( {SD} Dcn {X} )", "D", f"( {SD} Dcn {TT} )")
        nn0fact(cc, TT)
        H11 = (f"( ( {SD} e. NN0 /\\ {X} e. NN0 ) /\\ ( {SD} e. NN0 /\\ "
               f"{TT} e. NN0 ) )")
        bi = (f"( ( {SD} Dcn {X} ) = ( {SD} Dcn {TT} ) <-> ( {SD} = {SD} "
              f"/\\ {X} = {TT} ) )")
        cc.appc("dcn11", H11, bi)
        cc.add("mpbid", [f"( {SD} Dcn {X} ) = ( {SD} Dcn {TT} )", bi],
               f"( {SD} = {SD} /\\ {X} = {TT} )")
        cc.split(f"( {SD} = {SD} /\\ {X} = {TT} )")
        Yc, T = X, TT
        while True:
            nd = pclass(T.split(), 0)[1]
            A, B = txt(nd[2]), txt(nd[4])
            nn0fact(cc, A)
            nn0fact(cc, B)
            for f, r, val in (("NC1st", "nc1stpair", A),
                              ("NC2nd", "nc2ndpair", B)):
                cc.add("fveq2d", [f"{Yc} = {T}"],
                       f"( {f} ` {Yc} ) = ( {f} ` {T} )")
                cc.app(r, [f"{A} e. NN0", f"{B} e. NN0"],
                       f"( {f} ` {T} ) = {val}")
                cc.trans(f"( {f} ` {Yc} )", f"( {f} ` {T} )", val)
            Yc, T = f"( NC2nd ` {Yc} )", B
            if not T.startswith("( ") or "NCPair" not in T.split()[2:3]:
                break
        letters = {LET[L]: REN[LET[L]] for L, _ in comps}
        Cw = cstmt_w(k, letters)
        cc.conj(Cw)
        pairs = [(REN[LET[L]], v[i]) for i, (L, _) in enumerate(comps)]
        return transport(cc, Cw, pairs)
    openrex(cf, K, ws, fwd)
    f1 = c.ded(cf, C)
    # Backward.
    cb = c.sub(C, split=True)
    if k == 1:
        TT = TTg
        cb.eq("1", f"( NC1st ` {X} )")
        cb.eq("0", f"( NC2nd ` {X} )")
        cb.add("oveq12d", [f"1 = ( NC1st ` {X} )", f"0 = ( NC2nd ` {X} )"],
               f"{TT} = ( ( NC1st ` {X} ) NCPair ( NC2nd ` {X} ) )")
    else:
        terms = [None] * (n + 1)
        terms[n] = Y[n]
        for i in range(n - 1, 0, -1):
            t = f"( {v[i - 1]} NCPair {terms[i + 1]} )"
            terms[i] = t
            mid = f"( {v[i - 1]} NCPair {Y[i + 1]} )"
            if terms[i + 1] != Y[i + 1]:
                cb.add("oveq2d", [f"{terms[i + 1]} = {Y[i + 1]}"],
                       f"{t} = {mid}")
            cb.app("ncpair1st2nd", [f"{Y[i]} e. NN0"], f"{mid} = {Y[i]}")
            if t != mid:
                cb.trans(t, mid, Y[i])
        TT = f"( {k} NCPair {terms[1]} )"
        cb.eq(f"{k}", f"( NC1st ` {X} )")
        if terms[1] != Y[1]:
            ht = f"{terms[1]} = {Y[1]}"
        else:
            ht = f"{Y[1]} = {Y[1]}"
            cb.add("eqidd", [], ht)
        cb.add("oveq12d", [f"{k} = ( NC1st ` {X} )", ht],
               f"{TT} = ( ( NC1st ` {X} ) NCPair {Y[1]} )")
    Y1 = f"( NC2nd ` {X} )"
    cb.app("ncpair1st2nd", [f"{X} e. NN0"],
           f"( ( NC1st ` {X} ) NCPair {Y1} ) = {X}")
    cb.trans(TT, f"( ( NC1st ` {X} ) NCPair {Y1} )", X)
    cb.eq(X, TT)
    cb.add("oveq2d", [f"{X} = {TT}"],
           f"( {SD} Dcn {X} ) = ( {SD} Dcn {TT} )")
    cb.trans("D", f"( {SD} Dcn {X} )", f"( {SD} Dcn {TT} )")
    rexchain(cb, K, v)
    f2 = c.ded(cb, K)
    c.add("impbid", [f1, f2], f"( {K} <-> {C} )")
    return thm(
        f"drvnic{k}",
        f"Computed form of a derivation step of kind {k} ({WHAT[k]}):  the "
        "witnesses are the accessor values of the data "
        "` ( NC2nd `` ( D - 1 ) ) ` , by ~ dcn11 , ~ nc1stpair and "
        "~ nc2ndpair .", f"|- ( D e. NN -> ( {K} <-> {C} ) )", P.steps)


def drvnirec():
    P = Pf()
    c = Ctx(P, "D e. NN", parts=["D e. NN"])
    rhs0 = f"( D e. NN /\\ {DISJ()} )"
    e = P.s("drvnieq", [], f"|- ( D e. Drvn <-> {rhs0} )")
    c.add("a1i", [e], f"( D e. Drvn <-> {rhs0} )")
    c.add("ibar", [], f"( {DISJ()} <-> {rhs0} )")
    c.add("bitr4d", [f"( D e. Drvn <-> {rhs0} )",
                     f"( {DISJ()} <-> {rhs0} )"],
          f"( D e. Drvn <-> {DISJ()} )")
    for k in range(8):
        c.app(f"drvnic{k}", ["D e. NN"], f"( {kstmt(k)} <-> {cstmt(k)} )")
    inner = []
    for g in GROUPS:
        a = orall([kstmt(k) for k in g])
        b = orall([cstmt(k) for k in g])
        c.add("3orbi123d" if len(g) == 3 else "orbi12d",
              [f"( {kstmt(k)} <-> {cstmt(k)} )" for k in g],
              f"( {a} <-> {b} )")
        inner.append((a, b))
    DC = disj(cstmt)
    c.add("3orbi123d", [f"( {a} <-> {b} )" for a, b in inner],
          f"( {DISJ()} <-> {DC} )")
    c.add("bitrd", [f"( D e. Drvn <-> {DISJ()} )", f"( {DISJ()} <-> {DC} )"],
          f"( D e. Drvn <-> {DC} )")
    return thm(
        "drvnirec",
        "Recursion equation of the characteristic function of ` Drvn ` :  "
        "a positive integer ` D ` is a code of a derivation exactly when "
        "its tag ` ( NC1st `` ( NC2nd `` ( D - 1 ) ) ) ` and the components "
        "of its data satisfy one of the eight clauses of ~ df-drvn , "
        "where the components that are codes of derivations are less "
        "than ` D ` by ~ drvnidlt and ~ drvnilt .",
        f"|- ( D e. NN -> ( D e. Drvn <-> {DC} ) )", P.steps)


ALL = [drvnicon(), drvnicl(), drvnidcn(), drvnidat(), drvnidlt(), drvnilt()]
ALL += [drvnik(k) for k in range(8)]
ALL += [drvnir(k) for k in range(8)]
ALL += [drvniind(), drvniab(), drvniinv(), drvnieq()]
ALL += [drvnic(k) for k in range(8)]
ALL += [drvnirec()]

import os
if os.environ.get("ONLY"):
    _n = int(os.environ["ONLY"])
    ALL = ALL[:_n]
