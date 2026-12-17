"""Derived rules of the sequent calculus ` LKn ` and of provability
` |-n ` :  implication ` ->n ` , inversion of the rules, modus ponens, the
logical axioms of a Hilbert system and the deduction theorem."""
from agent_glk import Pf, Ctx, sub, parse, txt, weq, pclass

AUTHOR = "opus"
LIBRARY = "the Foundation library for Lean"
MOD = "Foundation.FirstOrder.LK.Basic"

S0 = "( SForm ` 0 )"
SN = "( SForm ` N )"
F = f"( ~P {S0} i^i Fin )"
BOUND = ["p", "q", "s", "u"]
CLASSES = ["A", "B", "C", "N", "S", "T", "V"]
PRV = "E. s e. ( ~P t i^i Fin ) ( ( FNeg \" s ) u. { p } ) e. LKn"


def dvs(theorem):
    """Distinct variable lines for the bound variables used."""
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


def cnode(x):
    """Parses a class expression."""
    t = x.split()
    j, n = pclass(t, 0)
    assert j == len(t), x
    return n


def has(c, rhs):
    try:
        c.get(rhs)
        return True
    except KeyError:
        return False


def conj(parts):
    return parts[0] if len(parts) == 1 else \
        "( " + " /\\ ".join(parts) + " )"


def mp(c, ref, parts, prems, concl):
    """Applies a rule ` ( parts -> ( prems -> concl ) ) ` in context."""
    pr = conj(prems)
    c.app(ref, parts, f"( {pr} -> {concl} )")
    if len(prems) > 1:
        c.add("jca", prems, pr)
    return c.add("mpd", [pr, f"( {pr} -> {concl} )"], concl)


def top0(c):
    if not has(c, f"T.n e. {S0}"):
        a = c.P.s("sformtop", [], f"|- ( 0 e. NN0 -> T.n e. {S0} )")
        b = c.P.s("0nn0", [], "|- 0 e. NN0")
        d = c.P.s("ax-mp", [b, a], f"|- T.n e. {S0}")
        c.add("a1i", [d], f"T.n e. {S0}")


def bot0(c):
    if not has(c, f"F.n e. {S0}"):
        a = c.P.s("sformbot", [], f"|- ( 0 e. NN0 -> F.n e. {S0} )")
        b = c.P.s("0nn0", [], "|- 0 e. NN0")
        d = c.P.s("ax-mp", [b, a], f"|- F.n e. {S0}")
        c.add("a1i", [d], f"F.n e. {S0}")


def ins0(c, e):
    """Proves ` e e. ( SForm ` 0 ) ` for a formula built from atoms."""
    rhs = f"{e} e. {S0}"
    if has(c, rhs):
        return rhs
    n = cnode(e)
    if e == "T.n":
        top0(c)
    elif e == "F.n":
        bot0(c)
    elif n[0] == "bin" and n[2] == "`" and txt(n[3]) == "FNeg":
        a = txt(n[4])
        ins0(c, a)
        c.app("sfnegcl", [f"{a} e. {S0}"], rhs)
    elif n[0] == "ov":
        a, op, b = txt(n[2]), txt(n[3]), txt(n[4])
        ins0(c, a)
        ins0(c, b)
        if op == "->n":
            c.app("lkndimcl", [f"{a} e. {S0}", f"{b} e. {S0}"], rhs)
        else:
            nn0(c, a)
            nn0(c, b)
            c.cl("0nn0", "0 e. NN0")
            lab = {"\\/n": "sformor", "/\\n": "sforman"}[op]
            both = f"( {a} e. {S0} /\\ {b} e. {S0} )"
            bi = f"( {rhs} <-> {both} )"
            c.app(lab, ["0 e. NN0", f"{a} e. NN0", f"{b} e. NN0"], bi)
            c.add("jca", [f"{a} e. {S0}", f"{b} e. {S0}"], both)
            c.add("mpbird", [both, bi], rhs)
    else:
        c.get(rhs)
    return rhs


def nn0(c, e):
    rhs = f"{e} e. NN0"
    if has(c, rhs):
        return rhs
    ins0(c, e)
    c.cl("sformss", f"{S0} C_ NN0")
    c.add("sseldd", [f"{S0} C_ NN0", f"{e} e. {S0}"], rhs)
    return rhs


def subs0(c, x):
    """Proves ` x C_ ( SForm ` 0 ) ` ."""
    rhs = f"{x} C_ {S0}"
    if has(c, rhs):
        return rhs
    n = cnode(x)
    if x == "(/)":
        c.cl("0ss", rhs)
    elif n[0] == "sn":
        c.add("snssd", [ins0(c, txt(n[2]))], rhs)
    elif n[0] == "pr":
        c.add("prssd", [ins0(c, txt(n[2])), ins0(c, txt(n[3]))], rhs)
    elif n[0] == "bin" and n[2] == "u.":
        c.add("unssd", [subs0(c, txt(n[3])), subs0(c, txt(n[4]))], rhs)
    else:
        c.get(rhs)
    return rhs


def fin(c, x):
    rhs = f"{x} e. Fin"
    if has(c, rhs):
        return rhs
    n = cnode(x)
    if x == "(/)":
        c.cl("0fi", rhs)
    elif n[0] == "sn":
        c.cl("snfi", rhs)
    elif n[0] == "pr":
        c.cl("prfi", rhs)
    elif n[0] == "bin" and n[2] == "u.":
        c.app("unfi", [fin(c, txt(n[3])), fin(c, txt(n[4]))], rhs)
    else:
        c.get(rhs)
    return rhs


def inf(c, x):
    """Proves that ` x ` is a sequent."""
    rhs = f"{x} e. {F}"
    if has(c, rhs):
        return rhs
    subs0(c, x)
    fin(c, x)
    c.fpw(x, S0)
    return rhs


def contains(c, n, e):
    if n[0] == "sn":
        return txt(n[2]) == e
    if n[0] == "pr":
        return e in (txt(n[2]), txt(n[3]))
    if n[0] == "bin" and n[2] == "u.":
        return contains(c, n[3], e) or contains(c, n[4], e)
    return has(c, f"{e} e. {txt(n)}")


def memb(c, e, x):
    """Proves ` e e. x ` ."""
    rhs = f"{e} e. {x}"
    if has(c, rhs):
        return rhs
    n = cnode(x)
    if n[0] == "sn":
        c.app("snidg", [ins0(c, e)], rhs)
    elif n[0] == "pr":
        lab = "prid1g" if txt(n[2]) == e else "prid2g"
        c.app(lab, [ins0(c, e)], rhs)
    else:
        assert n[0] == "bin" and n[2] == "u.", x
        if contains(c, n[3], e):
            c.app("elun1", [memb(c, e, txt(n[3]))], rhs)
        else:
            c.app("elun2", [memb(c, e, txt(n[4]))], rhs)
    return rhs


def hasatom(n, a):
    if txt(n) == a:
        return True
    if n[0] == "bin" and n[2] == "u.":
        return hasatom(n[3], a) or hasatom(n[4], a)
    return False


def subatom(c, a, x):
    """Proves ` a C_ x ` for a union component ` a ` of ` x ` ."""
    rhs = f"{a} C_ {x}"
    if has(c, rhs):
        return rhs
    n = cnode(x)
    if x == a:
        c.cl("ssid", rhs)
        return rhs
    l, r = txt(n[3]), txt(n[4])
    if hasatom(n[3], a):
        c.cl("ssun1", f"{l} C_ {x}")
        c.add("sstrd", [subatom(c, a, l), f"{l} C_ {x}"], rhs)
    else:
        c.cl("ssun2", f"{r} C_ {x}")
        c.add("sstrd", [subatom(c, a, r), f"{r} C_ {x}"], rhs)
    return rhs


def subset(c, y, x):
    """Proves ` y C_ x ` ."""
    rhs = f"{y} C_ {x}"
    if has(c, rhs):
        return rhs
    n = cnode(y)
    if y == x:
        c.cl("ssid", rhs)
    elif y == "(/)":
        c.cl("0ss", rhs)
    elif n[0] == "sn":
        c.add("snssd", [memb(c, txt(n[2]), x)], rhs)
    elif n[0] == "pr":
        c.add("prssd", [memb(c, txt(n[2]), x), memb(c, txt(n[3]), x)],
              rhs)
    elif n[0] == "bin" and n[2] == "u." and not hasatom(cnode(x), y):
        c.add("unssd", [subset(c, txt(n[3]), x),
                        subset(c, txt(n[4]), x)], rhs)
    else:
        subatom(c, y, x)
    return rhs


def weaken(c, y, x):
    """From ` y e. LKn ` , proves ` x e. LKn ` ."""
    rhs = f"{x} e. LKn"
    if has(c, rhs):
        return rhs
    c.app("lknwk", [f"{y} e. LKn", inf(c, x), subset(c, y, x)], rhs)
    return rhs


def setstr(L):
    if len(L) == 1:
        return f"{{ {L[0]} }}"
    if len(L) == 2:
        return f"{{ {L[0]} , {L[1]} }}"
    return f"( {setstr(L[:-1])} u. {{ {L[-1]} }} )"


def negbase(e):
    n = cnode(e)
    if n[0] == "bin" and n[2] == "`" and txt(n[3]) == "FNeg":
        return txt(n[4])
    return None


def derive(c, L):
    """Proves that the sequent of the formulas ` L ` is derivable."""
    L = list(dict.fromkeys(L))
    X = setstr(L)
    if has(c, f"{X} e. LKn"):
        return X
    for e in L:
        b = negbase(e)
        if b is not None and b in L:
            y = f"{{ {b} , {e} }}"
            c.app("lknid", [ins0(c, b)], f"{y} e. LKn")
            weaken(c, y, X)
            return X
    if "T.n" in L:
        c.cl("lkntop", "{ T.n } e. LKn")
        weaken(c, "{ T.n }", X)
        return X
    for op in ("\\/n", "/\\n"):
        for e in L:
            n = cnode(e)
            if n[0] != "ov" or txt(n[3]) != op:
                continue
            p, q = txt(n[2]), txt(n[4])
            R = [x for x in L if x != e]
            rs = setstr(R) if R else "(/)"
            out = f"( {rs} u. {{ {e} }} )"
            parts = [inf(c, rs), ins0(c, p), ins0(c, q)]
            if op == "\\/n":
                y = derive(c, R + [p, q])
                prem = f"( {rs} u. {{ {p} , {q} }} )"
                weaken(c, y, prem)
                mp(c, "lknor", parts, [f"{prem} e. LKn"], f"{out} e. LKn")
            else:
                prems = []
                for z in (p, q):
                    y = derive(c, R + [z])
                    prem = f"( {rs} u. {{ {z} }} )"
                    weaken(c, y, prem)
                    prems.append(f"{prem} e. LKn")
                mp(c, "lknan", parts, prems, f"{out} e. LKn")
            weaken(c, out, X)
            return X
    raise ValueError(f"cannot derive {X}")


def eqid(c, e):
    return c.add("eqidd", [], f"{e} = {e}")


def chain(c, a, b, e1, cc, e2):
    """From ` a = b ` and ` b = cc ` , proves ` a = cc ` ."""
    if a == b:
        return cc, e2
    if b == cc:
        return b, e1
    return cc, c.add("eqtrd", [e1, e2], f"{a} = {cc}")


def pushneg(c, x):
    """For a normal formula ` x ` , proves ` ( FNeg ` x ) = y ` with ` y `
    normal.  Returns ` y ` and the fact."""
    nx = f"( FNeg ` {x} )"
    n = cnode(x)
    if x == "T.n":
        c.cl("fnegtop", f"{nx} = F.n")
        return "F.n", f"{nx} = F.n"
    if x == "F.n":
        c.cl("fnegbot", f"{nx} = T.n")
        return "T.n", f"{nx} = T.n"
    b = negbase(x)
    if b is not None:
        c.app("sfnegneg", [ins0(c, b)], f"{nx} = {b}")
        return b, f"{nx} = {b}"
    if n[0] == "ov":
        p, op, q = txt(n[2]), txt(n[3]), txt(n[4])
        dual = {"\\/n": "/\\n", "/\\n": "\\/n"}[op]
        lab = {"\\/n": "fnegor", "/\\n": "fnegan"}[op]
        mid = f"( ( FNeg ` {p} ) {dual} ( FNeg ` {q} ) )"
        c.app(lab, [nn0(c, p), nn0(c, q)], f"{nx} = {mid}")
        p2, ep = pushneg(c, p)
        q2, eq = pushneg(c, q)
        out = f"( {p2} {dual} {q2} )"
        if out == mid:
            return out, f"{nx} = {mid}"
        e = c.add("oveq12d", [ep, eq], f"{mid} = {out}")
        c.add("eqtrd", [f"{nx} = {mid}", f"{mid} = {out}"], f"{nx} = {out}")
        return out, f"{nx} = {out}"
    eqid(c, nx)
    return nx, f"{nx} = {nx}"


def norm(c, x):
    """Proves ` x = y ` with ` y ` in negation normal form without
    ` ->n ` .  Returns ` y ` and the fact."""
    n = cnode(x)
    if n[0] == "ov":
        a, op, b = txt(n[2]), txt(n[3]), txt(n[4])
        a2, ea = norm(c, a)
        b2, eb = norm(c, b)
        y = f"( {a2} {op} {b2} )"
        e0 = f"{x} = {y}"
        if y == x:
            eqid(c, x)
        else:
            c.add("oveq12d", [ea, eb], e0)
        if op != "->n":
            return y, e0
        v = f"( ( FNeg ` {a2} ) \\/n {b2} )"
        c.app("lkndimval", [nn0(c, a2), nn0(c, b2)], f"{y} = {v}")
        na, en = pushneg(c, a2)
        w = f"( {na} \\/n {b2} )"
        if w != v:
            c.add("oveq1d", [en], f"{v} = {w}")
        else:
            eqid(c, v)
        c.add("eqtrd", [e0, f"{y} = {v}"], f"{x} = {v}")
        if w != v:
            c.add("eqtrd", [f"{x} = {v}", f"{v} = {w}"], f"{x} = {w}")
        return w, f"{x} = {w}"
    b = negbase(x)
    if b is not None:
        b2, eb = norm(c, b)
        mid = f"( FNeg ` {b2} )"
        if b2 != b:
            c.add("fveq2d", [eb], f"{x} = {mid}")
        else:
            eqid(c, x)
        y, ey = pushneg(c, b2)
        if y == mid:
            return y, f"{x} = {mid}"
        c.add("eqtrd", [f"{x} = {mid}", ey], f"{x} = {y}")
        return y, f"{x} = {y}"
    eqid(c, x)
    return x, f"{x} = {x}"


# Implication.


def lkndimval():
    P = Pf()
    a = P.s("fveq2", [], "|- ( p = A -> ( FNeg ` p ) = ( FNeg ` A ) )")
    b = P.s("oveq1d", [a], "|- ( p = A -> ( ( FNeg ` p ) \\/n q ) = "
            "( ( FNeg ` A ) \\/n q ) )")
    d = P.s("oveq2", [], "|- ( q = B -> ( ( FNeg ` A ) \\/n q ) = "
            "( ( FNeg ` A ) \\/n B ) )")
    e = P.s("df-imn", [], "|- ->n = ( p e. NN0 , q e. NN0 |-> "
            "( ( FNeg ` p ) \\/n q ) )")
    f = P.s("ovex", [], "|- ( ( FNeg ` A ) \\/n B ) e. _V")
    stmt = ("|- ( ( A e. NN0 /\\ B e. NN0 ) -> ( A ->n B ) = "
            "( ( FNeg ` A ) \\/n B ) )")
    P.s("ovmpo", [b, d, e, f], stmt)
    return thm(
        "lkndimval",
        "The value of implication on codes:  ` ( A ->n B ) ` is the "
        "disjunction of the negation of ` A ` with ` B ` .", stmt, P.steps)


def lkndimcln():
    P = Pf()
    parts = [f"A e. {SN}", f"B e. {SN}"]
    H = conj(parts)
    c = Ctx(P, H, parts=parts)
    c.cl("sformss", f"{SN} C_ NN0")
    for x in "AB":
        c.add("sseldd", [f"{SN} C_ NN0", f"{x} e. {SN}"], f"{x} e. NN0")
    na = "( FNeg ` A )"
    c.app("sfnegdm", [f"A e. {SN}"], "N e. NN0")
    c.app("sfnegcl", [f"A e. {SN}"], f"{na} e. {SN}")
    c.app("sfnegnn0", [f"A e. {SN}"], f"{na} e. NN0")
    v = f"( {na} \\/n B )"
    c.app("lkndimval", ["A e. NN0", "B e. NN0"], f"( A ->n B ) = {v}")
    both = f"( {na} e. {SN} /\\ B e. {SN} )"
    bi = f"( {v} e. {SN} <-> {both} )"
    c.app("sformor", ["N e. NN0", f"{na} e. NN0", "B e. NN0"], bi)
    c.add("jca", [f"{na} e. {SN}", f"B e. {SN}"], both)
    c.add("mpbird", [both, bi], f"{v} e. {SN}")
    c.add("eqeltrd", [f"( A ->n B ) = {v}", f"{v} e. {SN}"],
          f"( A ->n B ) e. {SN}")
    return thm(
        "lkndimcln",
        "The implication of two formulas of a level is a formula of that "
        "level.", f"|- ( {H} -> ( A ->n B ) e. {SN} )", P.steps)


def lkndimcl():
    P = Pf()
    stmt = f"|- ( ( A e. {S0} /\\ B e. {S0} ) -> ( A ->n B ) e. {S0} )"
    P.s("lkndimcln", [], stmt)
    return thm(
        "lkndimcl",
        "The implication of two formulas is a formula.  Level zero case "
        "of ~ lkndimcln .", stmt, P.steps)


def lkndimneg():
    P = Pf()
    parts = [f"A e. {SN}", f"B e. {SN}"]
    H = conj(parts)
    c = Ctx(P, H, parts=parts)
    c.cl("sformss", f"{SN} C_ NN0")
    for x in "AB":
        c.add("sseldd", [f"{SN} C_ NN0", f"{x} e. {SN}"], f"{x} e. NN0")
    na, nb = "( FNeg ` A )", "( FNeg ` B )"
    c.app("sfnegnn0", [f"A e. {SN}"], f"{na} e. NN0")
    v = f"( {na} \\/n B )"
    c.app("lkndimval", ["A e. NN0", "B e. NN0"], f"( A ->n B ) = {v}")
    l = "( FNeg ` ( A ->n B ) )"
    c.add("fveq2d", [f"( A ->n B ) = {v}"], f"{l} = ( FNeg ` {v} )")
    m = f"( ( FNeg ` {na} ) /\\n {nb} )"
    c.app("fnegor", [f"{na} e. NN0", "B e. NN0"], f"( FNeg ` {v} ) = {m}")
    c.app("sfnegneg", [f"A e. {SN}"], f"( FNeg ` {na} ) = A")
    r = f"( A /\\n {nb} )"
    c.add("oveq1d", [f"( FNeg ` {na} ) = A"], f"{m} = {r}")
    c.add("eqtrd", [f"{l} = ( FNeg ` {v} )", f"( FNeg ` {v} ) = {m}"],
          f"{l} = {m}")
    c.add("eqtrd", [f"{l} = {m}", f"{m} = {r}"], f"{l} = {r}")
    return thm(
        "lkndimneg",
        "The negation of an implication is the conjunction of its "
        "antecedent with the negation of its consequent.",
        f"|- ( {H} -> {l} = {r} )", P.steps)


# Convenience forms of the rules.


def lkndid():
    P = Pf()
    na = "( FNeg ` A )"
    parts = [f"S e. {F}", "A e. S", f"{na} e. S"]
    H = conj(parts)
    c = Ctx(P, H, parts=parts)
    c.unfpw("S", S0)
    c.add("sseldd", [f"S C_ {S0}", "A e. S"], f"A e. {S0}")
    derive(c, ["A", na])
    weaken(c, f"{{ A , {na} }}", "S")
    return thm(
        "lkndid",
        "A sequent that contains a formula and its negation is derivable:  "
        "the identity rule ~ lknid with weakening.",
        f"|- ( {H} -> S e. LKn )", P.steps)


def lkndtop():
    P = Pf()
    parts = [f"S e. {F}", "T.n e. S"]
    H = conj(parts)
    c = Ctx(P, H, parts=parts)
    c.cl("lkntop", "{ T.n } e. LKn")
    weaken(c, "{ T.n }", "S")
    return thm(
        "lkndtop",
        "A sequent that contains the true formula is derivable:  "
        "~ lkntop with weakening.",
        f"|- ( {H} -> S e. LKn )", P.steps)


def lkndwk():
    P = Pf()
    parts = [f"S e. {F}", f"A e. {S0}"]
    H = conj(parts)
    pr = "S e. LKn"
    c = Ctx(P, f"( {H} /\\ {pr} )", parts=[H, pr])
    c.split(H)
    c.unfpw("S", S0)
    out = "( S u. { A } )"
    weaken(c, "S", out)
    P.s("ex", [c.get(f"{out} e. LKn")],
        f"|- ( {H} -> ( {pr} -> {out} e. LKn ) )")
    return thm(
        "lkndwk",
        "Weakening by one formula:  adding a formula to a derivable "
        "sequent gives a derivable sequent.",
        f"|- ( {H} -> ( {pr} -> {out} e. LKn ) )", P.steps)


def inv(label, text, op, keep):
    """Inversion of the rule for ` op ` , keeping the components ` keep ` ."""
    P = Pf()
    parts = [f"S e. {F}", f"A e. {S0}", f"B e. {S0}"]
    H = conj(parts)
    f = f"( A {op} B )"
    pr = f"( S u. {{ {f} }} ) e. LKn"
    c = Ctx(P, f"( {H} /\\ {pr} )", parts=[H, pr])
    c.split(H)
    c.unfpw("S", S0)
    ins0(c, f)
    dual = {"\\/n": "/\\n", "/\\n": "\\/n"}[op]
    lab = {"\\/n": "fnegor", "/\\n": "fnegan"}[op]
    nf = f"( FNeg ` {f} )"
    m = f"( ( FNeg ` A ) {dual} ( FNeg ` B ) )"
    c.app(lab, [nn0(c, "A"), nn0(c, "B")], f"{nf} = {m}")
    T = setstr(keep)
    y = derive(c, keep + [m])
    z = f"( {T} u. {{ {m} }} )"
    weaken(c, y, z)
    c.add("sneqd", [f"{nf} = {m}"], f"{{ {nf} }} = {{ {m} }}")
    z0 = f"( {T} u. {{ {nf} }} )"
    c.add("uneq2d", [f"{{ {nf} }} = {{ {m} }}"], f"{z0} = {z}")
    c.add("eqeltrd", [f"{z0} = {z}", f"{z} e. LKn"], f"{z0} e. LKn")
    out = f"( S u. {T} )"
    mp(c, "lkncut", [f"S e. {F}", inf(c, T), f"{f} e. {S0}"],
       [pr, f"{z0} e. LKn"], f"{out} e. LKn")
    stmt = f"|- ( {H} -> ( {pr} -> {out} e. LKn ) )"
    P.s("ex", [c.get(f"{out} e. LKn")], stmt)
    return thm(label, text, stmt, P.steps)


def lkndbot():
    P = Pf()
    H = f"S e. {F}"
    pr = "( S u. { F.n } ) e. LKn"
    c = Ctx(P, f"( {H} /\\ {pr} )", parts=[H, pr])
    bot0(c)
    c.cl("lkntop", "{ T.n } e. LKn")
    z = "( (/) u. { T.n } )"
    weaken(c, "{ T.n }", z)
    c.cl("fnegbot", "( FNeg ` F.n ) = T.n")
    c.add("sneqd", ["( FNeg ` F.n ) = T.n"], "{ ( FNeg ` F.n ) } = { T.n }")
    z0 = "( (/) u. { ( FNeg ` F.n ) } )"
    c.add("uneq2d", ["{ ( FNeg ` F.n ) } = { T.n }"], f"{z0} = {z}")
    c.add("eqeltrd", [f"{z0} = {z}", f"{z} e. LKn"], f"{z0} e. LKn")
    mp(c, "lkncut", [H, inf(c, "(/)"), f"F.n e. {S0}"],
       [pr, f"{z0} e. LKn"], "( S u. (/) ) e. LKn")
    c.cl("un0", "( S u. (/) ) = S")
    c.add("eqeltrrd", ["( S u. (/) ) = S", "( S u. (/) ) e. LKn"],
          "S e. LKn")
    stmt = f"|- ( {H} -> ( {pr} -> S e. LKn ) )"
    P.s("ex", [c.get("S e. LKn")], stmt)
    return thm(
        "lkndbot",
        "The false formula can be removed from a derivable sequent:  cut "
        "with the derivable sequent ` { T.n } ` , by ~ fnegbot .",
        stmt, P.steps)


def two(label, text, C, how):
    """Two sequents ` ( S u. { A } ) ` and ` ( T u. { C } ) ` give
    ` ( ( S u. T ) u. { B } ) ` ."""
    P = Pf()
    ab = f"( A e. {S0} /\\ B e. {S0} )"
    parts = [f"S e. {F}", f"T e. {F}", ab]
    H = conj(parts)
    prems = ["( S u. { A } ) e. LKn", f"( T u. {{ {C} }} ) e. LKn"]
    PR = conj(prems)
    c = Ctx(P, f"( {H} /\\ {PR} )", parts=[H, PR])
    c.split(H)
    c.split(ab)
    c.split(PR)
    c.unfpw("S", S0)
    c.unfpw("T", S0)
    out = "( ( S u. T ) u. { B } )"
    na = "( FNeg ` A )"
    if how == "mp":
        v = f"( {na} \\/n B )"
        c.app("lkndimval", [nn0(c, "A"), nn0(c, "B")],
              f"( A ->n B ) = {v}")
        c.add("sneqd", [f"( A ->n B ) = {v}"],
              f"{{ ( A ->n B ) }} = {{ {v} }}")
        t1 = f"( T u. {{ {v} }} )"
        c.add("uneq2d", [f"{{ ( A ->n B ) }} = {{ {v} }}"],
              f"( T u. {{ ( A ->n B ) }} ) = {t1}")
        c.add("eqeltrrd", [f"( T u. {{ ( A ->n B ) }} ) = {t1}",
                           prems[1]], f"{t1} e. LKn")
        t2 = f"( T u. {{ {na} , B }} )"
        mp(c, "lkndorinv", [f"T e. {F}", ins0(c, na), f"B e. {S0}"],
           [f"{t1} e. LKn"], f"{t2} e. LKn")
        tb = "( T u. { B } )"
        t3 = f"( {tb} u. {{ {na} }} )"
        weaken(c, t2, t3)
        y = f"( S u. {tb} )"
        mp(c, "lkncut", [f"S e. {F}", inf(c, tb), f"A e. {S0}"],
           [prems[0], f"{t3} e. LKn"], f"{y} e. LKn")
    else:
        y = "( S u. T )"
        mp(c, "lkncut", [f"S e. {F}", f"T e. {F}", f"A e. {S0}"],
           prems, f"{y} e. LKn")
    weaken(c, y, out)
    stmt = f"|- ( {H} -> ( {PR} -> {out} e. LKn ) )"
    P.s("ex", [c.get(f"{out} e. LKn")], stmt)
    return thm(label, text, stmt, P.steps)


# Provability.


def prv(T, A):
    return sub(sub(PRV, "t", T), "p", A)


def relex(P, c, T, A):
    rel = P.s("prvnrel", [], "|- Rel |-n")
    cj = f"( {T} e. _V /\\ {A} e. _V )"
    c.app("brrelex12i", [f"{T} |-n {A}"], cj, hyps=[rel])
    c.split(cj)


def prvbi(c, T, A, V="_V", W="_V"):
    body = prv(T, A)
    bi = f"( {T} |-n {A} <-> {body} )"
    c.app("prvnbr", [f"{T} e. {V}", f"{A} e. {W}"], bi)
    return bi, body


def rexat(c, T, A, val):
    """From ` val e. ( ~P T i^i Fin ) ` and the sequent fact, the
    existential of ~ df-prvn ."""
    body = prv(T, A)
    n = parse(body)
    new, e = weq(c.P, f"s = {val}", n[4], "s", val)
    dom = f"( ~P {T} i^i Fin )"
    r = c.P.s("rspcev", [e],
              f"|- ( ( {val} e. {dom} /\\ {new} ) -> {body} )")
    c.use(r, [f"{val} e. {dom}", new], body)
    return body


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


def prvtwo(label, text, C, lem):
    P = Pf()
    parts = [f"B e. {S0}", "T |-n A", f"T |-n {C}"]
    H = conj(parts)
    c = Ctx(P, H, parts=parts)
    relex(P, c, "T", "A")
    relex(P, c, "T", C)
    c.app("prvnsf", ["T |-n A"], f"A e. {S0}")
    bi1, b0 = prvbi(c, "T", "A")
    c.add("mpbid", ["T |-n A", bi1], b0)
    b1 = sub(b0, "s", "q")
    _, e = weq(P, "s = q", parse(b0)[4], "s", "q")
    cb = P.s("cbvrexvw", [e], f"|- ( {b0} <-> {b1} )")
    c.add("sylib", [b0, cb], b1)
    bi2, b2 = prvbi(c, "T", C)
    c.add("mpbid", [f"T |-n {C}", bi2], b2)
    n2 = parse(b2)
    b2u = sub(b2, "s", "u")
    _, e = weq(P, "s = u", n2[4], "s", "u")
    cb = P.s("cbvrexvw", [e], f"|- ( {b2} <-> {b2u} )")
    c.add("sylib", [b2, cb], b2u)
    dom = "( ~P T i^i Fin )"
    q1 = txt(parse(b1)[4])
    q2 = txt(parse(b2u)[4])
    c1 = c.sub(f"q e. {dom}").sub(q1)
    c2 = c1.sub(f"u e. {dom}").sub(q2)
    c2.unfpw("q", "T")
    c2.unfpw("u", "T")
    ns = negfin(c2, "q", "A")
    nu = negfin(c2, "u", C)
    ab = f"( A e. {S0} /\\ B e. {S0} )"
    c2.add("jca", [f"A e. {S0}", f"B e. {S0}"], ab)
    seq = f"( ( {ns} u. {nu} ) u. {{ B }} )"
    mp(c2, lem, [f"{ns} e. {F}", f"{nu} e. {F}", ab], [q1, q2],
       f"{seq} e. LKn")
    su = "( q u. u )"
    c2.cl("imaundi", f'( FNeg " {su} ) = ( {ns} u. {nu} )')
    seq0 = f'( ( FNeg " {su} ) u. {{ B }} )'
    c2.add("uneq1d", [f'( FNeg " {su} ) = ( {ns} u. {nu} )'],
           f"{seq0} = {seq}")
    c2.add("eqeltrd", [f"{seq0} = {seq}", f"{seq} e. LKn"],
           f"{seq0} e. LKn")
    c2.add("unssd", ["q C_ T", "u C_ T"], f"{su} C_ T")
    c2.app("unfi", ["q e. Fin", "u e. Fin"], f"{su} e. Fin")
    c2.fpw(su, "T")
    body = rexat(c2, "T", "B", su)
    c2.add("elexd", [f"B e. {S0}"], "B e. _V")
    bi, _ = prvbi(c2, "T", "B")
    goal = "T |-n B"
    c2.add("mpbird", [body, bi], goal)
    n = P.s("r19.29a", [c2.get(goal), c1.get(b2u)],
            f"|- ( {c1.s} -> {goal} )")
    c1.facts[goal] = n
    P.s("r19.29a", [c1.get(goal), c.get(b1)], f"|- ( {H} -> {goal} )")
    return thm(label, text, f"|- ( {H} -> {goal} )", P.steps)


# Logical axioms.


def lkndax(label, text, atoms, E):
    P = Pf()
    parts = [f"{x} e. {S0}" for x in atoms]
    H = conj(parts)
    c = Ctx(P, H, parts=parts)
    y, e = norm(c, E)
    derive(c, [y])
    c.add("sneqd", [e], f"{{ {E} }} = {{ {y} }}")
    c.add("eqeltrd", [f"{{ {E} }} = {{ {y} }}", f"{{ {y} }} e. LKn"],
          f"{{ {E} }} e. LKn")
    return thm(label, text, f"|- ( {H} -> {{ {E} }} e. LKn )", P.steps)


def prvndax(label, text, lem, atoms, E):
    P = Pf()
    ats = [f"{x} e. {S0}" for x in atoms]
    if len(ats) > 2:
        parts = ["T e. V", conj(ats)]
        H = conj(parts)
        c = Ctx(P, H, parts=parts)
        c.app(lem, [parts[1]], f"{{ {E} }} e. LKn")
    else:
        parts = ["T e. V"] + ats
        H = conj(parts)
        c = Ctx(P, H, parts=parts)
        c.app(lem, ats, f"{{ {E} }} e. LKn")
    c.cl("ovex", f"{E} e. _V")
    c.app("prvnsn", ["T e. V", f"{E} e. _V", f"{{ {E} }} e. LKn"],
          f"T |-n {E}")
    return thm(label, text, f"|- ( {H} -> T |-n {E} )", P.steps)


AX1 = "( A ->n ( B ->n A ) )"
AX2 = ("( ( A ->n ( B ->n C ) ) ->n ( ( A ->n B ) ->n "
       "( A ->n C ) ) )")
AX3 = "( ( ( A ->n F.n ) ->n F.n ) ->n A )"
AX4 = "( F.n ->n A )"
AXS = [
    ("1", ["A", "B"], AX1, "the axiom of weakening (K)"),
    ("2", ["A", "B", "C"], AX2, "the distribution axiom (S)"),
    ("3", ["A"], AX3, "double negation elimination"),
    ("4", ["A"], AX4, "ex falso quodlibet"),
]


def axioms():
    out = []
    for k, atoms, E, name in AXS:
        out.append(lkndax(
            f"lkndax{k}",
            f"The singleton sequent of {name} is derivable:  unfold "
            "implication by ~ lkndimval , push negations inward and derive "
            "the result by the rules for disjunction and conjunction from "
            "identity sequents.", atoms, E))
        out.append(prvndax(
            f"prvndax{k}",
            f"Logical axiom of a Hilbert system:  {name} is provable from "
            f"any set of formulas, by ~ lkndax{k} and ~ prvnsn .",
            f"lkndax{k}", atoms, E))
    return out


# Consistency.


def prvndinc():
    P = Pf()
    goal = "T |-n F.n"
    np = "( FNeg ` p )"
    body = f"( T |-n p /\\ T |-n {np} )"
    rhs = f"E. p e. {S0} {body}"
    # From left to right.
    c = Ctx(P, goal, parts=[goal])
    relex(P, c, "T", "F.n")
    bot0(c)
    c.app("prvntop", ["T e. _V"], "T |-n T.n")
    e = P.s("fnegbot", [], "|- ( FNeg ` F.n ) = T.n")
    bb = P.s("breq2i", [e], "|- ( T |-n ( FNeg ` F.n ) <-> T |-n T.n )")
    c.add("sylibr", ["T |-n T.n", bb], "T |-n ( FNeg ` F.n )")
    bf = "( T |-n F.n /\\ T |-n ( FNeg ` F.n ) )"
    c.add("jca", [goal, "T |-n ( FNeg ` F.n )"], bf)
    a = P.s("breq2", [], "|- ( p = F.n -> ( T |-n p <-> T |-n F.n ) )")
    f = P.s("fveq2", [], "|- ( p = F.n -> ( FNeg ` p ) = ( FNeg ` F.n ) )")
    g = P.s("breq2d", [f], f"|- ( p = F.n -> ( T |-n {np} <-> "
            "T |-n ( FNeg ` F.n ) ) )")
    h = P.s("anbi12d", [a, g], f"|- ( p = F.n -> ( {body} <-> {bf} ) )")
    r = P.s("rspcev", [h], f"|- ( ( F.n e. {S0} /\\ {bf} ) -> {rhs} )")
    c.use(r, [f"F.n e. {S0}", bf], rhs)
    i1 = c.get(rhs)
    # From right to left.
    d1 = Ctx(P, f"( p e. {S0} /\\ {body} )", parts=[f"p e. {S0}", body])
    d1.split(body)
    bot0(d1)
    d1.app("prvndcon", [f"F.n e. {S0}", "T |-n p", f"T |-n {np}"], goal)
    i2 = P.s("rexlimiva", [d1.get(goal)], f"|- ( {rhs} -> {goal} )")
    stmt = f"|- ( {goal} <-> {rhs} )"
    P.s("impbii", [i1, i2], stmt)
    return thm(
        "prvndinc",
        "A set of formulas proves the false formula exactly when it proves "
        "some formula and its negation.", stmt, P.steps)


def prvnddedl():
    P = Pf()
    parts = [f"T C_ {S0}", f"A e. {S0}", f"B e. {S0}"]
    H = conj(parts)
    pr = "T |-n ( A ->n B )"
    c = Ctx(P, f"( {H} /\\ {pr} )", parts=[H, pr])
    c.split(H)
    U = "( T u. { A } )"
    relex(P, c, "T", "( A ->n B )")
    c.add("snssd", [f"A e. {S0}"], f"{{ A }} C_ {S0}")
    c.add("unssd", [f"T C_ {S0}", f"{{ A }} C_ {S0}"], f"{U} C_ {S0}")
    c.cl("snex", "{ A } e. _V")
    c.app("unexg", ["T e. _V", "{ A } e. _V"], f"{U} e. _V")
    c.cl("ssun1", f"T C_ {U}")
    c.app("snidg", [f"A e. {S0}"], "A e. { A }")
    c.app("elun2", ["A e. { A }"], f"A e. {U}")
    c.app("prvnax", [f"{U} C_ {S0}", f"{U} e. _V", f"A e. {U}"],
          f"{U} |-n A")
    c.app("prvnss", [f"T C_ {U}", f"{U} e. _V", pr],
          f"{U} |-n ( A ->n B )")
    c.app("prvndmp", [f"B e. {S0}", f"{U} |-n A", f"{U} |-n ( A ->n B )"],
          f"{U} |-n B")
    stmt = f"|- ( {H} -> ( {pr} -> {U} |-n B ) )"
    P.s("ex", [c.get(f"{U} |-n B")], stmt)
    return thm(
        "prvnddedl",
        "Converse of the deduction theorem:  if an implication is provable "
        "from ` T ` , then its consequent is provable from ` T ` with the "
        "antecedent added, by ~ prvndmp .", stmt, P.steps)


def prvnddedr():
    P = Pf()
    U = "( T u. { A } )"
    parts = [f"A e. {S0}", f"{U} |-n B"]
    H = conj(parts)
    c = Ctx(P, H, parts=parts)
    relex(P, c, U, "B")
    c.cl("ssun1", f"T C_ {U}")
    c.app("ssexg", [f"T C_ {U}", f"{U} e. _V"], "T e. _V")
    c.app("prvnsf", [f"{U} |-n B"], f"B e. {S0}")
    bi, b0 = prvbi(c, U, "B")
    c.add("mpbid", [f"{U} |-n B", bi], b0)
    b1 = sub(b0, "s", "q")
    _, e = weq(P, "s = q", parse(b0)[4], "s", "q")
    cb = P.s("cbvrexvw", [e], f"|- ( {b0} <-> {b1} )")
    c.add("sylib", [b0, cb], b1)
    q1 = txt(parse(b1)[4])
    c1 = c.sub(f"q e. ( ~P {U} i^i Fin )").sub(q1)
    c1.unfpw("q", U)
    sq = "( q \\ { A } )"
    c1.cl("uncom", f"{U} = ( {{ A }} u. T )")
    c1.add("sseqtrd", [f"q C_ {U}", f"{U} = ( {{ A }} u. T )"],
           "q C_ ( { A } u. T )")
    ud = P.s("ssundif", [], f"|- ( q C_ ( {{ A }} u. T ) <-> {sq} C_ T )")
    c1.add("sylib", ["q C_ ( { A } u. T )", ud], f"{sq} C_ T")
    c1.app("diffi", ["q e. Fin"], f"{sq} e. Fin")
    c1.fpw(sq, "T")
    nq = '( FNeg " q )'
    nsq = f'( FNeg " {sq} )'
    y = f"( {nq} u. {{ B }} )"
    c1.app("lknsf", [f"{y} e. LKn"], f"{y} C_ {S0}")
    c1.cl("ssun1", f"{nq} C_ {y}")
    c1.add("sstrd", [f"{nq} C_ {y}", f"{y} C_ {S0}"], f"{nq} C_ {S0}")
    c1.cl("difss", f"{sq} C_ q")
    c1.app("imass2", [f"{sq} C_ q"], f"{nsq} C_ {nq}")
    c1.add("sstrd", [f"{nsq} C_ {nq}", f"{nq} C_ {S0}"], f"{nsq} C_ {S0}")
    c1.cl("fnegfn", "FNeg Fn NN0")
    c1.app("fnfun", ["FNeg Fn NN0"], "Fun FNeg")
    c1.app("imafi", ["Fun FNeg", f"{sq} e. Fin"], f"{nsq} e. Fin")
    c1.fpw(nsq, S0)
    sa = f"( {sq} u. {{ A }} )"
    c1.cl("ssun1", "q C_ ( q u. { A } )")
    c1.cl("undif1", f"{sa} = ( q u. {{ A }} )")
    c1.add("sseqtrrd", ["q C_ ( q u. { A } )", f"{sa} = ( q u. {{ A }} )"],
           f"q C_ {sa}")
    c1.app("imass2", [f"q C_ {sa}"], f'{nq} C_ ( FNeg " {sa} )')
    na = "( FNeg ` A )"
    ia = '( FNeg " { A } )'
    c1.cl("imaundi", f'( FNeg " {sa} ) = ( {nsq} u. {ia} )')
    c1.add("sseqtrd", [f'{nq} C_ ( FNeg " {sa} )',
                       f'( FNeg " {sa} ) = ( {nsq} u. {ia} )'],
           f"{nq} C_ ( {nsq} u. {ia} )")
    nn0(c1, "A")
    c1.app("fnsnfv", ["FNeg Fn NN0", "A e. NN0"], f"{{ {na} }} = {ia}")
    w = f"( {nsq} u. {{ {na} }} )"
    c1.add("uneq2d", [f"{{ {na} }} = {ia}"], f"{w} = ( {nsq} u. {ia} )")
    c1.add("sseqtrrd", [f"{nq} C_ ( {nsq} u. {ia} )",
                        f"{w} = ( {nsq} u. {ia} )"], f"{nq} C_ {w}")
    x = f"( {nsq} u. {{ {na} , B }} )"
    c1.add("sstrd", [f"{nq} C_ {w}", subset(c1, w, x)], f"{nq} C_ {x}")
    weaken(c1, y, x)
    v = f"( {na} \\/n B )"
    out = f"( {nsq} u. {{ {v} }} )"
    mp(c1, "lknor", [f"{nsq} e. {F}", ins0(c1, na), f"B e. {S0}"],
       [f"{x} e. LKn"], f"{out} e. LKn")
    c1.app("lkndimval", ["A e. NN0", nn0(c1, "B")], f"( A ->n B ) = {v}")
    c1.add("sneqd", [f"( A ->n B ) = {v}"],
           f"{{ ( A ->n B ) }} = {{ {v} }}")
    o0 = f"( {nsq} u. {{ ( A ->n B ) }} )"
    c1.add("uneq2d", [f"{{ ( A ->n B ) }} = {{ {v} }}"], f"{o0} = {out}")
    c1.add("eqeltrd", [f"{o0} = {out}", f"{out} e. LKn"], f"{o0} e. LKn")
    body = rexat(c1, "T", "( A ->n B )", sq)
    c1.cl("ovex", "( A ->n B ) e. _V")
    bi2, _ = prvbi(c1, "T", "( A ->n B )")
    goal = "T |-n ( A ->n B )"
    c1.add("mpbird", [body, bi2], goal)
    n = P.s("r19.29a", [c1.get(goal), c.get(b1)], f"|- ( {H} -> {goal} )")
    stmt = f"|- ( A e. {S0} -> ( {U} |-n B -> {goal} ) )"
    P.s("ex", [n], stmt)
    return thm(
        "prvnddedr",
        "The deduction theorem:  if ` B ` is provable from ` T ` with the "
        "formula ` A ` added, then ` ( A ->n B ) ` is provable from ` T ` .  "
        "The hypothesis ` A ` is removed from the finite set used, and the "
        "disjunction rule ~ lknor is applied.", stmt, P.steps)


def prvnddedt():
    P = Pf()
    parts = [f"T C_ {S0}", f"A e. {S0}", f"B e. {S0}"]
    H = conj(parts)
    U = "( T u. { A } )"
    l, r = "T |-n ( A ->n B )", f"{U} |-n B"
    c = Ctx(P, H, parts=parts)
    a = c.app("prvnddedl", parts, f"( {l} -> {r} )")
    b = c.app("prvnddedr", [f"A e. {S0}"], f"( {r} -> {l} )")
    stmt = f"|- ( {H} -> ( {l} <-> {r} ) )"
    P.s("impbid", [a, b], stmt)
    return thm(
        "prvnddedt",
        "The deduction theorem for provability, both directions:  "
        "` ( A ->n B ) ` is provable from ` T ` exactly when ` B ` is "
        "provable from ` T ` with ` A ` added, by ~ prvnddedl and "
        "~ prvnddedr .", stmt, P.steps)


ALL = [
    lkndimval(), lkndimcln(), lkndimcl(), lkndimneg(),
    lkndid(), lkndtop(), lkndwk(),
    inv("lkndorinv",
        "Inversion of the disjunction rule:  if a sequent with a "
        "disjunction is derivable, so is the sequent with both disjuncts.  "
        "Cut with the derivable sequent of both disjuncts and the "
        "negation of the disjunction, by ~ fnegor .", "\\/n", ["A", "B"]),
    inv("lkndaninv1",
        "Inversion of the conjunction rule, first conjunct:  cut with "
        "the derivable sequent of ` A ` and the negation of the "
        "conjunction, by ~ fnegan .", "/\\n", ["A"]),
    inv("lkndaninv2",
        "Inversion of the conjunction rule, second conjunct:  cut with "
        "the derivable sequent of ` B ` and the negation of the "
        "conjunction, by ~ fnegan .", "/\\n", ["B"]),
    lkndbot(),
    two("lkndmp",
        "Modus ponens for sequents:  from derivable sequents with ` A ` "
        "and with ` ( A ->n B ) ` , the union of their contexts with ` B ` "
        "is derivable, by inversion ~ lkndorinv and cut.",
        "( A ->n B )", "mp"),
    two("lkndcon",
        "A contradiction for sequents:  from derivable sequents with ` A ` "
        "and with its negation, the union of their contexts with any "
        "formula ` B ` is derivable, by cut and weakening.",
        "( FNeg ` A )", "con"),
    prvtwo("prvndmp",
           "Modus ponens for provability:  if ` A ` and ` ( A ->n B ) ` "
           "are provable from ` T ` , so is ` B ` .  The finite set of "
           "hypotheses used is the union of the two, by ~ lkndmp .  This "
           "is modus ponens for theories as in the file LK/Basic.lean of "
           "the Foundation library for Lean.",
           "( A ->n B )", "lkndmp"),
    prvtwo("prvndcon",
           "A set of formulas that proves a formula and its negation "
           "proves every formula, by ~ lkndcon .",
           "( FNeg ` A )", "lkndcon"),
] + axioms() + [prvndinc(), prvnddedl(), prvnddedr(), prvnddedt()]
