"""PA minus ` PAmn ` is decidable:  its characteristic function is
primitive recursive, since it is the union of the equality axioms ~ df-eqthn
(decided by ~ rzndeceqpr ) and finitely many constants.  This module must be
anchored after ~ rzndecex and built on top of agent_gpam.py."""

from agent_gpam import (E, NAMES, GROUPS, TS, US, U6, PDEF, thm, Proof,
                        S)

AUTHOR = "opus"

CH = "if ( x e. {} , 1 , 0 )"


def mpt(v, s):
    return f"( {v} e. NN0 |-> if ( {v} e. {s} , 1 , 0 ) )"


def mptc(v, k):
    return f"( {v} e. NN0 |-> {k} )"


def setthm(label, ks):
    """The characteristic function of a pair or triple of numbers."""
    P = Proof()
    n = len(ks)
    hyp = " /\\ ".join(f"{k} e. NN0" for k in ks)
    H = f"( {hyp} )"
    pr = f"{mptc('x', 'x')} e. PrimRec"
    idp = P.raw("primrecmptid", [], pr)
    cs = []
    for j, k in enumerate(ks):
        s = P.raw("primrecmptconst", [], f"( {k} e. NN0 -> "
                  f"{mptc('x', k)} e. PrimRec )")
        sel = "simpl simpr".split()[j] if n == 2 else f"simp{j + 1}"
        a = P.raw(sel, [], f"( {H} -> {k} e. NN0 )")
        cs.append(P.raw("syl", [a, s], f"( {H} -> {mptc('x', k)} e. PrimRec )"))
    a = P.raw("a1i", [idp], f"( {H} -> {pr} )")
    K2 = f"{{ {ks[0]} , {ks[1]} }}"
    lp = P.raw("lsetpelpair", [], f"( ( {pr} /\\ {mptc('x', ks[0])} e. "
               f"PrimRec /\\ {mptc('x', ks[1])} e. PrimRec ) -> "
               f"{mpt('x', K2)} e. PrimRec )")
    p2 = P.raw("syl3anc", [a, cs[0], cs[1], lp], f"( {H} -> {mpt('x', K2)} "
               "e. PrimRec )")
    concl = f"( {H} -> {mpt('x', '{ ' + ' , '.join(ks) + ' }')} e. PrimRec )"
    if n == 3:
        K1 = f"{{ {ks[2]} }}"
        ls = P.raw("lsetpelsn", [], f"( ( {pr} /\\ {mptc('x', ks[2])} e. "
                   f"PrimRec ) -> {mpt('x', K1)} e. PrimRec )")
        p1 = P.raw("syl2anc", [a, cs[2], ls], f"( {H} -> {mpt('x', K1)} e. "
                   "PrimRec )")
        U = f"( {K2} u. {K1} )"
        lu = P.raw("lsetpelun", [], f"( ( {mpt('x', K2)} e. PrimRec /\\ "
                   f"{mpt('x', K1)} e. PrimRec ) -> {mpt('x', U)} e. PrimRec )")
        u = P.raw("syl2anc", [p2, p1, lu], f"( {H} -> {mpt('x', U)} e. "
                  "PrimRec )")
        K3 = f"{{ {ks[0]} , {ks[1]} , {ks[2]} }}"
        d = P.raw("df-tp", [], f"{K3} = {U}")
        e = P.raw("eleq2i", [d], f"( x e. {K3} <-> x e. {U} )")
        ib = P.raw("ifbi", [], f"( ( x e. {K3} <-> x e. {U} ) -> "
                   f"if ( x e. {K3} , 1 , 0 ) = if ( x e. {U} , 1 , 0 ) )")
        i2 = P.raw("ax-mp", [e, ib], f"if ( x e. {K3} , 1 , 0 ) = "
                   f"if ( x e. {U} , 1 , 0 )")
        i3 = P.raw("a1i", [i2], f"( x e. NN0 -> if ( x e. {K3} , 1 , 0 ) = "
                   f"if ( x e. {U} , 1 , 0 ) )")
        me = P.raw("mpteq2ia", [i3], f"{mpt('x', K3)} = {mpt('x', U)}")
        P.raw("eqeltrid", [me, u], concl)
        what = "three"
    else:
        what = "two"
    return thm(
        label,
        f"The characteristic function of a set of {what} nonnegative "
        "integers is primitive recursive:  ~ lsetpelpair , ~ lsetpelsn and "
        "~ lsetpelun with constant functions.", concl, P.steps,
        dv=[f"$d x {k} $." for k in ks])


def prthm():
    P = Proof()
    ss = P.raw("sformss", [], f"{S(0)} C_ NN0")
    nn = []
    for i, e in enumerate(E):
        sf = P.raw(f"pamn{NAMES[i]}sf", [], f"{e} e. {S(0)}")
        nn.append(P.raw("sselii", [ss, sf], f"{e} e. NN0"))
    gs = []
    for g in range(6):
        k = 3 * g
        if g == 5:
            t = P.raw("pamndecpr2", [], f"( ( {E[k]} e. NN0 /\\ {E[k + 1]} e. "
                      f"NN0 ) -> {mpt('p', TS[g])} e. PrimRec )")
            gs.append(P.raw("mp2an", nn[k:k + 2] + [t],
                            f"{mpt('p', TS[g])} e. PrimRec"))
        else:
            t = P.raw("pamndectp", [], f"( ( {E[k]} e. NN0 /\\ {E[k + 1]} e. "
                      f"NN0 /\\ {E[k + 2]} e. NN0 ) -> {mpt('p', TS[g])} e. "
                      "PrimRec )")
            gs.append(P.raw("mp3an", nn[k:k + 3] + [t],
                            f"{mpt('p', TS[g])} e. PrimRec"))
    cur = gs[0]
    for g in range(1, 6):
        lu = P.raw("lsetpelun", [], f"( ( {mpt('p', US[g - 1])} e. PrimRec "
                   f"/\\ {mpt('p', TS[g])} e. PrimRec ) -> {mpt('p', US[g])} "
                   "e. PrimRec )")
        cur = P.raw("mp2an", [cur, gs[g], lu], f"{mpt('p', US[g])} e. PrimRec")
    eq = P.raw("rzndeceqpr", [], f"{mpt('p', 'EQn')} e. PrimRec")
    U = f"( EQn u. {U6} )"
    lu = P.raw("lsetpelun", [], f"( ( {mpt('p', 'EQn')} e. PrimRec /\\ "
               f"{mpt('p', U6)} e. PrimRec ) -> {mpt('p', U)} e. PrimRec )")
    u = P.raw("mp2an", [eq, cur, lu], f"{mpt('p', U)} e. PrimRec")
    d = P.raw("df-pamn", [], PDEF)
    e = P.raw("eleq2i", [d], f"( p e. PAmn <-> p e. {U} )")
    ib = P.raw("ifbi", [], f"( ( p e. PAmn <-> p e. {U} ) -> if ( p e. PAmn "
               f", 1 , 0 ) = if ( p e. {U} , 1 , 0 ) )")
    i2 = P.raw("ax-mp", [e, ib], f"if ( p e. PAmn , 1 , 0 ) = "
               f"if ( p e. {U} , 1 , 0 )")
    i3 = P.raw("a1i", [i2], f"( p e. NN0 -> if ( p e. PAmn , 1 , 0 ) = "
               f"if ( p e. {U} , 1 , 0 ) )")
    me = P.raw("mpteq2ia", [i3], f"{mpt('p', 'PAmn')} = {mpt('p', U)}")
    concl = f"{mpt('p', 'PAmn')} e. PrimRec"
    P.raw("eqeltri", [me, u], concl)
    return thm(
        "pamndecpr",
        "The characteristic function of PA minus ~ df-pamn is primitive "
        "recursive:  the equality axioms are decided by ~ rzndeceqpr , and "
        "the other axioms form a finite set of constants.", concl, P.steps)


def exthm():
    P = Proof()
    bx = "if ( x e. PAmn , 1 , 0 )"
    bp = "if ( p e. PAmn , 1 , 0 )"
    M = f"( x e. NN0 |-> {bx} )"
    Mp = f"( p e. NN0 |-> {bp} )"
    e = P.raw("eleq1", [], "( x = p -> ( x e. PAmn <-> p e. PAmn ) )")
    cb = P.raw("ifbid", [e], f"( x = p -> {bx} = {bp} )")
    me = P.raw("cbvmptv", [cb], f"{M} = {Mp}")
    mp = P.raw("eqeltri", [me, P.raw("pamndecpr", [], f"{Mp} e. PrimRec")],
               f"{M} e. PrimRec")
    g = P.raw("eqid", [], f"{M} = {M}")
    o = P.raw("1ex", [], "1 e. _V")
    z = P.raw("c0ex", [], "0 e. _V")
    ix = P.raw("ifex", [o, z], f"{bp} e. _V")
    fv = P.raw("fvmpt", [cb, g, ix], f"( p e. NN0 -> ( {M} ` p ) = {bp} )")
    body = f"A. p e. NN0 ( {M} ` p ) = {bp}"
    rg = P.raw("rgen", [fv], body)
    Xe = f"t = {M}"
    s = P.raw("fveq1", [], f"( {Xe} -> ( t ` p ) = ( {M} ` p ) )")
    s = P.raw("eqeq1d", [s], f"( {Xe} -> ( ( t ` p ) = {bp} <-> "
              f"( {M} ` p ) = {bp} ) )")
    ph = f"A. p e. NN0 ( t ` p ) = {bp}"
    s = P.raw("ralbidv", [s], f"( {Xe} -> ( {ph} <-> {body} ) )")
    r = P.raw("rspcev", [s], f"( ( {M} e. PrimRec /\\ {body} ) -> "
              f"E. t e. PrimRec {ph} )")
    concl = f"E. t e. PrimRec {ph}"
    P.raw("mp2an", [mp, rg, r], concl)
    return thm(
        "pamndecex",
        "PA minus ~ df-pamn is decidable:  some primitive recursive "
        "function is ` 1 ` exactly at its members, namely ~ pamndecpr .",
        concl, P.steps, dv=["$d p t x $."])


ALL = [
    setthm("pamndectp", ["K", "L", "M"]),
    setthm("pamndecpr2", ["K", "L"]),
    prthm(),
    exthm(),
]
