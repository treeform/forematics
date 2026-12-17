"""Ground terms of arithmetic, the terms with neither bound nor free
variables:  an induction principle for them, the independence of their
values in the standard model from the assignments, and the completeness of
Cobham's theory ` R0n ` for ground atomic sentences and their negations."""
from agent_glk import Pf, Ctx, eqhyp, parse, weq, REQ

REQ.setdefault("|-n", "breq12d")

AUTHOR = "opus"
MOD = "Foundation.FirstOrder.Arithmetic.R0.Basic"

S0T = "( STerm ` 0 )"
S0 = "( SForm ` 0 )"
W = "( CCfld |`s NN0 )"
M = "( NN0 ^m NN0 )"
D = f"( ( Base ` {W} ) ^m NN0 )"
Z = "( NN0 X. { 0 } )"
H0 = "( EQn C_ R0n /\\ R0n C_ ( SForm ` 0 ) )"
BOUND = ["a", "b", "f", "x", "y", "z"]
CLASSES = ["A", "B", "C", "F", "G", "S"]

ALL = []


def gr(a):
    """The statement that ` a ` is a ground term."""
    return f"( {a} e. {S0T} /\\ ( TSh ` {a} ) = {a} )"


def val(b, a, f):
    """The value of the term ` a ` in the standard model."""
    return f"( {b} ( ( TValn ` {W} ) ` {a} ) {f} )"


def num(x):
    return f"( Numn ` {x} )"


def dvs(t):
    words = set(t["concl"].split())
    for _, h in t["hyps"]:
        words.update(h.split())
    used = set(words)
    for st in t["steps"]:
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


def thm(label, text, concl, steps):
    t = dict(label=label, lean=None, module=MOD, text=text, hyps=[],
             concl=concl, steps=steps)
    t["dvlines"] = dvs(t)
    ALL.append(t)
    return t


def closeimp(c, sub, ante, cons):
    """Discharges the extra hypothesis ` ante ` of the child ` sub ` ."""
    rhs = f"( {ante} -> {cons} )"
    n = c.P.s("ex", [sub.get(cons)], f"|- ( {c.s} -> {rhs} )")
    c.facts[rhs] = n
    return rhs


def mapfacts(c, b, f):
    """From ` b e. M ` and ` f e. M ` , the same in ` ( Base ` W ) ^m NN0 ` ."""
    e = c.P.s("stdnmap", [], f"|- {M} = {D}")
    for x in (b, f):
        c.add("eleqtrdi", [f"{x} e. {M}", e], f"{x} e. {D}")
    c.add("jca", [f"{b} e. {D}", f"{f} e. {D}"],
          f"( {b} e. {D} /\\ {f} e. {D} )")
    c.cl("ovex", f"{W} e. _V")


# 1. Induction over ground terms.

def rzntgnd():
    P = Pf()
    R = (f"A. x e. S A. y e. S ( ( {gr('x')} /\\ {gr('y')} ) -> ( ( x +n "
         f"y ) e. S /\\ ( x .n y ) e. S ) )")
    H = f"( 0n e. S /\\ 1n e. S /\\ {R} )"
    T = "{ z | ( ( TSh ` z ) = z -> z e. S ) }"
    I = f"( {T} i^i {S0T} )"

    def tb(X):
        return f"( ( TSh ` {X} ) = {X} -> {X} e. S )"

    def eh(X):
        return eqhyp(P, tb("z"), "z", X)[1]

    c0 = Ctx(P, f"( {H} /\\ {gr('A')} )", parts=[H, gr("A")])
    c0.add("simp1d", [H], "0n e. S")
    c0.add("simp2d", [H], "1n e. S")
    c0.add("simp3d", [H], R)
    # Bound variables do not occur at level 0.
    n1 = P.s("nn0nlt0", [], "|- ( a e. NN0 -> -. a < 0 )")
    n2 = P.s("pm2.21d", [n1],
             f"|- ( a e. NN0 -> ( a < 0 -> ( BVar ` a ) e. {T} ) )")
    fb = f"A. a e. NN0 ( a < 0 -> ( BVar ` a ) e. {T} )"
    c0.cl("rgen", fb, [n2])
    # Free variables are moved by the shift.
    ca = Ctx(P, "a e. NN0", parts=["a e. NN0"])
    fv = "( FVar ` a )"
    fv1 = "( FVar ` ( a + 1 ) )"
    ca.app("tshfvar", ["a e. NN0"], f"( TSh ` {fv} ) = {fv1}")
    ca.app("peano2nn0", ["a e. NN0"], "( a + 1 ) e. NN0")
    ca.app("tcfvareq", ["( a + 1 ) e. NN0", "a e. NN0"],
           f"( {fv1} = {fv} <-> ( a + 1 ) = a )")
    ca.app("nn0re", ["a e. NN0"], "a e. RR")
    ca.app("ltp1", ["a e. RR"], "a < ( a + 1 )")
    ca.app("ltne", ["a e. RR", "a < ( a + 1 )"], "( a + 1 ) =/= a")
    ca.add("neneqd", ["( a + 1 ) =/= a"], "-. ( a + 1 ) = a")
    ca.add("mtbird", ["-. ( a + 1 ) = a",
                      f"( {fv1} = {fv} <-> ( a + 1 ) = a )"],
           f"-. {fv1} = {fv}")
    ca.add("eqeq1d", [f"( TSh ` {fv} ) = {fv1}"],
           f"( ( TSh ` {fv} ) = {fv} <-> {fv1} = {fv} )")
    ca.add("mtbird", [f"-. {fv1} = {fv}",
                      f"( ( TSh ` {fv} ) = {fv} <-> {fv1} = {fv} )"],
           f"-. ( TSh ` {fv} ) = {fv}")
    ca.add("pm2.21d", [f"-. ( TSh ` {fv} ) = {fv}"], tb(fv))
    ca.app("tcfvarcl", ["a e. NN0"], f"{fv} e. NN0")
    e = P.s("elabg", [eh(fv)],
            f"|- ( {fv} e. NN0 -> ( {fv} e. {T} <-> {tb(fv)} ) )")
    ca.use(e, [f"{fv} e. NN0"], f"( {fv} e. {T} <-> {tb(fv)} )")
    ca.add("mpbird", [tb(fv), f"( {fv} e. {T} <-> {tb(fv)} )"],
           f"{fv} e. {T}")
    ff = f"A. a e. NN0 {fv} e. {T}"
    c0.cl("rgen", ff, [ca.get(f"{fv} e. {T}")])
    # The constants.
    for k, cl in (("0n", "tczeronn0"), ("1n", "tconenn0")):
        c0.add("a1d", [f"{k} e. S"], tb(k))
        m0 = P.s(cl, [], f"|- {k} e. NN0")
        e = P.s("elabg", [eh(k)],
                f"|- ( {k} e. NN0 -> ( {k} e. {T} <-> {tb(k)} ) )")
        e2 = P.s("ax-mp", [m0, e], f"|- ( {k} e. {T} <-> {tb(k)} )")
        c0.add("sylibr", [tb(k), e2], f"{k} e. {T}")
    # Sums and products.
    ab = "( a e. I /\\ b e. I )".replace("I", I)
    c1 = c0.sub(ab)
    body = (f"( ( {gr('x')} /\\ {gr('y')} ) -> ( ( x +n y ) e. S /\\ "
            f"( x .n y ) e. S ) )")
    mid = (f"( ( {gr('a')} /\\ {gr('y')} ) -> ( ( a +n y ) e. S /\\ "
           f"( a .n y ) e. S ) )")
    fin = (f"( ( {gr('a')} /\\ {gr('b')} ) -> ( ( a +n b ) e. S /\\ "
           f"( a .n b ) e. S ) )")
    h1 = weq(P, "x = a", parse(body), "x", "a")[1]
    h2 = weq(P, "y = b", parse(mid), "y", "b")[1]
    rs = P.s("rspc2v", [h1, h2],
             f"|- ( ( a e. S /\\ b e. S ) -> ( {R} -> {fin} ) )")
    for v in ("a", "b"):
        c1.add("simpld" if v == "a" else "simprd", [ab], f"{v} e. {I}")
        el = P.s("elin", [],
                 f"|- ( {v} e. {I} <-> ( {v} e. {T} /\\ {v} e. {S0T} ) )")
        c1.add("sylib", [f"{v} e. {I}", el],
               f"( {v} e. {T} /\\ {v} e. {S0T} )")
        c1.add("simpld", [f"( {v} e. {T} /\\ {v} e. {S0T} )"],
               f"{v} e. {T}")
        c1.add("simprd", [f"( {v} e. {T} /\\ {v} e. {S0T} )"],
               f"{v} e. {S0T}")
        vx = P.s("vex", [], f"|- {v} e. _V")
        e = P.s("elab", [vx, eh(v)], f"|- ( {v} e. {T} <-> {tb(v)} )")
        c1.add("sylib", [f"{v} e. {T}", e], tb(v))
        c1.app("stermelnn0", [f"{v} e. {S0T}"], f"{v} e. NN0")
        c1.app("stermoptshcl", [f"{v} e. {S0T}"],
               f"( TSh ` {v} ) e. {S0T}")
        c1.app("stermelnn0", [f"( TSh ` {v} ) e. {S0T}"],
               f"( TSh ` {v} ) e. NN0")
    nn = "( a e. NN0 /\\ b e. NN0 )"
    c1.add("jca", ["a e. NN0", "b e. NN0"], nn)
    tn = "( ( TSh ` a ) e. NN0 /\\ ( TSh ` b ) e. NN0 )"
    c1.add("jca", ["( TSh ` a ) e. NN0", "( TSh ` b ) e. NN0"], tn)
    c1.add("jca", [tn, nn], f"( {tn} /\\ {nn} )")
    res = []
    for op, tsh, teq, pick in (("+n", "tshpln", "tcplneq", "simpld"),
                               (".n", "tshmun", "tcmuneq", "simprd")):
        t = f"( a {op} b )"
        hyp = f"( TSh ` {t} ) = {t}"
        c2 = c1.sub(hyp)
        sh = f"( ( TSh ` a ) {op} ( TSh ` b ) )"
        c2.app(tsh, [nn], f"( TSh ` {t} ) = {sh}")
        c2.add("eqtr3d", [f"( TSh ` {t} ) = {sh}", hyp], f"{sh} = {t}")
        fx = "( ( TSh ` a ) = a /\\ ( TSh ` b ) = b )"
        c2.app(teq, [f"( {tn} /\\ {nn} )"], f"( {sh} = {t} <-> {fx} )")
        c2.add("mpbid", [f"{sh} = {t}", f"( {sh} = {t} <-> {fx} )"], fx)
        for v, sp in (("a", "simpld"), ("b", "simprd")):
            c2.add(sp, [fx], f"( TSh ` {v} ) = {v}")
            c2.add("mpd", [f"( TSh ` {v} ) = {v}", tb(v)], f"{v} e. S")
            c2.add("jca", [f"{v} e. {S0T}", f"( TSh ` {v} ) = {v}"],
                   gr(v))
        c2.add("jca", ["a e. S", "b e. S"], "( a e. S /\\ b e. S )")
        c2.add("jca", [gr("a"), gr("b")], f"( {gr('a')} /\\ {gr('b')} )")
        c2.use(rs, ["( a e. S /\\ b e. S )"], f"( {R} -> {fin} )")
        c2.add("mpd", [R, f"( {R} -> {fin} )"], fin)
        both = "( ( a +n b ) e. S /\\ ( a .n b ) e. S )"
        c2.add("mpd", [f"( {gr('a')} /\\ {gr('b')} )", fin], both)
        c2.add(pick, [both], f"{t} e. S")
        closeimp(c1, c2, hyp, f"{t} e. S")
        ov = P.s("ovex", [], f"|- {t} e. _V")
        e = P.s("elab", [ov, eh(t)], f"|- ( {t} e. {T} <-> {tb(t)} )")
        c1.add("sylibr", [tb(t), e], f"{t} e. {T}")
        res.append(f"{t} e. {T}")
    cv = f"( {res[0]} /\\ {res[1]} )"
    c1.add("jca", res, cv)
    fs = f"A. a e. {I} A. b e. {I} {cv}"
    c0.facts[fs] = P.s("ralrimivva", [c1.get(cv)], f"|- ( {c0.s} -> {fs} )")
    # Apply the induction on terms at level 0.
    v1 = f"( {fb} /\\ {ff} )"
    c0.add("jca", [fb, ff], v1)
    v2 = f"( 0n e. {T} /\\ 1n e. {T} )"
    c0.add("jca", [f"0n e. {T}", f"1n e. {T}"], v2)
    big = f"( {v1} /\\ {v2} /\\ {fs} )"
    c0.add("3jca", [v1, v2, fs], big)
    c0.cl("0nn0", "0 e. NN0")
    c0.app("stermind", ["0 e. NN0", big], f"{S0T} C_ {T}")
    c0.add("simpld", [gr("A")], f"A e. {S0T}")
    c0.add("simprd", [gr("A")], "( TSh ` A ) = A")
    c0.add("sseldd", [f"{S0T} C_ {T}", f"A e. {S0T}"], f"A e. {T}")
    e = P.s("elabg", [eh("A")],
            f"|- ( A e. {S0T} -> ( A e. {T} <-> {tb('A')} ) )")
    c0.use(e, [f"A e. {S0T}"], f"( A e. {T} <-> {tb('A')} )")
    c0.add("mpbid", [f"A e. {T}", f"( A e. {T} <-> {tb('A')} )"], tb("A"))
    c0.add("mpd", ["( TSh ` A ) = A", tb("A")], "A e. S")
    return thm(
        "rzntgnd",
        "Induction over ground terms, the terms with no bound and no free "
        "variables:  a class that contains ` 0n ` and ` 1n ` and is closed "
        "under sums and products of ground terms contains every ground "
        "term.  A term at level 0 is ground exactly when the shift ` TSh ` "
        "of free variables fixes it.  This follows from ~ stermind , "
        "because the shift moves every free variable by ~ tshfvar .",
        f"|- ( ( {H} /\\ {gr('A')} ) -> A e. S )", P.steps)


def inducts(P, c0, body, a, rest):
    """Applies ~ rzntgnd in context ` c0 ` to the class ` { z | body } ` .

    ` rest ` proves, in contexts, the cases: it is called as
    ` rest(kind, ctx) ` with kind "0n", "1n" or (op, ctx) for the sums and
    products, and must add the fact for the body at that term."""
    S = "{ z | " + body + " }"

    def tb(X):
        return " ".join(X if w == "z" else w for w in body.split())

    def eh(X):
        return eqhyp(P, body, "z", X)[1]

    for k, cl in (("0n", "tczeronn0"), ("1n", "tconenn0")):
        rest(k, c0)
        m0 = P.s(cl, [], f"|- {k} e. NN0")
        e = P.s("elabg", [eh(k)],
                f"|- ( {k} e. NN0 -> ( {k} e. {S} <-> {tb(k)} ) )")
        e2 = P.s("ax-mp", [m0, e], f"|- ( {k} e. {S} <-> {tb(k)} )")
        c0.add("sylibr", [tb(k), e2], f"{k} e. {S}")
    xy = f"( x e. {S} /\\ y e. {S} )"
    c1 = c0.sub(xy)
    gg = f"( {gr('x')} /\\ {gr('y')} )"
    c2 = c1.sub(gg)
    for v, sp in (("x", "simpld"), ("y", "simprd")):
        c1.add(sp, [xy], f"{v} e. {S}")
        vx = P.s("vex", [], f"|- {v} e. _V")
        e = P.s("elab", [vx, eh(v)], f"|- ( {v} e. {S} <-> {tb(v)} )")
        c1.add("sylib", [f"{v} e. {S}", e], tb(v))
        c2.add(sp, [gg], gr(v))
        c2.add("simpld", [gr(v)], f"{v} e. {S0T}")
        c2.add("simprd", [gr(v)], f"( TSh ` {v} ) = {v}")
        c2.app("stermelnn0", [f"{v} e. {S0T}"], f"{v} e. NN0")
    res = []
    for op in ("+n", ".n"):
        t = f"( x {op} y )"
        rest(op, c2)
        ov = P.s("ovex", [], f"|- {t} e. _V")
        e = P.s("elab", [ov, eh(t)], f"|- ( {t} e. {S} <-> {tb(t)} )")
        c2.add("sylibr", [tb(t), e], f"{t} e. {S}")
        res.append(f"{t} e. {S}")
    cv = f"( {res[0]} /\\ {res[1]} )"
    c2.add("jca", res, cv)
    closeimp(c1, c2, gg, cv)
    R = f"A. x e. {S} A. y e. {S} ( {gg} -> {cv} )"
    c0.facts[R] = P.s("ralrimivva", [c1.get(f"( {gg} -> {cv} )")],
                      f"|- ( {c0.s} -> {R} )")
    H = f"( 0n e. {S} /\\ 1n e. {S} /\\ {R} )"
    c0.add("3jca", [f"0n e. {S}", f"1n e. {S}", R], H)
    c0.add("jca", [H, gr(a)], f"( {H} /\\ {gr(a)} )")
    g = P.s("rzntgnd", [], f"|- ( ( {H} /\\ {gr(a)} ) -> {a} e. {S} )")
    c0.use(g, [f"( {H} /\\ {gr(a)} )"], f"{a} e. {S}")
    c0.add("simpld", [gr(a)], f"{a} e. {S0T}")
    e = P.s("elabg", [eh(a)],
            f"|- ( {a} e. {S0T} -> ( {a} e. {S} <-> {tb(a)} ) )")
    c0.use(e, [f"{a} e. {S0T}"], f"( {a} e. {S} <-> {tb(a)} )")
    c0.add("mpbid", [f"{a} e. {S}", f"( {a} e. {S} <-> {tb(a)} )"], tb(a))
    return tb(a)


# 2. Values of ground terms.

def rzntvalcl():
    P = Pf()
    hb = f"( B e. {M} /\\ F e. {M} )"
    c = Ctx(P, f"( {hb} /\\ A e. {S0T} )", parts=[hb, f"A e. {S0T}"])
    c.add("simpld", [hb], f"B e. {M}")
    c.add("simprd", [hb], f"F e. {M}")
    mapfacts(c, "B", "F")
    c.cl("nn0srg", f"{W} e. SRing")
    bf = f"( B e. {D} /\\ F e. {D} )"
    c.app("tvalncl", [f"{W} e. SRing", bf, f"A e. {S0T}"],
          f"{val('B', 'A', 'F')} e. ( Base ` {W} )")
    e = P.s("stdnbas", [], f"|- NN0 = ( Base ` {W} )")
    c.add("eleqtrrdi", [f"{val('B', 'A', 'F')} e. ( Base ` {W} )", e],
          f"{val('B', 'A', 'F')} e. NN0")
    return thm(
        "rzntvalcl",
        "The value of a term of level 0 in the standard model "
        "` ( CCfld |``s NN0 ) ` is a natural number.",
        f"|- ( ( {hb} /\\ A e. {S0T} ) -> {val('B', 'A', 'F')} e. NN0 )",
        P.steps)


def rzntval():
    P = Pf()
    hb = f"( ( B e. {M} /\\ C e. {M} ) /\\ ( F e. {M} /\\ G e. {M} ) )"
    c0 = Ctx(P, f"( {hb} /\\ {gr('A')} )", parts=[hb, gr("A")])
    hl = f"( B e. {M} /\\ C e. {M} )"
    hr = f"( F e. {M} /\\ G e. {M} )"
    c0.add("simpld", [hb], hl)
    c0.add("simprd", [hb], hr)
    c0.add("simpld", [hl], f"B e. {M}")
    c0.add("simprd", [hl], f"C e. {M}")
    c0.add("simpld", [hr], f"F e. {M}")
    c0.add("simprd", [hr], f"G e. {M}")
    mapfacts(c0, "B", "F")
    mapfacts(c0, "C", "G")
    bf = f"( B e. {D} /\\ F e. {D} )"
    cg = f"( C e. {D} /\\ G e. {D} )"
    body = f"{val('B', 'z', 'F')} = {val('C', 'z', 'G')}"

    def rest(k, c):
        if k in ("0n", "1n"):
            ref, u = (("tvalnzero", f"( 0g ` {W} )") if k == "0n"
                      else ("tvalnone", f"( 1r ` {W} )"))
            c.app(ref, [f"{W} e. _V", bf], f"{val('B', k, 'F')} = {u}")
            c.app(ref, [f"{W} e. _V", cg], f"{val('C', k, 'G')} = {u}")
            c.add("eqtr4d", [f"{val('B', k, 'F')} = {u}",
                             f"{val('C', k, 'G')} = {u}"],
                  f"{val('B', k, 'F')} = {val('C', k, 'G')}")
            return
        op = k
        ref, g = (("tvalnpln", "+g") if op == "+n" else ("tvalnmun", ".r"))
        t = f"( x {op} y )"
        nn = "( x e. NN0 /\\ y e. NN0 )"
        c.add("jca", ["x e. NN0", "y e. NN0"], nn)
        sides = []
        for b, f, hh in (("B", "F", bf), ("C", "G", cg)):
            rhs = (f"( {val(b, 'x', f)} ( {g} ` {W} ) "
                   f"{val(b, 'y', f)} )")
            c.app(ref, [f"{W} e. _V", hh, nn], f"{val(b, t, f)} = {rhs}")
            sides.append(rhs)
        c.add("oveq12d", [f"{val('B', 'x', 'F')} = {val('C', 'x', 'G')}",
                          f"{val('B', 'y', 'F')} = {val('C', 'y', 'G')}"],
              f"{sides[0]} = {sides[1]}")
        c.add("3eqtr4d", [f"{sides[0]} = {sides[1]}",
                          f"{val('B', t, 'F')} = {sides[0]}",
                          f"{val('C', t, 'G')} = {sides[1]}"],
              f"{val('B', t, 'F')} = {val('C', t, 'G')}")

    inducts(P, c0, body, "A", rest)
    return thm(
        "rzntval",
        "The value of a ground term in the standard model "
        "` ( CCfld |``s NN0 ) ` does not depend on the assignments of "
        "the bound and of the free variables.",
        f"|- ( ( {hb} /\\ {gr('A')} ) -> {val('B', 'A', 'F')} = "
        f"{val('C', 'A', 'G')} )", P.steps)



# 3. R0 proves the values of ground terms.

def h0(c, t="R0n"):
    """The fact that ` t ` contains the equality axioms and is a theory."""
    if t == "R0n":
        c.cl("eqthnssrzn", "EQn C_ R0n")
        c.cl("rznss", f"R0n C_ {S0}")
        return c.add("jca", ["EQn C_ R0n", f"R0n C_ {S0}"], H0)
    return None


def rzntnum():
    P = Pf()
    hb = f"( B e. {M} /\\ F e. {M} )"
    c0 = Ctx(P, f"( {hb} /\\ {gr('A')} )", parts=[hb, gr("A")])
    c0.add("simpld", [hb], f"B e. {M}")
    c0.add("simprd", [hb], f"F e. {M}")
    mapfacts(c0, "B", "F")
    bf = f"( B e. {D} /\\ F e. {D} )"
    h0(c0)
    c0.cl("0nn0", "0 e. NN0")

    def nv(x):
        return num(val("B", x, "F"))

    body = f"R0n |-n ( z =n {nv('z')} )"

    def rest(k, c):
        if k in ("0n", "1n"):
            ref, u, st, n, nm = (
                ("tvalnzero", f"( 0g ` {W} )", "stdn0", "0", "numn0")
                if k == "0n" else
                ("tvalnone", f"( 1r ` {W} )", "stdn1", "1", "numn1"))
            v = val("B", k, "F")
            c.app(ref, [f"{W} e. _V", bf], f"{v} = {u}")
            e = P.s(st, [], f"|- {n} = {u}")
            c.add("eqtr4di", [f"{v} = {u}", e], f"{v} = {n}")
            c.add("fveq2d", [f"{v} = {n}"], f"{num(v)} = {num(n)}")
            e = P.s(nm, [], f"|- {num(n)} = {k}")
            c.add("eqtrdi", [f"{num(v)} = {num(n)}", e], f"{num(v)} = {k}")
            c.add("oveq2d", [f"{num(v)} = {k}"],
                  f"( {k} =n {num(v)} ) = ( {k} =n {k} )")
            c.app("stermzero" if k == "0n" else "stermone", ["0 e. NN0"],
                  f"{k} e. {S0T}")
            c.app("eqthnprefl", [H0, f"{k} e. {S0T}"],
                  f"R0n |-n ( {k} =n {k} )")
            c.add("breqtrrd", [f"R0n |-n ( {k} =n {k} )",
                               f"( {k} =n {num(v)} ) = ( {k} =n {k} )"],
                  f"R0n |-n ( {k} =n {num(v)} )")
            return
        op = k
        (ref, g, st, ar, pe, rz, tcl, ncl) = (
            ("tvalnpln", "+g", "stdnadd", "+", "eqthnpadd", "rznpadd",
             "stermplncl", "nn0addcl") if op == "+n" else
            ("tvalnmun", ".r", "stdnmul", "x.", "eqthnpmul", "rznpmul",
             "stermmuncl", "nn0mulcl"))
        t = f"( x {op} y )"
        vx, vy = val("B", "x", "F"), val("B", "y", "F")
        nx, ny = num(vx), num(vy)
        for v, w in (("x", vx), ("y", vy)):
            c.app("rzntvalcl", [hb, f"{v} e. {S0T}"], f"{w} e. NN0")
            c.app("numnsterm", [f"{w} e. NN0", "0 e. NN0"],
                  f"{num(w)} e. {S0T}")
        s = f"( {vx} {ar} {vy} )"
        c.app(ncl, [f"{vx} e. NN0", f"{vy} e. NN0"], f"{s} e. NN0")
        c.app("numnsterm", [f"{s} e. NN0", "0 e. NN0"], f"{num(s)} e. {S0T}")
        c.app(tcl, [f"x e. {S0T}", f"y e. {S0T}"], f"{t} e. {S0T}")
        nn = f"( {nx} {op} {ny} )"
        c.app(tcl, [f"{nx} e. {S0T}", f"{ny} e. {S0T}"], f"{nn} e. {S0T}")
        ax = f"( x e. {S0T} /\\ {nx} e. {S0T} )"
        ay = f"( y e. {S0T} /\\ {ny} e. {S0T} )"
        c.add("jca", [f"x e. {S0T}", f"{nx} e. {S0T}"], ax)
        c.add("jca", [f"y e. {S0T}", f"{ny} e. {S0T}"], ay)
        c.add("jca", [ax, ay], f"( {ax} /\\ {ay} )")
        px, py = f"R0n |-n ( x =n {nx} )", f"R0n |-n ( y =n {ny} )"
        p1 = f"R0n |-n ( {t} =n {nn} )"
        c.app(pe, [H0, f"( {ax} /\\ {ay} )"],
              f"( ( {px} /\\ {py} ) -> {p1} )")
        c.add("jca", [px, py], f"( {px} /\\ {py} )")
        c.add("mpd", [f"( {px} /\\ {py} )", f"( ( {px} /\\ {py} ) -> {p1} )"],
              p1)
        p2 = f"R0n |-n ( {nn} =n {num(s)} )"
        c.app(rz, [f"{vx} e. NN0", f"{vy} e. NN0"], p2)
        p3 = f"R0n |-n ( {t} =n {num(s)} )"
        m3 = f"( {t} e. {S0T} /\\ {nn} e. {S0T} /\\ {num(s)} e. {S0T} )"
        c.add("3jca", [f"{t} e. {S0T}", f"{nn} e. {S0T}",
                       f"{num(s)} e. {S0T}"], m3)
        c.app("eqthnptr", [H0, m3], f"( ( {p1} /\\ {p2} ) -> {p3} )")
        c.add("jca", [p1, p2], f"( {p1} /\\ {p2} )")
        c.add("mpd", [f"( {p1} /\\ {p2} )", f"( ( {p1} /\\ {p2} ) -> {p3} )"],
              p3)
        nn0 = "( x e. NN0 /\\ y e. NN0 )"
        c.add("jca", ["x e. NN0", "y e. NN0"], nn0)
        vt = val("B", t, "F")
        rhs = f"( {vx} ( {g} ` {W} ) {vy} )"
        c.app(ref, [f"{W} e. _V", bf, nn0], f"{vt} = {rhs}")
        e0 = P.s(st, [], f"|- {ar} = ( {g} ` {W} )")
        e = P.s("oveqi", [e0], f"|- {s} = {rhs}")
        c.add("eqtr4di", [f"{vt} = {rhs}", e], f"{vt} = {s}")
        c.add("fveq2d", [f"{vt} = {s}"], f"{num(vt)} = {num(s)}")
        c.add("oveq2d", [f"{num(vt)} = {num(s)}"],
              f"( {t} =n {num(vt)} ) = ( {t} =n {num(s)} )")
        c.add("breqtrrd", [p3, f"( {t} =n {num(vt)} ) = ( {t} =n {num(s)} )"],
              f"R0n |-n ( {t} =n {num(vt)} )")

    inducts(P, c0, body, "A", rest)
    return thm(
        "rzntnum",
        "Cobham's theory ` R0n ` proves that a ground term is equal to the "
        "numeral of its value in the standard model:  by induction over "
        "ground terms with ~ rzntgnd , using ~ rznpadd and ~ rznpmul for "
        "sums and products.",
        f"|- ( ( {hb} /\\ {gr('A')} ) -> R0n |-n ( A =n "
        f"{num(val('B', 'A', 'F'))} ) )", P.steps)


# 4. Ground atomic sentences.

def rzntasg():
    P = Pf()
    a = P.s("0nn0", [], "|- 0 e. NN0")
    b = P.s("fconst6", [a], f"|- {Z} : NN0 --> NN0")
    n = P.s("nn0ex", [], "|- NN0 e. _V")
    e = P.s("elmapg", [], f"|- ( ( NN0 e. _V /\\ NN0 e. _V ) -> ( {Z} e. "
            f"{M} <-> {Z} : NN0 --> NN0 ) )")
    e2 = P.s("mp2an", [n, n, e], f"|- ( {Z} e. {M} <-> {Z} : NN0 --> NN0 )")
    P.s("mpbir", [b, e2], f"|- {Z} e. {M}")
    return thm(
        "rzntasg",
        "The constant sequence zero is an assignment of the standard "
        "model.",
        f"|- {Z} e. {M}", P.steps)


def rzntsat(kind):
    P = Pf()
    hb = f"( B e. {M} /\\ F e. {M} )"
    gg = f"( {gr('A')} /\\ {gr('C')} )"
    c0 = Ctx(P, f"( {hb} /\\ {gg} )", parts=[hb, gg])
    c0.add("simpld", [hb], f"B e. {M}")
    c0.add("simprd", [hb], f"F e. {M}")
    mapfacts(c0, "B", "F")
    for v, sp in (("A", "simpld"), ("C", "simprd")):
        c0.add(sp, [gg], gr(v))
        c0.add("simpld", [gr(v)], f"{v} e. {S0T}")
        c0.app("stermelnn0", [f"{v} e. {S0T}"], f"{v} e. NN0")
    c0.cl("0nn0", "0 e. NN0")
    rel, fc, sf, sb = (("=", "=n", "sformeq", "satneqb") if kind == "eq"
                       else (f"( lt ` {W} )", "<n", "sformlt", "satnltb"))
    X = f"( A {fc} C )"
    tt = f"( A e. {S0T} /\\ C e. {S0T} )"
    c0.add("jca", [f"A e. {S0T}", f"C e. {S0T}"], tt)
    c0.app(sf, ["0 e. NN0", "A e. NN0", "C e. NN0"],
           f"( {X} e. {S0} <-> {tt} )")
    c0.add("mpbird", [tt, f"( {X} e. {S0} <-> {tt} )"], f"{X} e. {S0}")
    sat = f"B ( ( Satn ` {W} ) ` {X} ) f"
    al = f"A. f e. {D} {sat}"
    c0.app("satnimodn0", [f"{W} e. _V", f"{X} e. {S0}", f"B e. {D}"],
           f"( {W} |=n {X} <-> {al} )")
    c1 = c0.sub(f"f e. {D}")
    e = P.s("stdnmap", [], f"|- {M} = {D}")
    c1.add("eleqtrrdi", [f"f e. {D}", e], f"f e. {M}")
    pf = f"{val('B', 'A', 'f')} {rel} {val('B', 'C', 'f')}"
    pF = f"{val('B', 'A', 'F')} {rel} {val('B', 'C', 'F')}"
    bd = f"( B e. {D} /\\ f e. {D} )"
    c1.add("jca", [f"B e. {D}", f"f e. {D}"], bd)
    c1.app(sb, [f"{W} e. _V", "A e. NN0", "C e. NN0"],
           f"( {sat} <-> ( {bd} /\\ {pf} ) )")
    c1.add("biantrurd", [bd], f"( {pf} <-> ( {bd} /\\ {pf} ) )")
    c1.add("bitr4d", [f"( {sat} <-> ( {bd} /\\ {pf} ) )",
                      f"( {pf} <-> ( {bd} /\\ {pf} ) )"],
           f"( {sat} <-> {pf} )")
    bb = f"( B e. {M} /\\ B e. {M} )"
    ff = f"( f e. {M} /\\ F e. {M} )"
    c1.add("jca", [f"B e. {M}", f"B e. {M}"], bb)
    c1.add("jca", [f"f e. {M}", f"F e. {M}"], ff)
    c1.add("jca", [bb, ff], f"( {bb} /\\ {ff} )")
    for v in ("A", "C"):
        c1.app("rzntval", [f"( {bb} /\\ {ff} )", gr(v)],
               f"{val('B', v, 'f')} = {val('B', v, 'F')}")
    c1.add("eqeq12d" if kind == "eq" else "breq12d",
           [f"{val('B', 'A', 'f')} = {val('B', 'A', 'F')}",
            f"{val('B', 'C', 'f')} = {val('B', 'C', 'F')}"],
           f"( {pf} <-> {pF} )")
    c1.add("bitrd", [f"( {sat} <-> {pf} )", f"( {pf} <-> {pF} )"],
           f"( {sat} <-> {pF} )")
    alF = f"A. f e. {D} {pF}"
    r = f"( {al} <-> {alF} )"
    c0.facts[r] = P.s("ralbidva", [c1.get(f"( {sat} <-> {pF} )")],
                      f"|- ( {c0.s} -> {r} )")
    c0.app("ne0i", [f"F e. {D}"], f"{D} =/= (/)")
    c0.app("r19.3rzv", [f"{D} =/= (/)"], f"( {pF} <-> {alF} )")
    c0.add("bitrd", [f"( {W} |=n {X} <-> {al} )", r],
           f"( {W} |=n {X} <-> {alF} )")
    c0.add("bitr4d", [f"( {W} |=n {X} <-> {alF} )", f"( {pF} <-> {alF} )"],
           f"( {W} |=n {X} <-> {pF} )")
    goal = pF
    if kind == "lt":
        vA, vC = val("B", "A", "F"), val("B", "C", "F")
        for v, w in (("A", vA), ("C", vC)):
            c0.app("rzntvalcl", [hb, f"{v} e. {S0T}"], f"{w} e. NN0")
        goal = f"{vA} < {vC}"
        c0.app("stdnlt", [f"{vA} e. NN0", f"{vC} e. NN0"],
               f"( {pF} <-> {goal} )")
        c0.add("bitrd", [f"( {W} |=n {X} <-> {pF} )", f"( {pF} <-> {goal} )"],
               f"( {W} |=n {X} <-> {goal} )")
    name = "rzntsateq" if kind == "eq" else "rzntsatlt"
    what = "an equation" if kind == "eq" else "an inequality ` A <n C `"
    return thm(
        name,
        f"The standard model satisfies {what} between ground terms exactly "
        "when it holds between their values at any one pair of "
        "assignments, by ~ rzntval .",
        f"|- ( ( {hb} /\\ {gg} ) -> ( {W} |=n {X} <-> {goal} ) )",
        P.steps)


def rzntexth():
    P = Pf()
    T = "( R0n u. { A } )"
    c = Ctx(P, f"A e. {S0}", parts=[f"A e. {S0}"])
    a = P.s("eqthnssrzn", [], "|- EQn C_ R0n")
    b = P.s("ssun1", [], f"|- R0n C_ {T}")
    c.cl("sstri", f"EQn C_ {T}", [a, b])
    c.cl("rznss", f"R0n C_ {S0}")
    c.add("snssd", [f"A e. {S0}"], f"{{ A }} C_ {S0}")
    c.add("unssd", [f"R0n C_ {S0}", f"{{ A }} C_ {S0}"], f"{T} C_ {S0}")
    h = f"( EQn C_ {T} /\\ {T} C_ {S0} )"
    c.add("jca", [f"EQn C_ {T}", f"{T} C_ {S0}"], h)
    a = P.s("rznex", [], "|- R0n e. _V")
    b = P.s("snex", [], "|- { A } e. _V")
    e = P.s("unexg", [], f"|- ( ( R0n e. _V /\\ {{ A }} e. _V ) -> {T} e. _V )")
    c.cl("mp2an", f"{T} e. _V", [a, b, e])
    c.app("snidg", [f"A e. {S0}"], "A e. { A }")
    c.app("elun2", ["A e. { A }"], f"A e. {T}")
    c.app("prvnax", [f"{T} C_ {S0}", f"{T} e. _V", f"A e. {T}"],
          f"{T} |-n A")
    c.add("jca", [h, f"{T} |-n A"], f"( {h} /\\ {T} |-n A )")
    return thm(
        "rzntexth",
        "Adding a sentence to ` R0n ` gives a theory that contains the "
        "equality axioms and proves that sentence.",
        f"|- ( A e. {S0} -> ( {h} /\\ {T} |-n A ) )", P.steps)


def rzntextp():
    P = Pf()
    T = "( R0n u. { A } )"
    c = Ctx(P, "R0n |-n B", parts=["R0n |-n B"])
    c.cl("ssun1", f"R0n C_ {T}")
    a = P.s("rznex", [], "|- R0n e. _V")
    b = P.s("snex", [], "|- { A } e. _V")
    e = P.s("unexg", [], f"|- ( ( R0n e. _V /\\ {{ A }} e. _V ) -> {T} e. _V )")
    c.cl("mp2an", f"{T} e. _V", [a, b, e])
    c.app("prvnss", [f"R0n C_ {T}", f"{T} e. _V", "R0n |-n B"],
          f"{T} |-n B")
    return thm(
        "rzntextp",
        "A theorem of ` R0n ` is a theorem of every extension of ` R0n ` by "
        "one sentence.",
        f"|- ( R0n |-n B -> {T} |-n B )", P.steps)


def comp(kind, neg):
    """Completeness of ` R0n ` for one kind of ground atomic sentence."""
    P = Pf()
    gg = f"( {gr('A')} /\\ {gr('C')} )"
    fc = "=n" if kind == "eq" else "<n"
    X = f"( A {fc} C )"
    sat = f"{W} |=n {X}"
    hs = f"-. {sat}" if neg else sat
    c = Ctx(P, f"( {gg} /\\ {hs} )", parts=[gg, hs])
    c.cl("rzntasg", f"{Z} e. {M}")
    hz = f"( {Z} e. {M} /\\ {Z} e. {M} )"
    c.add("jca", [f"{Z} e. {M}", f"{Z} e. {M}"], hz)
    h0(c)
    c.cl("0nn0", "0 e. NN0")
    nv = {}
    for v, sp in (("A", "simpld"), ("C", "simprd")):
        c.add(sp, [gg], gr(v))
        c.add("simpld", [gr(v)], f"{v} e. {S0T}")
        c.app("stermelnn0", [f"{v} e. {S0T}"], f"{v} e. NN0")
        w = val(Z, v, Z)
        c.app("rzntvalcl", [hz, f"{v} e. {S0T}"], f"{w} e. NN0")
        c.app("numnsterm", [f"{w} e. NN0", "0 e. NN0"], f"{num(w)} e. {S0T}")
        c.app("stermelnn0", [f"{num(w)} e. {S0T}"], f"{num(w)} e. NN0")
        c.app("rzntnum", [hz, gr(v)], f"R0n |-n ( {v} =n {num(w)} )")
        nv[v] = (w, num(w))
    vA, nA = nv["A"]
    vC, nC = nv["C"]
    rel = "=" if kind == "eq" else "<"
    sref = "rzntsateq" if kind == "eq" else "rzntsatlt"
    bi = f"( {sat} <-> {vA} {rel} {vC} )"
    c.app(sref, [hz, gg], bi)
    if neg:
        c.add("mtbid", [hs, bi], f"-. {vA} {rel} {vC}")
    else:
        c.add("mpbid", [sat, bi], f"{vA} {rel} {vC}")

    def sym(T, h, a, b):
        """From ` T |-n ( a =n b ) ` , ` T |-n ( b =n a ) ` ."""
        m = f"( {a} e. {S0T} /\\ {b} e. {S0T} )"
        c.add("jca", [f"{a} e. {S0T}", f"{b} e. {S0T}"], m)
        p, q = f"{T} |-n ( {a} =n {b} )", f"{T} |-n ( {b} =n {a} )"
        c.app("eqthnpsym", [h, m], f"( {p} -> {q} )")
        c.add("mpd", [p, f"( {p} -> {q} )"], q)
        return q

    def tr(T, h, a, b, d):
        m = f"( {a} e. {S0T} /\\ {b} e. {S0T} /\\ {d} e. {S0T} )"
        c.add("3jca", [f"{a} e. {S0T}", f"{b} e. {S0T}", f"{d} e. {S0T}"], m)
        p, q = f"{T} |-n ( {a} =n {b} )", f"{T} |-n ( {b} =n {d} )"
        r = f"{T} |-n ( {a} =n {d} )"
        c.app("eqthnptr", [h, m], f"( ( {p} /\\ {q} ) -> {r} )")
        c.add("jca", [p, q], f"( {p} /\\ {q} )")
        c.add("mpd", [f"( {p} /\\ {q} )", f"( ( {p} /\\ {q} ) -> {r} )"], r)
        return r

    def lt(T, h, a, b, d, e):
        """From ` a = b ` , ` d = e ` and ` a < d ` , ` b < e ` in ` T ` ."""
        m1 = f"( {a} e. {S0T} /\\ {b} e. {S0T} )"
        m2 = f"( {d} e. {S0T} /\\ {e} e. {S0T} )"
        c.add("jca", [f"{a} e. {S0T}", f"{b} e. {S0T}"], m1)
        c.add("jca", [f"{d} e. {S0T}", f"{e} e. {S0T}"], m2)
        c.add("jca", [m1, m2], f"( {m1} /\\ {m2} )")
        p = f"{T} |-n ( {a} =n {b} )"
        q = f"{T} |-n ( {d} =n {e} )"
        s = f"{T} |-n ( {a} <n {d} )"
        r = f"{T} |-n ( {b} <n {e} )"
        c.app("eqthnplt", [h, f"( {m1} /\\ {m2} )"],
              f"( ( {p} /\\ {q} /\\ {s} ) -> {r} )")
        c.add("3jca", [p, q, s], f"( {p} /\\ {q} /\\ {s} )")
        c.add("mpd", [f"( {p} /\\ {q} /\\ {s} )",
                      f"( ( {p} /\\ {q} /\\ {s} ) -> {r} )"], r)
        return r

    if kind == "eq" and not neg:
        c.add("fveq2d", [f"{vA} = {vC}"], f"{nA} = {nC}")
        c.add("oveq2d", [f"{nA} = {nC}"],
              f"( C =n {nA} ) = ( C =n {nC} )")
        c.add("breqtrrd", [f"R0n |-n ( C =n {nC} )",
                           f"( C =n {nA} ) = ( C =n {nC} )"],
              f"R0n |-n ( C =n {nA} )")
        sym("R0n", H0, "C", nA)
        goal = tr("R0n", H0, "A", nA, "C")
    elif kind == "lt" and not neg:
        c.app("rznplt", [f"{vA} e. NN0", f"{vC} e. NN0", f"{vA} < {vC}"],
              f"R0n |-n ( {nA} <n {nC} )")
        sym("R0n", H0, "A", nA)
        sym("R0n", H0, "C", nC)
        goal = lt("R0n", H0, nA, "A", nC, "C")
    else:
        T = f"( R0n u. {{ {X} }} )"
        hT = f"( EQn C_ {T} /\\ {T} C_ {S0} )"
        tt = f"( A e. {S0T} /\\ C e. {S0T} )"
        c.add("jca", [f"A e. {S0T}", f"C e. {S0T}"], tt)
        sf = "sformeq" if kind == "eq" else "sformlt"
        c.app(sf, ["0 e. NN0", "A e. NN0", "C e. NN0"],
              f"( {X} e. {S0} <-> {tt} )")
        c.add("mpbird", [tt, f"( {X} e. {S0} <-> {tt} )"], f"{X} e. {S0}")
        c.app("rzntexth", [f"{X} e. {S0}"], f"( {hT} /\\ {T} |-n {X} )")
        c.add("simpld", [f"( {hT} /\\ {T} |-n {X} )"], hT)
        c.add("simprd", [f"( {hT} /\\ {T} |-n {X} )"], f"{T} |-n {X}")
        for v in ("A", "C"):
            n = nv[v][1]
            c.app("rzntextp", [f"R0n |-n ( {v} =n {n} )"],
                  f"{T} |-n ( {v} =n {n} )")
        nlab, fneg, nop, op = (
            ("rznpne", "fnegeq", "=/=n", "=n") if kind == "eq" else
            ("rznpnlt", "fneglt", "-.<n", "<n"))
        hyp = (f"{vA} =/= {vC}" if kind == "eq" else f"-. {vA} < {vC}")
        if kind == "eq":
            c.add("neqned", [f"-. {vA} = {vC}"], hyp)
        c.app(nlab, [f"{vA} e. NN0", f"{vC} e. NN0", hyp],
              f"R0n |-n ( {nA} {nop} {nC} )")
        c.app("rzntextp", [f"R0n |-n ( {nA} {nop} {nC} )"],
              f"{T} |-n ( {nA} {nop} {nC} )")
        if kind == "eq":
            sym(T, hT, "A", nA)
            tr(T, hT, nA, "A", "C")
            pos = tr(T, hT, nA, "C", nC)
        else:
            pos = lt(T, hT, "A", nA, "C", nC)
        Y = f"( {nA} {op} {nC} )"
        c.app(fneg, [f"{nA} e. NN0", f"{nC} e. NN0"],
              f"( FNeg ` {Y} ) = ( {nA} {nop} {nC} )")
        c.add("breqtrrd", [f"{T} |-n ( {nA} {nop} {nC} )",
                           f"( FNeg ` {Y} ) = ( {nA} {nop} {nC} )"],
              f"{T} |-n ( FNeg ` {Y} )")
        c.app("sformbot", ["0 e. NN0"], f"F.n e. {S0}")
        c.app("prvndcon", [f"F.n e. {S0}", pos, f"{T} |-n ( FNeg ` {Y} )"],
              f"{T} |-n F.n")
        c.app("eqthnpraa", [f"{X} e. {S0}", f"{T} |-n F.n"],
              f"R0n |-n ( FNeg ` {X} )")
        c.app(fneg, ["A e. NN0", "C e. NN0"],
              f"( FNeg ` {X} ) = ( A {nop} C )")
        goal = f"R0n |-n ( A {nop} C )"
        c.add("breqtrd", [f"R0n |-n ( FNeg ` {X} )",
                          f"( FNeg ` {X} ) = ( A {nop} C )"], goal)
    P.s("ex", [c.get(goal)], f"|- ( {gg} -> ( {hs} -> {goal} ) )")
    name = {("eq", False): "rzntcpeq", ("eq", True): "rzntcpne",
            ("lt", False): "rzntcplt", ("lt", True): "rzntcpnlt"}[kind, neg]
    if neg:
        what = ("an equation between ground terms fails in the standard "
                "model, then ` R0n ` proves the inequation" if kind == "eq"
                else "the standard model does not satisfy ` A <n C ` for "
                "ground terms, then ` R0n ` proves ` A -.<n C ` ")
    else:
        what = ("an equation between ground terms holds in the standard "
                "model, then ` R0n ` proves it" if kind == "eq"
                else "the standard model satisfies ` A <n C ` for ground "
                "terms, then ` R0n ` proves it")
    return thm(
        name,
        f"Completeness of ` R0n ` for ground atomic sentences:  if {what}.  "
        "Both terms are provably equal to the numerals of their values by "
        "~ rzntnum .",
        f"|- ( {gg} -> ( {hs} -> {goal} ) )", P.steps)

rzntgnd()
rzntvalcl()
rzntval()
rzntnum()
rzntasg()
rzntsat("eq")
rzntsat("lt")
rzntexth()
rzntextp()
comp("eq", False)
comp("eq", True)
comp("lt", False)
comp("lt", True)
