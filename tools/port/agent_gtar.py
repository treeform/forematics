"""A true but unprovable sentence, and Tarski's undefinability of truth.

Satisfaction in the standard model of a semiformula fixed by the free shift
` FSh ` does not depend on the free assignment (induction with ~ sformind ,
using the engine of agent_gsnd.py), so a sentence is true exactly when it
is satisfied at one pair of assignments.  Hence every sentence or its
negation is true, and Goedel's first incompleteness theorem ~ godel1 gives a
true sentence that a true decidable theory does not prove.  Tarski's
theorem uses the diagonal function ~ prsynfdiag , its Sigma-1 graph
~ sigma1mren and the renaming tools of agent_gdef1.py."""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import agent_gsnd as gs  # noqa: E402
from agent_gsnd import Steps, Ctx, R, chain, close, drop  # noqa: E402

AUTHOR = "opus"
LIBRARY = "the Foundation library for Lean"
FIRST = "Foundation.FirstOrder.Incompleteness.First"
TARSKI = "Foundation.FirstOrder.Incompleteness.Tarski"
INFRA = (
    "This is set.mm infrastructure for the semantics of arithmetic, with no "
    "Lean counterpart."
)

W0 = "( CCfld |`s NN0 )"
H = f"{W0} e. _V"
BW = f"( Base ` {W0} )"
M = f"( {BW} ^m NN0 )"
NM = "( NN0 ^m NN0 )"
Z = "( NN0 X. { 0 } )"
BOUND = "a b c d e f g h i j k m n o p q r s t u v w x y z"
CLASSES = "A B C D F G K N Q S T U V W X Y"
DV = [f"$d {BOUND} $."] + [f"$d {BOUND} {c} $." for c in CLASSES.split()]


def SAT(X):
    return f"( ( Satn ` {W0} ) ` {X} )"


def SATT(X):
    return ("fv", ("fv", "Satn", W0), X)


def TV(b, X, f):
    return f"( {b} ( ( TValn ` {W0} ) ` {X} ) {f} )"


def TRU(X):
    return f"{W0} |=n {X}"


def thm(label, text, concl, steps, infra=True, lean=None, module=None):
    if not concl.startswith("|- "):
        concl = "|- " + concl
    if infra:
        text = f"{text}  {INFRA}"
    d = dict(label=label, lean=lean, text=text, hyps=[], concl=concl,
             steps=steps, dvlines=DV)
    if module:
        d["module"] = module
    return d


# ---------------------------------------------------------------------------
# Independence of the free assignment, by induction on semiformulas.
# ---------------------------------------------------------------------------

def QT(L, X, vs=("u", "t", "s")):
    u, t, s = vs
    return ("imp", ("eq", ("fv", "FSh", X), X),
            ("ral", u, M, ("ral", t, M, ("ral", s, M, (
                "bi", ("br", u, SATT(X), t), ("br", u, SATT(X), s))))))


def Q(L, X):
    return R(QT(L, X))


F1 = ("c", "d", "e")


def tv_lemma():
    S = Steps()
    P = (f"( ( B e. {M} /\\ F e. {M} /\\ G e. {M} ) /\\ ( A e. ( STerm ` N "
         f") /\\ ( TSh ` A ) = A ) )")
    c = Ctx(S, P)
    c.add("m", "simpl", "", f"( B e. {M} /\\ F e. {M} /\\ G e. {M} )")
    c.add("bm", "simp1d", c.get("m"), f"B e. {M}")
    c.add("fm", "simp2d", c.get("m"), f"F e. {M}")
    c.add("gm", "simp3d", c.get("m"), f"G e. {M}")
    c.add("a", "simpr", "", "( A e. ( STerm ` N ) /\\ ( TSh ` A ) = A )")
    c.add("as", "simpld", c.get("a"), "A e. ( STerm ` N )")
    sm = S.add("stdnmap", "", f"{NM} = {M}")
    for X in "BFG":
        c.add(X + "n", "eleqtrrdi", f"{c.get(X.lower() + 'm')} {sm}",
              f"{X} e. {NM}")
    c.thm("be", "elmapi", ["Bn"], f"( B e. {NM} -> B : NN0 --> NN0 )",
          "B : NN0 --> NN0")
    A1 = "( ( TRewn ` ( Numn o. B ) ) ` A )"
    c.thm("nd", "rznsgnd", ["be", "a"],
          "( ( B : NN0 --> NN0 /\\ ( A e. ( STerm ` N ) /\\ ( TSh ` A ) = A "
          f") ) -> ( {A1} e. ( STerm ` 0 ) /\\ ( TSh ` {A1} ) = {A1} ) )",
          f"( {A1} e. ( STerm ` 0 ) /\\ ( TSh ` {A1} ) = {A1} )")
    for X in "FG":
        c.pair("b" + X, "Bn", X + "n")
        c.thm("v" + X, "rznsgval", ["be", "as", "b" + X],
              f"( ( B : NN0 --> NN0 /\\ A e. ( STerm ` N ) /\\ ( B e. {NM} "
              f"/\\ {X} e. {NM} ) ) -> {TV('B', A1, X)} = {TV('B', 'A', X)} "
              ")", f"{TV('B', A1, X)} = {TV('B', 'A', X)}")
    c.pair("bb", "Bn", "Bn")
    c.pair("fg", "Fn", "Gn")
    c.pair("bbfg", "bb", "fg")
    c.thm("v3", "rzntval", ["bbfg", "nd"],
          f"( ( ( ( B e. {NM} /\\ B e. {NM} ) /\\ ( F e. {NM} /\\ G e. {NM} "
          f") ) /\\ ( {A1} e. ( STerm ` 0 ) /\\ ( TSh ` {A1} ) = {A1} ) ) "
          f"-> {TV('B', A1, 'F')} = {TV('B', A1, 'G')} )",
          f"{TV('B', A1, 'F')} = {TV('B', A1, 'G')}")
    c.add("e1", "eqtr3d", c.g("vF", "v3"),
          f"{TV('B', 'A', 'F')} = {TV('B', A1, 'G')}")
    c.add("e2", "eqtrd", c.g("e1", "vG"),
          f"{TV('B', 'A', 'F')} = {TV('B', 'A', 'G')}")
    return thm("godel1tv", "The value of a semiterm fixed by the free shift "
               "` TSh ` in the standard model does not depend on the free "
               "assignment, by ~ rznsgnd , ~ rznsgval and ~ rzntval .",
               f"( {P} -> {TV('B', 'A', 'F')} = {TV('B', 'A', 'G')} )",
               S.steps)


ATOMS = [("eq", "=n"), ("ne", "=/=n"), ("lt", "<n"), ("nlt", "-.<n")]


def XATOM(k, a, d):
    return {"eq": f"{a} = {d}", "ne": f"{a} =/= {d}",
            "lt": f"{a} ( lt ` {W0} ) {d}",
            "nlt": f"-. {a} ( lt ` {W0} ) {d}"}[k]


def satb(k, op, b, f, A, C):
    X = f"( {A} {op} {C} )"
    Hh = f"( {H} /\\ {A} e. NN0 /\\ {C} e. NN0 )"
    if k in ("an", "or"):
        con = "/\\" if k == "an" else "\\/"
        return (f"( {Hh} -> ( {b} {SAT(X)} {f} <-> ( {b} {SAT(A)} {f} {con} "
                f"{b} {SAT(C)} {f} ) ) )")
    return (f"( {Hh} -> ( {b} {SAT(X)} {f} <-> ( ( {b} e. {M} /\\ {f} e. "
            f"{M} ) /\\ {XATOM(k, TV(b, A, f), TV(b, C, f))} ) ) )")


def satq(k, q, b, f, A):
    qq = "A." if k == "al" else "E."
    body = f"{qq} a e. {BW} ( a Consn {b} ) {SAT(A)} {f}"
    return body, (f"( ( {H} /\\ {A} e. NN0 ) -> ( {b} "
                  f"{SAT(f'( {q} ` {A} )')} {f} <-> ( ( {b} e. {M} /\\ "
                  f"{f} e. {M} ) /\\ {body} ) ) )")


def atomrel(c, k, tva, tvc, X0, X1):
    S = c.S
    if k == "nlt":
        x = S.add("breq12d", f"{tva} {tvc}", f"( {c.s} -> ( "
                  f"{XATOM('lt', *X0)} <-> {XATOM('lt', *X1)} ) )")
        return S.add("notbid", x)
    ref = {"eq": "eqeq12d", "ne": "neeq12d", "lt": "breq12d"}[k]
    return S.add(ref, f"{tva} {tvc}", f"( {c.s} -> ( {XATOM(k, *X0)} <-> "
                 f"{XATOM(k, *X1)} ) )")


def open3(c):
    """Contexts for ` u ` , ` t ` , ` s ` in ` M ` ."""
    c = c.ext(f"u e. {M}", "um")
    c = c.ext(f"t e. {M}", "tm")
    c = c.ext(f"s e. {M}", "sm")
    c.pair("ut", "um", "tm")
    c.pair("us", "um", "sm")
    return c


def nn0sf(c, key, X, n, new):
    S = c.S
    ss = S.add("sformss", "", f"( SForm ` {n} ) C_ NN0")
    i = S.add("sseli", ss, f"( {X} e. ( SForm ` {n} ) -> {X} e. NN0 )")
    return c.add(new, "syl", f"{c.get(key)} {i}", f"{X} e. NN0")


def ind_atom():
    S = Steps()
    P = f"( {H} /\\ A e. ( STerm ` N ) /\\ C e. ( STerm ` N ) )"
    base = Ctx(S, P)
    base.add("w", "simp1", "", H)
    base.add("sA", "simp2", "", "A e. ( STerm ` N )")
    base.add("sC", "simp3", "", "C e. ( STerm ` N )")
    for X in "AC":
        base.thm(X + "0", "stermelnn0", ["s" + X],
                 f"( {X} e. ( STerm ` N ) -> {X} e. NN0 )", f"{X} e. NN0")
        T = f"( TSh ` {X} )"
        base.thm("h" + X, "stermoptshcl", ["s" + X],
                 f"( {X} e. ( STerm ` N ) -> {T} e. ( STerm ` N ) )",
                 f"{T} e. ( STerm ` N )")
        base.thm("h0" + X, "stermelnn0", ["h" + X],
                 f"( {T} e. ( STerm ` N ) -> {T} e. NN0 )", f"{T} e. NN0")
    base.pair("AC", "A0", "C0")
    base.pair("hAC", "h0A", "h0C")
    res = []
    for k, op in ATOMS:
        X = f"( A {op} C )"
        Y = f"( ( TSh ` A ) {op} ( TSh ` C ) )"
        ck = base.ext(f"( FSh ` {X} ) = {X}", "fx")
        ck.thm("e", f"fsh{k}", ["AC", "hAC"],
               f"( ( ( A e. NN0 /\\ C e. NN0 ) /\\ ( ( TSh ` A ) e. NN0 /\\ "
               f"( TSh ` C ) e. NN0 ) ) -> ( FSh ` {X} ) = {Y} )",
               f"( FSh ` {X} ) = {Y}")
        ck.add("e2", "eqtr3d", ck.g("e", "fx"), f"{Y} = {X}")
        TS = "( ( TSh ` A ) = A /\\ ( TSh ` C ) = C )"
        ck.thm("inj", f"fc{k}eq", ["hAC", "AC"],
               f"( ( ( ( TSh ` A ) e. NN0 /\\ ( TSh ` C ) e. NN0 ) /\\ ( A e. "
               f"NN0 /\\ C e. NN0 ) ) -> ( {Y} = {X} <-> {TS} ) )",
               f"( {Y} = {X} <-> {TS} )")
        ck.add("ts", "mpbid", ck.g("e2", "inj"), TS)
        ck.add("tsA", "simpld", ck.get("ts"), "( TSh ` A ) = A")
        ck.add("tsC", "simprd", ck.get("ts"), "( TSh ` C ) = C")
        ck.pair("aA", "sA", "tsA")
        ck.pair("aC", "sC", "tsC")
        c = open3(ck)
        c.trip("uts", "um", "tm", "sm")
        tv = {}
        for V in "AC":
            tv[V] = c.thm("tv" + V, "godel1tv", ["uts", "a" + V],
                          f"( ( ( u e. {M} /\\ t e. {M} /\\ s e. {M} ) /\\ "
                          f"( {V} e. ( STerm ` N ) /\\ ( TSh ` {V} ) = {V} ) "
                          f") -> {TV('u', V, 't')} = {TV('u', V, 's')} )",
                          f"{TV('u', V, 't')} = {TV('u', V, 's')}")
        sides = []
        for f in "ts":
            e = S.via("syl3anc", c.g("w", "A0", "C0"), f"satn{k}b",
                      satb(k, op, "u", f, "A", "C"))
            sides.append(drop(c, e, "u" + f, XATOM(
                k, TV("u", "A", f), TV("u", "C", f))))
        X0 = (TV("u", "A", "t"), TV("u", "C", "t"))
        X1 = (TV("u", "A", "s"), TV("u", "C", "s"))
        mid = atomrel(c, k, tv["A"], tv["C"], X0, X1)
        r = close(S, chain(S, sides[0], mid, sides[1]), 3)
        res.append(S.add("ex", r, f"( {P} -> {Q('N', X)} )"))
    gs.conj4(S, res)
    Xs = [Q("N", f"( A {op} C )") for _, op in ATOMS]
    return thm("godel1atom", "An atom fixed by the free shift is satisfied "
               "in the standard model independently of the free assignment, "
               "by ~ godel1tv .  Lemma for ~ godel1ind .",
               f"( {P} -> ( ( {Xs[0]} /\\ {Xs[1]} ) /\\ ( {Xs[2]} /\\ "
               f"{Xs[3]} ) ) )", S.steps)


def ind_const():
    S = Steps()
    base = Ctx(S, H)
    base.add("w", "id", "", H)
    c = open3(base)
    res = []
    for C in ("T.n", "F.n"):
        if C == "T.n":
            sides = []
            for f in "ts":
                e = S.via("syl", c.get("w"), "satntopb",
                          f"( {H} -> ( u {SAT(C)} {f} <-> ( u e. {M} /\\ "
                          f"{f} e. {M} ) ) )")
                sides.append(S.add("mpbird", f"{c.get('u' + f)} {e}"))
            x = S.add("2thd", " ".join(sides))
        else:
            sides = [S.via("syl", c.get("w"), "satnbotb", f"( {H} -> -. "
                           f"u {SAT(C)} {f} )") for f in "ts"]
            x = S.add("2falsed", " ".join(sides))
        r = close(S, x, 3)
        body = R(QT("N", C)[2])
        res.append(S.add("a1d", r, f"( {H} -> {Q('N', C)} )"))
        assert R(QT("N", C)) == f"( ( FSh ` {C} ) = {C} -> {body} )"
    S.add("jca", " ".join(res))
    return thm("godel1const", "True and false are satisfied in the standard "
               "model independently of the free assignment.  Lemma for "
               "~ godel1ind .",
               f"( {H} -> ( {Q('N', 'T.n')} /\\ {Q('N', 'F.n')} ) )",
               S.steps)


def ihren(S, L, X):
    """Proves ` ( Q(L,X) <-> QR ) ` with fresh bound variables."""
    t = QT(L, X)
    r, h = gs.rename(S, t[2], list(F1))
    new = ("imp", t[1], r)
    h2 = S.add("imbi2i", h, f"( {R(t)} <-> {R(new)} )")
    return r, new, h2


BINS = [("an", "/\\n", "anbi12d"), ("or", "\\/n", "orbi12d")]
QS = [("al", "A.n", "ralbidva"), ("ex", "E.n", "rexbidva")]


def ind_bin():
    S = Steps()
    P = f"( {H} /\\ A e. ( SForm ` N ) /\\ C e. ( SForm ` N ) )"
    rA, nA, hA = ihren(S, "N", "A")
    rC, nC, hC = ihren(S, "N", "C")
    IH = f"( {Q('N', 'A')} /\\ {Q('N', 'C')} )"
    IHR = f"( {R(nA)} /\\ {R(nC)} )"
    base = Ctx(S, f"( {P} /\\ {IHR} )")
    base.add("P", "simpl", "", P)
    base.add("w", "simp1d", base.get("P"), H)
    base.add("fA", "simp2d", base.get("P"), "A e. ( SForm ` N )")
    base.add("fC", "simp3d", base.get("P"), "C e. ( SForm ` N )")
    base.add("ih", "simpr", "", IHR)
    base.add("ihA", "simpld", base.get("ih"), R(nA))
    base.add("ihC", "simprd", base.get("ih"), R(nC))
    for X in "AC":
        nn0sf(base, "f" + X, X, "N", X + "0")
        T = f"( FSh ` {X} )"
        base.thm("h" + X, "sformopshcl", ["f" + X],
                 f"( {X} e. ( SForm ` N ) -> {T} e. ( SForm ` N ) )",
                 f"{T} e. ( SForm ` N )")
        nn0sf(base, "h" + X, T, "N", "h0" + X)
    base.pair("AC", "A0", "C0")
    base.pair("hAC", "h0A", "h0C")
    res = []
    for k, op, ref in BINS:
        X = f"( A {op} C )"
        Y = f"( ( FSh ` A ) {op} ( FSh ` C ) )"
        ck = base.ext(f"( FSh ` {X} ) = {X}", "fx")
        ck.thm("e", f"fsh{k}", ["AC", "hAC"],
               f"( ( ( A e. NN0 /\\ C e. NN0 ) /\\ ( ( FSh ` A ) e. NN0 /\\ "
               f"( FSh ` C ) e. NN0 ) ) -> ( FSh ` {X} ) = {Y} )",
               f"( FSh ` {X} ) = {Y}")
        ck.add("e2", "eqtr3d", ck.g("e", "fx"), f"{Y} = {X}")
        TS = "( ( FSh ` A ) = A /\\ ( FSh ` C ) = C )"
        ck.thm("inj", f"fc{k}eq", ["hAC", "AC"],
               f"( ( ( ( FSh ` A ) e. NN0 /\\ ( FSh ` C ) e. NN0 ) /\\ ( A e. "
               f"NN0 /\\ C e. NN0 ) ) -> ( {Y} = {X} <-> {TS} ) )",
               f"( {Y} = {X} <-> {TS} )")
        ck.add("ts", "mpbid", ck.g("e2", "inj"), TS)
        ck.add("tsA", "simpld", ck.get("ts"), "( FSh ` A ) = A")
        ck.add("tsC", "simprd", ck.get("ts"), "( FSh ` C ) = C")
        ck.add("rA", "mpd", ck.g("tsA", "ihA"), R(rA))
        ck.add("rC", "mpd", ck.g("tsC", "ihC"), R(rC))
        c = open3(ck)
        ih = {}
        for V, r in (("A", rA), ("C", rC)):
            ih[V], _ = gs.inst(c, c.get("r" + V), r, [
                ("u", c.get("um")), ("t", c.get("tm")), ("s", c.get("sm"))])
        mid = S.add(ref, f"{ih['A']} {ih['C']}")
        sides = [S.via("syl3anc", c.g("w", "A0", "C0"), f"satn{k}b",
                       satb(k, op, "u", f, "A", "C")) for f in "ts"]
        r = close(S, chain(S, sides[0], mid, sides[1]), 3)
        res.append(S.add("ex", r, f"( ( {P} /\\ {IHR} ) -> {Q('N', X)} )"))
    fin = S.add("ex", S.add("jca", " ".join(res)))
    Xs = [Q("N", f"( A {op} C )") for _, op, _ in BINS]
    CON = f"( {Xs[0]} /\\ {Xs[1]} )"
    bb = S.add("imbi1i", S.add("anbi12i", f"{hA} {hC}"),
               f"( ( {IH} -> {CON} ) <-> ( {IHR} -> {CON} ) )")
    S.add("sylibr", f"{fin} {bb}")
    return thm("godel1bin", "A conjunction or disjunction fixed by the free "
               "shift is satisfied in the standard model independently of "
               "the free assignment, if this holds for the parts fixed by "
               "the shift.  Lemma for ~ godel1ind .",
               f"( {P} -> ( {IH} -> {CON} ) )", S.steps)


def ind_quant():
    S = Steps()
    N1 = "( N + 1 )"
    P = f"( {H} /\\ N e. NN0 /\\ A e. ( SForm ` {N1} ) )"
    rA, nA, hA = ihren(S, N1, "A")
    IH = Q(N1, "A")
    base = Ctx(S, f"( {P} /\\ {R(nA)} )")
    base.add("P", "simpl", "", P)
    base.add("w", "simp1d", base.get("P"), H)
    base.add("fA", "simp3d", base.get("P"), f"A e. ( SForm ` {N1} )")
    base.add("ihA", "simpr", "", R(nA))
    nn0sf(base, "fA", "A", N1, "A0")
    base.thm("hA", "sformopshcl", ["fA"], f"( A e. ( SForm ` {N1} ) -> "
             f"( FSh ` A ) e. ( SForm ` {N1} ) )",
             f"( FSh ` A ) e. ( SForm ` {N1} )")
    nn0sf(base, "hA", "( FSh ` A )", N1, "h0A")
    res = []
    for k, q, ref in QS:
        X = f"( {q} ` A )"
        Y = f"( {q} ` ( FSh ` A ) )"
        ck = base.ext(f"( FSh ` {X} ) = {X}", "fx")
        ck.thm("e", f"fsh{k}", ["A0", "h0A"],
               f"( ( A e. NN0 /\\ ( FSh ` A ) e. NN0 ) -> ( FSh ` {X} ) = "
               f"{Y} )", f"( FSh ` {X} ) = {Y}")
        ck.add("e2", "eqtr3d", ck.g("e", "fx"), f"{Y} = {X}")
        ck.thm("inj", f"fc{k}eq", ["h0A", "A0"],
               f"( ( ( FSh ` A ) e. NN0 /\\ A e. NN0 ) -> ( {Y} = {X} <-> "
               f"( FSh ` A ) = A ) )", f"( {Y} = {X} <-> ( FSh ` A ) = A )")
        ck.add("ts", "mpbid", ck.g("e2", "inj"), "( FSh ` A ) = A")
        ck.add("rA", "mpd", ck.g("ts", "ihA"), R(rA))
        c = open3(ck)
        ca = c.ext(f"a e. {BW}", "a")
        ca.thm("au", "consncl", ["a", "um"],
               f"( ( a e. {BW} /\\ u e. {M} ) -> ( a Consn u ) e. {M} )",
               f"( a Consn u ) e. {M}")
        ih, _ = gs.inst(ca, ca.get("rA"), rA, [
            ("( a Consn u )", ca.get("au")), ("t", ca.get("tm")),
            ("s", ca.get("sm"))])
        mid = S.add(ref, ih)
        sides = []
        for f in "ts":
            body, st = satq(k, q, "u", f, "A")
            e = S.via("syl2anc", c.g("w", "A0"), f"satn{k}b", st)
            sides.append(drop(c, e, "u" + f, body))
        r = close(S, chain(S, sides[0], mid, sides[1]), 3)
        res.append(S.add("ex", r, f"( ( {P} /\\ {R(nA)} ) -> {Q('N', X)} )"))
    fin = S.add("ex", S.add("jca", " ".join(res)))
    Xs = [Q("N", f"( {q} ` A )") for _, q, _ in QS]
    CON = f"( {Xs[0]} /\\ {Xs[1]} )"
    bb = S.add("imbi1i", hA, f"( ( {IH} -> {CON} ) <-> ( {R(nA)} -> "
               f"{CON} ) )")
    S.add("sylibr", f"{fin} {bb}")
    return thm("godel1quant", "A quantification fixed by the free shift is "
               "satisfied in the standard model independently of the free "
               "assignment, if this holds for its body fixed by the shift.  "
               "Lemma for ~ godel1ind .", f"( {P} -> ( {IH} -> {CON} ) )",
               S.steps)


def _fix(d):
    """Uses this module's DV list and infrastructure text."""
    d["dvlines"] = DV
    d["text"] = d["text"].replace(gs.INFRA, INFRA)
    return d


ALL = [
    tv_lemma(), ind_atom(), ind_const(), ind_bin(), ind_quant(),
    _fix(gs.mklem("godel1lem", QT, "godel1ind")),
    _fix(gs.assemble(
        "godel1ind", "Satisfaction in the standard model of a semiformula "
        "fixed by the free shift ` FSh ` does not depend on the free "
        "assignment.  The proof is by induction with ~ sformind .", H, QT,
        "godel1lem", "godel1atom", "godel1const", "godel1bin",
        "godel1quant")),
]


def fr_lemma():
    S = Steps()
    A0 = "( A e. ( SForm ` N ) /\\ ( FSh ` A ) = A )"
    MS = f"( B e. {NM} /\\ F e. {NM} /\\ G e. {NM} )"
    P = f"( {A0} /\\ {MS} )"
    ox = S.add("ovex", "", H)
    ind = S.add("godel1ind", "", f"( ( {H} /\\ A e. ( SForm ` N ) ) -> "
                f"{Q('N', 'A')} )")
    i1 = S.add("mpan", f"{ox} {ind}")
    i2 = S.add("imp", i1, f"( {A0} -> {R(QT('N', 'A')[2])} )")
    c = Ctx(S, P)
    c.add("a", "simpl", "", A0)
    c.add("r", "syl", f"{c.get('a')} {i2}", R(QT("N", "A")[2]))
    c.add("m", "simpr", "", MS)
    sm = S.add("stdnmap", "", f"{NM} = {M}")
    vals = []
    for X, ref in zip("BFG", ("simp1d", "simp2d", "simp3d")):
        c.add(X + "n", ref, c.get("m"), f"{X} e. {NM}")
        c.add(X + "m", "eleqtrdi", f"{c.get(X + 'n')} {sm}", f"{X} e. {M}")
        vals.append((X, c.get(X + "m")))
    gs.inst(c, c.get("r"), QT("N", "A")[2], vals)
    return thm("godel1fr", "Satisfaction in the standard model of a "
               "semiformula fixed by the free shift ` FSh ` does not depend "
               "on the free assignment, by ~ godel1ind .",
               f"( {P} -> ( B {SAT('A')} F <-> B {SAT('A')} G ) )", S.steps,
               infra=False)


def sat_lemma():
    S = Steps()
    P = f"( A e. Sentn /\\ ( B e. {NM} /\\ F e. {NM} ) )"
    SF0 = "( A e. ( SForm ` 0 ) /\\ ( FSh ` A ) = A )"
    c = Ctx(S, P)
    c.add("as", "simpl", "", "A e. Sentn")
    rz = S.add("rznsentel", "", f"( A e. Sentn <-> {SF0} )")
    c.add("sf", "sylib", f"{c.get('as')} {rz}", SF0)
    c.add("sf0", "simpld", c.get("sf"), "A e. ( SForm ` 0 )")
    c.add("bf", "simpr", "", f"( B e. {NM} /\\ F e. {NM} )")
    c.add("Bn", "simpld", c.get("bf"), f"B e. {NM}")
    c.add("Fn", "simprd", c.get("bf"), f"F e. {NM}")
    sm = S.add("stdnmap", "", f"{NM} = {M}")
    for X in "BF":
        c.add(X + "m", "eleqtrdi", f"{c.get(X + 'n')} {sm}", f"{X} e. {M}")
    c.add("w", "a1i", S.add("ovex", "", H), H)
    ALL2 = f"A. b e. {M} A. f e. {M} b {SAT('A')} f"
    mod = c.thm("mod", "modnsform", ["w", "sf0"],
                f"( ( {H} /\\ A e. ( SForm ` 0 ) ) -> ( {TRU('A')} <-> "
                f"{ALL2} ) )", f"( {TRU('A')} <-> {ALL2} )")
    t = ("br", "b", SATT("A"), "f")
    t1, h1 = S.eqv("b", "B", t)
    t2, h2 = S.eqv("f", "F", t1)
    r = S.add("rspc2v", f"{h1} {h2}", f"( ( B e. {M} /\\ F e. {M} ) -> ( "
              f"{ALL2} -> B {SAT('A')} F ) )")
    c.pair("BFm", "Bm", "Fm")
    fw = S.add("syl", f"{c.get('BFm')} {r}",
               f"( {P} -> ( {ALL2} -> B {SAT('A')} F ) )")
    cb = c.ext(f"( b e. {M} /\\ f e. {M} )", "bf2")
    cb.add("b1", "simpld", cb.get("bf2"), f"b e. {M}")
    cb.add("f1", "simprd", cb.get("bf2"), f"f e. {M}")
    cb.add("fn1", "eleqtrrdi", f"{cb.get('f1')} {sm}", f"f e. {NM}")
    cb.trip("bBf", "b1", "Bm", "f1")
    e1 = cb.thm("e1", "satnisform0", ["w", "sf0", "bBf"],
                f"( ( {H} /\\ A e. ( SForm ` 0 ) /\\ ( b e. {M} /\\ B e. {M} "
                f"/\\ f e. {M} ) ) -> ( b {SAT('A')} f <-> B {SAT('A')} f ) )",
                f"( b {SAT('A')} f <-> B {SAT('A')} f )")
    cb.trip("BfF", "Bn", "fn1", "Fn")
    e2 = cb.thm("e2", "godel1fr", ["sf", "BfF"],
                f"( ( {SF0} /\\ ( B e. {NM} /\\ f e. {NM} /\\ F e. {NM} ) ) "
                f"-> ( B {SAT('A')} f <-> B {SAT('A')} F ) )",
                f"( B {SAT('A')} f <-> B {SAT('A')} F )")
    e = S.add("bitrd", f"{e1} {e2}")
    e = S.add("biimprd", e)
    bw = S.add("ralrimdvva", e, f"( {P} -> ( B {SAT('A')} F -> {ALL2} ) )")
    ib = S.add("impbid", f"{fw} {bw}")
    S.add("bitrd", f"{mod} {ib}")
    return thm("godel1sat", "A sentence is true in the standard model "
               "exactly when it is satisfied at one pair of assignments, by "
               "~ satnisform0 and ~ godel1fr .",
               f"( {P} -> ( {TRU('A')} <-> B {SAT('A')} F ) )", S.steps,
               infra=False)


def sneg_lemma():
    S = Steps()
    P = "A e. Sentn"
    SF0 = "( A e. ( SForm ` 0 ) /\\ ( FSh ` A ) = A )"
    c = Ctx(S, P)
    rz = S.add("rznsentel", "", f"( A e. Sentn <-> {SF0} )")
    c.add("sf", "biimpi", rz, SF0)
    c.add("sf0", "simpld", c.get("sf"), "A e. ( SForm ` 0 )")
    c.add("fsh", "simprd", c.get("sf"), "( FSh ` A ) = A")
    NA = "( FNeg ` A )"
    c.thm("n0", "sfnegcl", ["sf0"], f"( A e. ( SForm ` 0 ) -> {NA} e. "
          "( SForm ` 0 ) )", f"{NA} e. ( SForm ` 0 )")
    c.thm("e1", "sfnegopsh", ["sf0"], f"( A e. ( SForm ` 0 ) -> ( FSh ` "
          f"{NA} ) = ( FNeg ` ( FSh ` A ) ) )",
          f"( FSh ` {NA} ) = ( FNeg ` ( FSh ` A ) )")
    c.add("e2", "fveq2d", c.get("fsh"), f"( FNeg ` ( FSh ` A ) ) = {NA}")
    c.add("e", "eqtrd", c.g("e1", "e2"), f"( FSh ` {NA} ) = {NA}")
    rz2 = S.add("rznsentel", "", f"( {NA} e. Sentn <-> ( {NA} e. ( SForm "
                f"` 0 ) /\\ ( FSh ` {NA} ) = {NA} ) )")
    c.add("rz2", "a1i", rz2, R2 := f"( {NA} e. Sentn <-> ( {NA} e. ( SForm "
          f"` 0 ) /\\ ( FSh ` {NA} ) = {NA} ) )")
    c.add("fin", "mpbir2and", c.g("n0", "e", "rz2"), f"{NA} e. Sentn")
    return thm("godel1sneg", "The negation of a sentence is a sentence.",
               f"( {P} -> ( FNeg ` A ) e. Sentn )", S.steps)


def neg_lemma():
    S = Steps()
    P = "A e. Sentn"
    NA = "( FNeg ` A )"
    c = Ctx(S, P)
    c.add("as", "id", "", P)
    rz = S.add("rznsentel", "", f"( A e. Sentn <-> ( A e. ( SForm ` 0 ) /\\ "
               "( FSh ` A ) = A ) )")
    c.add("sf", "biimpi", rz, "( A e. ( SForm ` 0 ) /\\ ( FSh ` A ) = A )")
    c.add("sf0", "simpld", c.get("sf"), "A e. ( SForm ` 0 )")
    c.thm("ns", "godel1sneg", ["as"], f"( A e. Sentn -> {NA} e. Sentn )",
          f"{NA} e. Sentn")
    z = S.add("rzntasg", "", f"{Z} e. {NM}")
    zz = S.add("pm3.2i", f"{z} {z}", f"( {Z} e. {NM} /\\ {Z} e. {NM} )")
    c.add("zz", "a1i", zz, f"( {Z} e. {NM} /\\ {Z} e. {NM} )")
    sm = S.add("stdnmap", "", f"{NM} = {M}")
    zm = S.add("eleqtri", f"{z} {sm}", f"{Z} e. {M}")
    zzm = S.add("pm3.2i", f"{zm} {zm}", f"( {Z} e. {M} /\\ {Z} e. {M} )")
    c.add("zzm", "a1i", zzm, f"( {Z} e. {M} /\\ {Z} e. {M} )")
    c.add("w", "a1i", S.add("ovex", "", H), H)
    s1 = c.thm("s1", "godel1sat", ["ns", "zz"],
               f"( ( {NA} e. Sentn /\\ ( {Z} e. {NM} /\\ {Z} e. {NM} ) ) -> "
               f"( {TRU(NA)} <-> {Z} {SAT(NA)} {Z} ) )",
               f"( {TRU(NA)} <-> {Z} {SAT(NA)} {Z} )")
    s2 = c.thm("s2", "satnfneg", ["w", "sf0", "zzm"],
               f"( ( {H} /\\ A e. ( SForm ` 0 ) /\\ ( {Z} e. {M} /\\ {Z} e. "
               f"{M} ) ) -> ( {Z} {SAT(NA)} {Z} <-> -. {Z} {SAT('A')} {Z} ) )",
               f"( {Z} {SAT(NA)} {Z} <-> -. {Z} {SAT('A')} {Z} )")
    s3 = c.thm("s3", "godel1sat", ["as", "zz"],
               f"( ( A e. Sentn /\\ ( {Z} e. {NM} /\\ {Z} e. {NM} ) ) -> "
               f"( {TRU('A')} <-> {Z} {SAT('A')} {Z} ) )",
               f"( {TRU('A')} <-> {Z} {SAT('A')} {Z} )")
    s4 = S.add("notbid", s3)
    chain(S, s1, s2, s4)
    return thm("godel1neg", "The negation of a sentence is true in the "
               "standard model exactly when the sentence is not true, by "
               "~ godel1sat and ~ satnfneg .",
               f"( {P} -> ( {TRU(NA)} <-> -. {TRU('A')} ) )", S.steps,
               infra=False)


def em_lemma():
    S = Steps()
    P = "A e. Sentn"
    NA = "( FNeg ` A )"
    n = S.add("godel1neg", "", f"( {P} -> ( {TRU(NA)} <-> -. {TRU('A')} ) )")
    o = S.add("orbi2d", n, f"( {P} -> ( ( {TRU('A')} \\/ {TRU(NA)} ) <-> ( "
              f"{TRU('A')} \\/ -. {TRU('A')} ) ) )")
    e = S.add("exmid", "", f"( {TRU('A')} \\/ -. {TRU('A')} )")
    e = S.add("a1i", e, f"( {P} -> ( {TRU('A')} \\/ -. {TRU('A')} ) )")
    S.add("mpbird", f"{e} {o}")
    return thm("godel1em", "Every sentence or its negation is true in the "
               "standard model, by ~ godel1neg .  This is the classical fact "
               "used in Foundation to pass from an incomplete theory to a "
               "true unprovable sentence.",
               f"( {P} -> ( {TRU('A')} \\/ {TRU(NA)} ) )", S.steps,
               infra=False)


def YG(g="g"):
    return ("an", ("br", W0, "|=n", g), ("not", ("br", "T", "|-n", g)))


EG = f"E. g e. Sentn {R(YG())}"


def truelem():
    S = Steps()
    NA = "( FNeg ` A )"
    X = f"( -. T |-n A /\\ -. T |-n {NA} )"
    P = f"( A e. Sentn /\\ {X} )"
    c = Ctx(S, P)
    c.add("as", "simpl", "", "A e. Sentn")
    c.add("n", "simpr", "", X)
    c.add("n1", "simpld", c.get("n"), "-. T |-n A")
    c.add("n2", "simprd", c.get("n"), f"-. T |-n {NA}")
    c.thm("em", "godel1em", ["as"], f"( A e. Sentn -> ( {TRU('A')} \\/ "
          f"{TRU(NA)} ) )", f"( {TRU('A')} \\/ {TRU(NA)} )")
    c.thm("ns", "godel1sneg", ["as"], f"( A e. Sentn -> {NA} e. Sentn )",
          f"{NA} e. Sentn")
    cases = []
    for V, mem, nk in (("A", "as", "n1"), (NA, "ns", "n2")):
        cc = c.ext(TRU(V), "tv")
        cc.pair("pr", "tv", nk)
        t1, h = S.eqv("g", V, YG())
        r = S.add("rspcev", h, f"( ( {V} e. Sentn /\\ {R(t1)} ) -> {EG} )")
        q = S.add("syl2anc", f"{cc.get(mem)} {cc.get('pr')} {r}",
                  f"( {cc.s} -> {EG} )")
        cases.append(S.add("ex", q, f"( {P} -> ( {TRU(V)} -> {EG} ) )"))
    j = S.add("jaod", f"{cases[0]} {cases[1]}")
    S.add("mpd", f"{c.get('em')} {j}")
    return thm("godel1truelem", "If neither a sentence nor its negation is "
               "provable from ` T ` , then some true sentence is not "
               "provable from ` T ` , by ~ godel1em .",
               f"( {P} -> {EG} )", S.steps, infra=False)


HT1 = (f"( R0n C_ T /\\ T C_ ( SForm ` 0 ) /\\ A. p e. T {W0} |=n p )")
K3 = "E. t e. PrimRec A. p e. NN0 ( t ` p ) = if ( p e. T , 1 , 0 )"


def true_thm():
    S = Steps()
    AS = "( ( 0 Sigma1n a /\\ ( FSh ` a ) = a ) /\\ T |-n a )"
    SND = f"A. a ( {AS} -> {TRU('a')} )"
    HT = f"( R0n C_ T /\\ T C_ ( SForm ` 0 ) /\\ {SND} )"
    TP = f"( T C_ ( SForm ` 0 ) /\\ A. p e. T {W0} |=n p )"
    s = S.add("prvnsnd", "", f"( ( {W0} e. SRing /\\ T C_ ( SForm ` 0 ) /\\ "
              f"A. p e. T {W0} |=n p ) -> ( T |-n a -> {TRU('a')} ) )")
    s = S.add("mp3an1", f"{S.add('nn0srg', '')} {s}",
              f"( {TP} -> ( T |-n a -> {TRU('a')} ) )")
    s3 = S.add("3simpc", "", f"( {HT1} -> {TP} )")
    s = S.add("syl", f"{s3} {s}")
    s = S.add("adantld", s, f"( {HT1} -> ( {AS} -> {TRU('a')} ) )")
    s = S.add("alrimiv", s, f"( {HT1} -> {SND} )")
    s7 = S.add("simp1", "", f"( {HT1} -> R0n C_ T )")
    s8 = S.add("simp2", "", f"( {HT1} -> T C_ ( SForm ` 0 ) )")
    s = S.add("3jca", f"{s7} {s8} {s}", f"( {HT1} -> {HT} )")
    s = S.add("anim1i", s, f"( ( {HT1} /\\ {K3} ) -> ( {HT} /\\ {K3} ) )")
    XG = "( -. T |-n g /\\ -. T |-n ( FNeg ` g ) )"
    XH = "( -. T |-n h /\\ -. T |-n ( FNeg ` h ) )"
    g1 = S.add("godel1", "", f"( ( {HT} /\\ {K3} ) -> E. g e. Sentn {XG} )")
    s = S.add("syl", f"{s} {g1}")
    i = S.add("id", "", "( g = h -> g = h )")
    t = ("an", ("not", ("br", "T", "|-n", "g")),
         ("not", ("br", "T", "|-n", ("fv", "FNeg", "g"))))
    t1, h = S.cong("g = h", t, {"g": ("h", i)})
    cb = S.add("cbvrexvw", h, f"( E. g e. Sentn {XG} <-> E. h e. Sentn {XH} )")
    s = S.add("sylib", f"{s} {cb}")
    lm = S.add("godel1truelem", "", f"( ( h e. Sentn /\\ {XH} ) -> {EG} )")
    lm = S.add("rexlimiva", lm, f"( E. h e. Sentn {XH} -> {EG} )")
    S.add("syl", f"{s} {lm}")
    return thm("godel1true", "A true theory that contains the axioms "
               "` R0n ` of R0 and is decidable (has a primitive recursive "
               "characteristic function) does not prove some true sentence.  "
               "It is sound by ~ prvnsnd , so ~ godel1 gives a sentence "
               "neither provable nor refutable, and that sentence or its "
               "negation is true by ~ godel1em .  The Lean theorem assumes "
               "only soundness on Sigma-1 sentences.",
               f"( ( {HT1} /\\ {K3} ) -> {EG} )", S.steps, infra=False,
               lean="exists__true__but__unprovable__sentence__of__sigma1sound",
               module=FIRST)


def truerz_thm():
    S = Steps()
    HR = HT1.replace("T", "R0n")
    KR = K3.replace("e. T", "e. R0n")
    ER = EG.replace("T |-n", "R0n |-n")
    a1 = S.add("ssid", "", "R0n C_ R0n")
    a2 = S.add("rznss", "", "R0n C_ ( SForm ` 0 )")
    a3 = S.add("rznmstd", "", f"A. p e. R0n {W0} |=n p")
    h = S.add("3pm3.2i", f"{a1} {a2} {a3}", HR)
    d = S.add("rzndecex", "", KR)
    t = S.add("godel1true", "", f"( ( {HR} /\\ {KR} ) -> {ER} )")
    S.add("mp2an", f"{h} {d} {t}")
    return thm("godel1truerz", "Some sentence true in the standard model "
               "is not provable from the axioms ` R0n ` of Cobham's theory "
               "R0.  This is ~ godel1true with ` T = R0n ` , which is true "
               "by ~ rznmstd and decidable by ~ rzndecex .", ER, S.steps,
               infra=False)


ALL += [fr_lemma(), sat_lemma(), sneg_lemma(), neg_lemma(), em_lemma(),
        truelem(), true_thm(), truerz_thm()]


# ---------------------------------------------------------------------------
# Tarski's undefinability of truth.
# ---------------------------------------------------------------------------

def SUB(A, K):
    return f"( 0 ( FSubst ` {A} ) ( Numn ` {K} ) )"


AR = f"( ( FRewn ` A ) ` ( BVar o. {Z} ) )"
XU = f"( Q /\\n {AR} )"
U = f"( E.n ` {XU} )"
ALLQ = (f"A. b e. {NM} ( b {SAT('Q')} {Z} <-> ( b ` 1 ) G ( b ` 0 ) )")
ALLQT = ("ral", "b", NM, ("bi", ("br", "b", SATT("Q"), Z),
                          ("br", ("fv", "b", "1"), "G", ("fv", "b", "0"))))
AH = "( A e. ( SForm ` 1 ) /\\ ( FSh ` A ) = A )"
DGT = ("ral", "n", "( SForm ` 1 )", ("eq", ("fv", "G", "n"), (
    "fv", "FNeg", ("ov", "0", ("fv", "FSubst", "n"), ("fv", "Numn", "n")))))
DG = R(DGT)
ALLST = ("ral", "s", "Sentn", ("bi", ("br", W0, "|=n", (
    "ov", "0", ("fv", "FSubst", "A"), ("fv", "Numn", "s"))),
    ("br", W0, "|=n", "s")))
ALLS = R(ALLST)


def a1(c, key, ref, formula):
    """Adds a closed theorem as a fact of the context."""
    return c.add(key, "a1i", c.S.add(ref, "", formula), formula)


def sent_lemma():
    S = Steps()
    P = "( A e. ( SForm ` 1 ) /\\ ( FSh ` A ) = A /\\ K e. NN0 )"
    S1 = SUB("A", "K")
    c = Ctx(S, P)
    c.add("sA", "simp1", "", "A e. ( SForm ` 1 )")
    c.add("fA", "simp2", "", "( FSh ` A ) = A")
    c.add("k", "simp3", "", "K e. NN0")
    a1(c, "z0", "0nn0", "0 e. NN0")
    a1(c, "o0", "1nn0", "1 e. NN0")
    NK = "( Numn ` K )"
    c.thm("n0", "numnsterm", ["k", "z0"], f"( ( K e. NN0 /\\ 0 e. NN0 ) -> "
          f"{NK} e. ( STerm ` 0 ) )", f"{NK} e. ( STerm ` 0 )")
    c.thm("n1", "numnsterm", ["k", "o0"], f"( ( K e. NN0 /\\ 1 e. NN0 ) -> "
          f"{NK} e. ( STerm ` 1 ) )", f"{NK} e. ( STerm ` 1 )")
    e = S.add("fveq2i", S.add("0p1e1", ""),
              "( SForm ` ( 0 + 1 ) ) = ( SForm ` 1 )")
    c.add("sA1", "eleqtrrdi", f"{c.get('sA')} {e}",
          "A e. ( SForm ` ( 0 + 1 ) )")
    c.thm("lw", "sformopsubstlw", ["sA1", "n0"],
          f"( ( A e. ( SForm ` ( 0 + 1 ) ) /\\ {NK} e. ( STerm ` 0 ) ) -> "
          f"{S1} e. ( SForm ` 0 ) )", f"{S1} e. ( SForm ` 0 )")
    Y = f"( 0 ( FSubst ` ( FSh ` A ) ) ( TSh ` {NK} ) )"
    c.thm("sh", "sformopshsubst", ["sA", "n1", "z0"],
          f"( ( A e. ( SForm ` 1 ) /\\ {NK} e. ( STerm ` 1 ) /\\ 0 e. NN0 "
          f") -> ( FSh ` {S1} ) = {Y} )", f"( FSh ` {S1} ) = {Y}")
    c.thm("nt", "numntsh", ["k"], f"( K e. NN0 -> ( TSh ` {NK} ) = {NK} )",
          f"( TSh ` {NK} ) = {NK}")
    t = ("ov", "0", ("fv", "FSubst", "( FSh ` A )"), f"( TSh ` {NK} )")
    _, cg = S.cong(P, t, {"( FSh ` A )": ("A", c.get("fA")),
                          f"( TSh ` {NK} )": (NK, c.get("nt"))})
    c.put("cg", f"{Y} = {S1}", cg)
    c.add("e", "eqtrd", c.g("sh", "cg"), f"( FSh ` {S1} ) = {S1}")
    a1(c, "rz", "rznsentel", f"( {S1} e. Sentn <-> ( {S1} e. ( SForm ` 0 "
       f") /\\ ( FSh ` {S1} ) = {S1} ) )")
    c.add("fin", "mpbir2and", c.g("lw", "e", "rz"), f"{S1} e. Sentn")
    return thm("tarskisent", "The instance of a semiformula of level one "
               "without free variables at a numeral is a sentence, by "
               "~ sformopsubstlw , ~ sformopshsubst and ~ numntsh .",
               f"( {P} -> {S1} e. Sentn )", S.steps)


def res_lemma():
    S = Steps()
    MS = f"( B e. {NM} /\\ C e. {NM} /\\ F e. {NM} )"
    P = f"( A e. ( SForm ` 1 ) /\\ {MS} /\\ ( B ` 0 ) = ( C ` 0 ) )"
    c = Ctx(S, P)
    c.add("sA", "simp1", "", "A e. ( SForm ` 1 )")
    c.add("m", "simp2", "", MS)
    c.add("e0", "simp3", "", "( B ` 0 ) = ( C ` 0 )")
    sm = S.add("stdnmap", "", f"{NM} = {M}")
    for X, ref in zip("BCF", ("simp1d", "simp2d", "simp3d")):
        c.add(X + "n", ref, c.get("m"), f"{X} e. {NM}")
        c.add(X + "m", "eleqtrdi", f"{c.get(X + 'n')} {sm}", f"{X} e. {M}")
    a1(c, "z0", "0nn0", "0 e. NN0")
    for X in "BC":
        c.thm(X + "f", "elmapi", [X + "n"], f"( {X} e. {NM} -> {X} : NN0 "
              "--> NN0 )", f"{X} : NN0 --> NN0")
        c.thm(X + "fn", "ffn", [X + "f"], f"( {X} : NN0 --> NN0 -> {X} Fn "
              "NN0 )", f"{X} Fn NN0")
        c.thm("r" + X, "fnressn", [X + "fn", "z0"],
              f"( ( {X} Fn NN0 /\\ 0 e. NN0 ) -> ( {X} |` {{ 0 }} ) = "
              f"{{ <. 0 , ( {X} ` 0 ) >. }} )",
              f"( {X} |` {{ 0 }} ) = {{ <. 0 , ( {X} ` 0 ) >. }}")
    c.add("op", "opeq2d", c.get("e0"),
          "<. 0 , ( B ` 0 ) >. = <. 0 , ( C ` 0 ) >.")
    c.add("sn", "sneqd", c.get("op"),
          "{ <. 0 , ( B ` 0 ) >. } = { <. 0 , ( C ` 0 ) >. }")
    c.add("e1", "eqtrd", c.g("rB", "sn"),
          "( B |` { 0 } ) = { <. 0 , ( C ` 0 ) >. }")
    c.add("e2", "eqtr4d", c.g("e1", "rC"), "( B |` { 0 } ) = ( C |` { 0 } )")
    fz = S.add("fzo01", "")
    rb = S.add("reseq2i", fz, "( B |` ( 0 ..^ 1 ) ) = ( B |` { 0 } )")
    rc = S.add("reseq2i", fz, "( C |` ( 0 ..^ 1 ) ) = ( C |` { 0 } )")
    RE = "( B |` ( 0 ..^ 1 ) ) = ( C |` ( 0 ..^ 1 ) )"
    c.add("re", "3eqtr4g", f"{c.get('e2')} {rb} {rc}", RE)
    a1(c, "w", "ovex", H)
    c.trip("BCF", "Bm", "Cm", "Fm")
    c.pair("mre", "BCF", "re")
    c.thm("fin", "satnireseq", ["w", "sA", "mre"],
          f"( ( {H} /\\ A e. ( SForm ` 1 ) /\\ ( ( B e. {M} /\\ C e. {M} "
          f"/\\ F e. {M} ) /\\ {RE} ) ) -> ( B {SAT('A')} F <-> C "
          f"{SAT('A')} F ) )", f"( B {SAT('A')} F <-> C {SAT('A')} F )")
    return thm("tarskires", "Satisfaction in the standard model of a "
               "semiformula of level one depends only on the value at ` 0 ` "
               "of the bound assignment, by ~ satnireseq .",
               f"( {P} -> ( B {SAT('A')} F <-> C {SAT('A')} F ) )", S.steps)


def inst_lemma():
    S = Steps()
    MS = f"( K e. NN0 /\\ B e. {NM} /\\ F e. {NM} )"
    P = f"( {AH} /\\ {MS} )"
    S1 = SUB("A", "K")
    NK = "( Numn ` K )"
    c = Ctx(S, P)
    c.add("a", "simpl", "", AH)
    c.add("sA", "simpld", c.get("a"), "A e. ( SForm ` 1 )")
    c.add("fA", "simprd", c.get("a"), "( FSh ` A ) = A")
    c.add("m", "simpr", "", MS)
    c.add("k", "simp1d", c.get("m"), "K e. NN0")
    c.add("Bn", "simp2d", c.get("m"), f"B e. {NM}")
    c.add("Fn", "simp3d", c.get("m"), f"F e. {NM}")
    sm = S.add("stdnmap", "", f"{NM} = {M}")
    for X in "BF":
        c.add(X + "m", "eleqtrdi", f"{c.get(X + 'n')} {sm}", f"{X} e. {M}")
    c.trip("aK", "sA", "fA", "k")
    c.thm("st", "tarskisent", ["aK"], f"( ( A e. ( SForm ` 1 ) /\\ ( FSh "
          f"` A ) = A /\\ K e. NN0 ) -> {S1} e. Sentn )", f"{S1} e. Sentn")
    c.pair("BFn", "Bn", "Fn")
    s1 = c.thm("s1", "godel1sat", ["st", "BFn"],
               f"( ( {S1} e. Sentn /\\ ( B e. {NM} /\\ F e. {NM} ) ) -> ( "
               f"{TRU(S1)} <-> B {SAT(S1)} F ) )",
               f"( {TRU(S1)} <-> B {SAT(S1)} F )")
    a1(c, "z0", "0nn0", "0 e. NN0")
    c.thm("n0", "numnsterm", ["k", "z0"], f"( ( K e. NN0 /\\ 0 e. NN0 ) -> "
          f"{NK} e. ( STerm ` 0 ) )", f"{NK} e. ( STerm ` 0 )")
    a1(c, "srg", "nn0srg", f"{W0} e. SRing")
    c.pair("BFm", "Bm", "Fm")
    c.pair("nBF", "n0", "BFm")
    V = TV("B", NK, "F")
    s2 = c.thm("s2", "satnssubst0", ["srg", "sA", "nBF"],
               f"( ( {W0} e. SRing /\\ A e. ( SForm ` 1 ) /\\ ( {NK} e. ( "
               f"STerm ` 0 ) /\\ ( B e. {M} /\\ F e. {M} ) ) ) -> ( B "
               f"{SAT(S1)} F <-> ( {V} Consn B ) {SAT('A')} F ) )",
               f"( B {SAT(S1)} F <-> ( {V} Consn B ) {SAT('A')} F )")
    c.pair("BFk", "BFn", "k")
    c.thm("nv", "stdnnumstd", ["BFk"],
          f"( ( ( B e. {NM} /\\ F e. {NM} ) /\\ K e. NN0 ) -> {V} = K )",
          f"{V} = K")
    c.add("cv", "oveq1d", c.get("nv"), f"( {V} Consn B ) = ( K Consn B )")
    s3 = c.add("br", "breq1d", c.get("cv"), f"( ( {V} Consn B ) {SAT('A')} "
               f"F <-> ( K Consn B ) {SAT('A')} F )")
    s = S.add("bitrd", f"{s1} {s2}")
    S.add("bitrd", f"{s} {s3}")
    return thm("tarskiinst", "The instance at the numeral of ` K ` of a "
               "semiformula ` A ` of level one without free variables is "
               "true in the standard model exactly when ` A ` is satisfied "
               "with ` K ` as the value of the bound variable 0.",
               f"( {P} -> ( {TRU(S1)} <-> ( K Consn B ) {SAT('A')} F ) )",
               S.steps)


def q_lemma():
    S = Steps()
    GQ = f"( G : NN0 --> NN0 /\\ {ALLQ} )"
    MS = f"( K e. NN0 /\\ B e. {NM} /\\ C e. NN0 )"
    P = f"( {GQ} /\\ {MS} )"
    KB = "( K Consn B )"
    D = f"( C Consn {KB} )"
    c = Ctx(S, P)
    c.add("gq", "simpl", "", GQ)
    c.add("gf", "simpld", c.get("gq"), "G : NN0 --> NN0")
    c.add("all", "simprd", c.get("gq"), ALLQ)
    c.add("m", "simpr", "", MS)
    c.add("k", "simp1d", c.get("m"), "K e. NN0")
    c.add("Bn", "simp2d", c.get("m"), f"B e. {NM}")
    c.add("Cn", "simp3d", c.get("m"), "C e. NN0")
    a1(c, "z0", "0nn0", "0 e. NN0")
    c.thm("kb", "consncl", ["k", "Bn"], f"( ( K e. NN0 /\\ B e. {NM} ) -> "
          f"{KB} e. {NM} )", f"{KB} e. {NM}")
    c.thm("d", "consncl", ["Cn", "kb"], f"( ( C e. NN0 /\\ {KB} e. {NM} ) "
          f"-> {D} e. {NM} )", f"{D} e. {NM}")
    s1, _ = gs.inst(c, c.get("all"), ALLQT, [(D, c.get("d"))])
    c.thm("d0", "consn0", ["Cn", "kb"], f"( ( C e. NN0 /\\ {KB} e. {NM} ) "
          f"-> ( {D} ` 0 ) = C )", f"( {D} ` 0 ) = C")
    c.trip("CKz", "Cn", "kb", "z0")
    c.thm("d1", "consnp1", ["CKz"], f"( ( C e. NN0 /\\ {KB} e. {NM} /\\ 0 "
          f"e. NN0 ) -> ( {D} ` ( 0 + 1 ) ) = ( {KB} ` 0 ) )",
          f"( {D} ` ( 0 + 1 ) ) = ( {KB} ` 0 )")
    p1 = S.add("fveq2i", S.add("0p1e1", ""),
               f"( {D} ` ( 0 + 1 ) ) = ( {D} ` 1 )")
    c.add("d1b", "eqtr3id", f"{p1} {c.get('d1')}",
          f"( {D} ` 1 ) = ( {KB} ` 0 )")
    c.thm("k0", "consn0", ["k", "Bn"], f"( ( K e. NN0 /\\ B e. {NM} ) -> "
          f"( {KB} ` 0 ) = K )", f"( {KB} ` 0 ) = K")
    c.add("d1c", "eqtrd", c.g("d1b", "k0"), f"( {D} ` 1 ) = K")
    s2 = c.add("br", "breq12d", c.g("d1c", "d0"),
               f"( ( {D} ` 1 ) G ( {D} ` 0 ) <-> K G C )")
    c.thm("gfn", "ffn", ["gf"], "( G : NN0 --> NN0 -> G Fn NN0 )",
          "G Fn NN0")
    s3 = c.thm("fb", "fnbrfvb", ["gfn", "k"], "( ( G Fn NN0 /\\ K e. NN0 ) "
               "-> ( ( G ` K ) = C <-> K G C ) )",
               "( ( G ` K ) = C <-> K G C )")
    s4 = a1(c, "ec", "eqcom", "( ( G ` K ) = C <-> C = ( G ` K ) )")
    s = chain(S, s1, s2, s3)
    S.add("bitrd", f"{s} {s4}")
    return thm("tarskiq", "A formula ` Q ` defining the graph of a function "
               "` G ` on the bound variables 1 and 0 holds for an "
               "assignment starting with ` C ` and ` K ` exactly when "
               "` C ` is the value of ` G ` at ` K ` .",
               f"( {P} -> ( {D} {SAT('Q')} {Z} <-> C = ( G ` K ) ) )",
               S.steps)


def zfacts(c):
    S = c.S
    l = S.add("lbfzo0", "", "( 0 e. ( 0 ..^ 2 ) <-> 2 e. NN )")
    z2 = S.add("mpbir", f"{S.add('2nn', '')} {l}", "0 e. ( 0 ..^ 2 )")
    f2 = S.add("fconst6g", "", f"( 0 e. ( 0 ..^ 2 ) -> {Z} : NN0 --> ( 0 "
               "..^ 2 ) )")
    f2 = S.add("ax-mp", f"{z2} {f2}")
    c.add("zf", "a1i", f2, f"{Z} : NN0 --> ( 0 ..^ 2 )")
    fn = S.add("fconst6g", "", f"( 0 e. NN0 -> {Z} : NN0 --> NN0 )")
    fn = S.add("ax-mp", f"{S.add('0nn0', '')} {fn}")
    c.add("zn", "a1i", fn, f"{Z} : NN0 --> NN0")


def rn_lemma():
    S = Steps()
    P = AH
    BZ = f"( BVar o. {Z} )"
    c = Ctx(S, P)
    c.add("sA", "simpl", "", "A e. ( SForm ` 1 )")
    c.add("fA", "simpr", "", "( FSh ` A ) = A")
    zfacts(c)
    c.thm("bv", "sigma1rbvf", ["zf"], f"( {Z} : NN0 --> ( 0 ..^ 2 ) -> "
          f"{BZ} : NN0 --> ( STerm ` 2 ) )", f"{BZ} : NN0 --> ( STerm ` 2 )")
    c.thm("cl", "frewncl", ["sA", "bv"], f"( ( A e. ( SForm ` 1 ) /\\ {BZ} "
          f": NN0 --> ( STerm ` 2 ) ) -> {AR} e. ( SForm ` 2 ) )",
          f"{AR} e. ( SForm ` 2 )")
    Y = f"( ( FRewn ` ( FSh ` A ) ) ` ( TSh o. {BZ} ) )"
    c.thm("xf", "frewnxfsh", ["sA", "bv"], f"( ( A e. ( SForm ` 1 ) /\\ "
          f"{BZ} : NN0 --> ( STerm ` 2 ) ) -> ( FSh ` {AR} ) = {Y} )",
          f"( FSh ` {AR} ) = {Y}")
    c.thm("tb", "sigma1rtshbv", ["zn"], f"( {Z} : NN0 --> NN0 -> ( TSh o. "
          f"{BZ} ) = {BZ} )", f"( TSh o. {BZ} ) = {BZ}")
    t = ("fv", ("fv", "FRewn", "( FSh ` A )"), f"( TSh o. {BZ} )")
    _, cg = S.cong(P, t, {"( FSh ` A )": ("A", c.get("fA")),
                          f"( TSh o. {BZ} )": (BZ, c.get("tb"))})
    c.put("cg", f"{Y} = {AR}", cg)
    c.add("e", "eqtrd", c.g("xf", "cg"), f"( FSh ` {AR} ) = {AR}")
    c.pair("fin", "cl", "e")
    return thm("tarskirn", "Renaming every bound variable of a semiformula "
               "of level one to the bound variable 0 gives a semiformula of "
               "level two, and it keeps the absence of free variables, by "
               "~ frewncl , ~ frewnxfsh and ~ sigma1rtshbv .",
               f"( {P} -> ( {AR} e. ( SForm ` 2 ) /\\ ( FSh ` {AR} ) = {AR} "
               f") )", S.steps)


def t_lemma():
    S = Steps()
    MS = f"( C e. NN0 /\\ D e. {NM} )"
    P = f"( {AH} /\\ {MS} )"
    CD = "( C Consn D )"
    KC = "( NN0 X. { C } )"
    S1 = SUB("A", "C")
    c = Ctx(S, P)
    c.add("a", "simpl", "", AH)
    c.add("sA", "simpld", c.get("a"), "A e. ( SForm ` 1 )")
    c.add("m", "simpr", "", MS)
    c.add("Cn", "simpld", c.get("m"), "C e. NN0")
    c.add("Dn", "simprd", c.get("m"), f"D e. {NM}")
    zfacts(c)
    a1(c, "z0", "0nn0", "0 e. NN0")
    a1(c, "zz", "rzntasg", f"{Z} e. {NM}")
    c.thm("cd", "consncl", ["Cn", "Dn"], f"( ( C e. NN0 /\\ D e. {NM} ) -> "
          f"{CD} e. {NM} )", f"{CD} e. {NM}")
    c.pair("cdz", "cd", "zz")
    s1 = c.thm("sr", "sigma1rsatren", ["zf", "sA", "cdz"],
               f"( ( {Z} : NN0 --> ( 0 ..^ 2 ) /\\ A e. ( SForm ` 1 ) /\\ ( "
               f"{CD} e. {NM} /\\ {Z} e. {NM} ) ) -> ( {CD} {SAT(AR)} {Z} "
               f"<-> ( {CD} o. {Z} ) {SAT('A')} {Z} ) )",
               f"( {CD} {SAT(AR)} {Z} <-> ( {CD} o. {Z} ) {SAT('A')} {Z} )")
    c.thm("cdf", "elmapi", ["cd"], f"( {CD} e. {NM} -> {CD} : NN0 --> NN0 "
          ")", f"{CD} : NN0 --> NN0")
    c.thm("cdfn", "ffn", ["cdf"], f"( {CD} : NN0 --> NN0 -> {CD} Fn NN0 )",
          f"{CD} Fn NN0")
    c.thm("fc", "fcoconst", ["cdfn", "z0"], f"( ( {CD} Fn NN0 /\\ 0 e. NN0 "
          f") -> ( {CD} o. {Z} ) = ( NN0 X. {{ ( {CD} ` 0 ) }} ) )",
          f"( {CD} o. {Z} ) = ( NN0 X. {{ ( {CD} ` 0 ) }} )")
    c.thm("c0", "consn0", ["Cn", "Dn"], f"( ( C e. NN0 /\\ D e. {NM} ) -> "
          f"( {CD} ` 0 ) = C )", f"( {CD} ` 0 ) = C")
    c.add("sn", "sneqd", c.get("c0"), f"{{ ( {CD} ` 0 ) }} = {{ C }}")
    c.add("xp", "xpeq2d", c.get("sn"),
          f"( NN0 X. {{ ( {CD} ` 0 ) }} ) = {KC}")
    c.add("e", "eqtrd", c.g("fc", "xp"), f"( {CD} o. {Z} ) = {KC}")
    s2 = c.add("b1", "breq1d", c.get("e"), f"( ( {CD} o. {Z} ) {SAT('A')} "
               f"{Z} <-> {KC} {SAT('A')} {Z} )")
    c.thm("kcf", "fconst6g", ["Cn"], f"( C e. NN0 -> {KC} : NN0 --> NN0 )",
          f"{KC} : NN0 --> NN0")
    nx = S.add("nn0ex", "")
    el = S.add("elmap", f"{nx} {nx}", f"( {KC} e. {NM} <-> {KC} : NN0 --> "
               "NN0 )")
    c.add("kc", "sylibr", f"{c.get('kcf')} {el}", f"{KC} e. {NM}")
    c.thm("v0", "fvconst2g", ["Cn", "z0"], f"( ( C e. NN0 /\\ 0 e. NN0 ) "
          f"-> ( {KC} ` 0 ) = C )", f"( {KC} ` 0 ) = C")
    c.add("v00", "eqtr4d", c.g("v0", "c0"), f"( {KC} ` 0 ) = ( {CD} ` 0 )")
    c.trip("kcz", "kc", "cd", "zz")
    s3 = c.thm("rs", "tarskires", ["sA", "kcz", "v00"],
               f"( ( A e. ( SForm ` 1 ) /\\ ( {KC} e. {NM} /\\ {CD} e. {NM} "
               f"/\\ {Z} e. {NM} ) /\\ ( {KC} ` 0 ) = ( {CD} ` 0 ) ) -> ( "
               f"{KC} {SAT('A')} {Z} <-> {CD} {SAT('A')} {Z} ) )",
               f"( {KC} {SAT('A')} {Z} <-> {CD} {SAT('A')} {Z} )")
    c.trip("CDZ", "Cn", "Dn", "zz")
    s4 = c.thm("in", "tarskiinst", ["a", "CDZ"],
               f"( ( {AH} /\\ ( C e. NN0 /\\ D e. {NM} /\\ {Z} e. {NM} ) ) "
               f"-> ( {TRU(S1)} <-> {CD} {SAT('A')} {Z} ) )",
               f"( {TRU(S1)} <-> {CD} {SAT('A')} {Z} )")
    chain(S, s1, s2, s3, s4)
    return thm("tarskit", "The renamed semiformula ~ tarskirn holds for an "
               "assignment starting with ` C ` exactly when the instance of "
               "` A ` at the numeral of ` C ` is true in the standard model.",
               f"( {P} -> ( {CD} {SAT(AR)} {Z} <-> {TRU(S1)} ) )", S.steps)


def uf_lemma():
    S = Steps()
    QH2 = "( Q e. ( SForm ` 2 ) /\\ ( FSh ` Q ) = Q )"
    P = f"( {QH2} /\\ {AH} )"
    c = Ctx(S, P)
    c.add("q", "simpl", "", QH2)
    c.add("sQ", "simpld", c.get("q"), "Q e. ( SForm ` 2 )")
    c.add("fQ", "simprd", c.get("q"), "( FSh ` Q ) = Q")
    c.add("a", "simpr", "", AH)
    c.thm("rn", "tarskirn", ["a"], f"( {AH} -> ( {AR} e. ( SForm ` 2 ) /\\ "
          f"( FSh ` {AR} ) = {AR} ) )",
          f"( {AR} e. ( SForm ` 2 ) /\\ ( FSh ` {AR} ) = {AR} )")
    c.add("sR", "simpld", c.get("rn"), f"{AR} e. ( SForm ` 2 )")
    c.add("fR", "simprd", c.get("rn"), f"( FSh ` {AR} ) = {AR}")
    nn0sf(c, "sQ", "Q", "2", "Q0")
    nn0sf(c, "sR", AR, "2", "R0")
    c.add("hQ0", "eqeltrd", c.g("fQ", "Q0"), "( FSh ` Q ) e. NN0")
    c.add("hR0", "eqeltrd", c.g("fR", "R0"), f"( FSh ` {AR} ) e. NN0")
    a1(c, "two", "2nn0", "2 e. NN0")
    c.trip("tQR", "two", "Q0", "R0")
    c.thm("an", "sforman", ["tQR"], f"( ( 2 e. NN0 /\\ Q e. NN0 /\\ {AR} e. "
          f"NN0 ) -> ( {XU} e. ( SForm ` 2 ) <-> ( Q e. ( SForm ` 2 ) /\\ "
          f"{AR} e. ( SForm ` 2 ) ) ) )", f"( {XU} e. ( SForm ` 2 ) <-> ( Q "
          f"e. ( SForm ` 2 ) /\\ {AR} e. ( SForm ` 2 ) ) )")
    c.add("sX", "mpbir2and", c.g("sQ", "sR", "an"), f"{XU} e. ( SForm ` 2 )")
    nn0sf(c, "sX", XU, "2", "X0")
    e = S.add("fveq2i", S.add("1p1e2", ""),
              "( SForm ` ( 1 + 1 ) ) = ( SForm ` 2 )")
    c.add("sX1", "eleqtrrdi", f"{c.get('sX')} {e}",
          f"{XU} e. ( SForm ` ( 1 + 1 ) )")
    a1(c, "one", "1nn0", "1 e. NN0")
    c.thm("ex", "sformexn", ["one", "X0"], f"( ( 1 e. NN0 /\\ {XU} e. NN0 ) "
          f"-> ( {U} e. ( SForm ` 1 ) <-> {XU} e. ( SForm ` ( 1 + 1 ) ) ) )",
          f"( {U} e. ( SForm ` 1 ) <-> {XU} e. ( SForm ` ( 1 + 1 ) ) )")
    c.add("sU", "mpbird", c.g("sX1", "ex"), f"{U} e. ( SForm ` 1 )")
    c.pair("QR", "Q0", "R0")
    c.pair("hQR", "hQ0", "hR0")
    Y = f"( ( FSh ` Q ) /\\n ( FSh ` {AR} ) )"
    c.thm("fa", "fshan", ["QR", "hQR"], f"( ( ( Q e. NN0 /\\ {AR} e. NN0 ) "
          f"/\\ ( ( FSh ` Q ) e. NN0 /\\ ( FSh ` {AR} ) e. NN0 ) ) -> ( FSh "
          f"` {XU} ) = {Y} )", f"( FSh ` {XU} ) = {Y}")
    c.add("fb", "oveq12d", c.g("fQ", "fR"), f"{Y} = {XU}")
    c.add("fX", "eqtrd", c.g("fa", "fb"), f"( FSh ` {XU} ) = {XU}")
    c.add("hX0", "eqeltrd", c.g("fX", "X0"), f"( FSh ` {XU} ) e. NN0")
    c.thm("fe", "fshex", ["X0", "hX0"], f"( ( {XU} e. NN0 /\\ ( FSh ` {XU} "
          f") e. NN0 ) -> ( FSh ` {U} ) = ( E.n ` ( FSh ` {XU} ) ) )",
          f"( FSh ` {U} ) = ( E.n ` ( FSh ` {XU} ) )")
    c.add("ff", "fveq2d", c.get("fX"), f"( E.n ` ( FSh ` {XU} ) ) = {U}")
    c.add("fU", "eqtrd", c.g("fe", "ff"), f"( FSh ` {U} ) = {U}")
    c.pair("fin", "sU", "fU")
    return thm("tarskiuf", "The existential quantification of the "
               "conjunction of a formula ` Q ` of level two and the renamed "
               "formula of ~ tarskirn is a semiformula of level one without "
               "free variables.",
               f"( {P} -> ( {U} e. ( SForm ` 1 ) /\\ ( FSh ` {U} ) = {U} ) )",
               S.steps)


def u_lemma():
    S = Steps()
    GH = f"( G : NN0 --> NN0 /\\ ( Q e. ( SForm ` 2 ) /\\ {ALLQ} ) )"
    MS = f"( K e. NN0 /\\ B e. {NM} )"
    P = f"( {GH} /\\ {AH} /\\ {MS} )"
    KB = "( K Consn B )"
    GK = "( G ` K )"
    c = Ctx(S, P)
    c.add("h1", "simp1", "", GH)
    c.add("gf", "simpld", c.get("h1"), "G : NN0 --> NN0")
    c.add("qq", "simprd", c.get("h1"), f"( Q e. ( SForm ` 2 ) /\\ {ALLQ} )")
    c.add("sQ", "simpld", c.get("qq"), "Q e. ( SForm ` 2 )")
    c.add("all", "simprd", c.get("qq"), ALLQ)
    c.add("a", "simp2", "", AH)
    c.add("m", "simp3", "", MS)
    c.add("k", "simpld", c.get("m"), "K e. NN0")
    c.add("Bn", "simprd", c.get("m"), f"B e. {NM}")
    c.thm("rn", "tarskirn", ["a"], f"( {AH} -> ( {AR} e. ( SForm ` 2 ) /\\ "
          f"( FSh ` {AR} ) = {AR} ) )",
          f"( {AR} e. ( SForm ` 2 ) /\\ ( FSh ` {AR} ) = {AR} )")
    c.add("sR", "simpld", c.get("rn"), f"{AR} e. ( SForm ` 2 )")
    nn0sf(c, "sQ", "Q", "2", "Q0")
    nn0sf(c, "sR", AR, "2", "R0")
    a1(c, "two", "2nn0", "2 e. NN0")
    c.trip("tQR", "two", "Q0", "R0")
    c.thm("an", "sforman", ["tQR"], f"( ( 2 e. NN0 /\\ Q e. NN0 /\\ {AR} e. "
          f"NN0 ) -> ( {XU} e. ( SForm ` 2 ) <-> ( Q e. ( SForm ` 2 ) /\\ "
          f"{AR} e. ( SForm ` 2 ) ) ) )", f"( {XU} e. ( SForm ` 2 ) <-> ( Q "
          f"e. ( SForm ` 2 ) /\\ {AR} e. ( SForm ` 2 ) ) )")
    c.add("sX", "mpbir2and", c.g("sQ", "sR", "an"), f"{XU} e. ( SForm ` 2 )")
    nn0sf(c, "sX", XU, "2", "X0")
    a1(c, "w", "ovex", H)
    c.thm("kb", "consncl", ["k", "Bn"], f"( ( K e. NN0 /\\ B e. {NM} ) -> "
          f"{KB} e. {NM} )", f"{KB} e. {NM}")
    a1(c, "zz", "rzntasg", f"{Z} e. {NM}")
    sm = S.add("stdnmap", "", f"{NM} = {M}")
    c.add("kbm", "eleqtrdi", f"{c.get('kb')} {sm}", f"{KB} e. {M}")
    c.add("zm", "eleqtrdi", f"{c.get('zz')} {sm}", f"{Z} e. {M}")
    c.pair("kbz", "kbm", "zm")
    body = f"( a Consn {KB} ) {SAT(XU)} {Z}"
    e1 = c.thm("e1", "satnexb", ["w", "X0"], f"( ( {H} /\\ {XU} e. NN0 ) -> "
               f"( {KB} {SAT(U)} {Z} <-> ( ( {KB} e. {M} /\\ {Z} e. {M} ) "
               f"/\\ E. a e. {BW} {body} ) ) )", f"( {KB} {SAT(U)} {Z} <-> "
               f"( ( {KB} e. {M} /\\ {Z} e. {M} ) /\\ E. a e. {BW} {body} ) )")
    l1 = drop(c, e1, "kbz", f"E. a e. {BW} {body}")
    rq = S.add("rexeqi", S.add("stdnbas", ""), f"( E. a e. NN0 {body} <-> "
               f"E. a e. {BW} {body} )")
    l2 = S.add("a1i", rq, f"( {P} -> ( E. a e. NN0 {body} <-> E. a e. {BW} "
               f"{body} ) )")
    l12 = S.add("bitr4d", f"{l1} {l2}")
    ca = c.ext("a e. NN0", "an0")
    AKB = f"( a Consn {KB} )"
    TA = TRU(SUB("A", "a"))
    ca.trip("wQR", "w", "Q0", "R0")
    s1 = ca.thm("s1", "satnanb", ["wQR"], f"( ( {H} /\\ Q e. NN0 /\\ {AR} "
                f"e. NN0 ) -> ( {body} <-> ( {AKB} {SAT('Q')} {Z} /\\ {AKB} "
                f"{SAT(AR)} {Z} ) ) )", f"( {body} <-> ( {AKB} {SAT('Q')} "
                f"{Z} /\\ {AKB} {SAT(AR)} {Z} ) )")
    ca.pair("gq", "gf", "all")
    ca.trip("kba", "k", "Bn", "an0")
    s2 = ca.thm("s2", "tarskiq", ["gq", "kba"],
                f"( ( ( G : NN0 --> NN0 /\\ {ALLQ} ) /\\ ( K e. NN0 /\\ B e. "
                f"{NM} /\\ a e. NN0 ) ) -> ( {AKB} {SAT('Q')} {Z} <-> a = "
                f"{GK} ) )", f"( {AKB} {SAT('Q')} {Z} <-> a = {GK} )")
    ca.pair("akb", "an0", "kb")
    s3 = ca.thm("s3", "tarskit", ["a", "akb"],
                f"( ( {AH} /\\ ( a e. NN0 /\\ {KB} e. {NM} ) ) -> ( {AKB} "
                f"{SAT(AR)} {Z} <-> {TA} ) )", f"( {AKB} {SAT(AR)} {Z} <-> "
                f"{TA} )")
    s23 = S.add("anbi12d", f"{s2} {s3}")
    inner = S.add("bitrd", f"{s1} {s23}")
    rb = S.add("rexbidva", inner, f"( {P} -> ( E. a e. NN0 {body} <-> E. a "
               f"e. NN0 ( a = {GK} /\\ {TA} ) ) )")
    c.thm("gk", "ffvelcdm", ["gf", "k"], f"( ( G : NN0 --> NN0 /\\ K e. "
          f"NN0 ) -> {GK} e. NN0 )", f"{GK} e. NN0")
    t = ("br", W0, "|=n", ("ov", "0", ("fv", "FSubst", "A"),
                           ("fv", "Numn", "a")))
    t1, h = S.eqv("a", GK, t)
    TG = TRU(SUB("A", GK))
    assert R(t1) == TG
    cq = S.add("ceqsrexv", h, f"( {GK} e. NN0 -> ( E. a e. NN0 ( a = {GK} "
               f"/\\ {TA} ) <-> {TG} ) )")
    l3 = S.add("syl", f"{c.get('gk')} {cq}")
    s = S.add("bitrd", f"{l12} {rb}")
    S.add("bitrd", f"{s} {l3}")
    return thm("tarskiu", "Semantics of the formula of ~ tarskiuf :  it "
               "holds for an assignment starting with ` K ` exactly when "
               "the instance of ` A ` at the numeral of ` ( G `` K ) ` is "
               "true in the standard model.",
               f"( {P} -> ( {KB} {SAT(U)} {Z} <-> {TG} ) )", S.steps)


GDH = f"( G : NN0 --> NN0 /\\ {DG} )"
QH = f"( ( 2 Sigma1n Q /\\ ( FSh ` Q ) = Q ) /\\ {ALLQ} )"


def diag_lemma():
    S = Steps()
    P = f"( {GDH} /\\ {QH} /\\ {AH} )"
    S0 = SUB(U, U)
    NS = f"( FNeg ` {S0} )"
    c = Ctx(S, P)
    c.add("h1", "simp1", "", GDH)
    c.add("gf", "simpld", c.get("h1"), "G : NN0 --> NN0")
    c.add("dg", "simprd", c.get("h1"), DG)
    c.add("q", "simp2", "", QH)
    c.add("q1", "simpld", c.get("q"), "( 2 Sigma1n Q /\\ ( FSh ` Q ) = Q )")
    c.add("all", "simprd", c.get("q"), ALLQ)
    c.add("sg", "simpld", c.get("q1"), "2 Sigma1n Q")
    c.add("fQ", "simprd", c.get("q1"), "( FSh ` Q ) = Q")
    c.add("a", "simp3", "", AH)
    c.thm("sg2", "sigma1nsf", ["sg"], "( 2 Sigma1n Q -> ( 2 e. NN0 /\\ Q e. "
          "( SForm ` 2 ) ) )", "( 2 e. NN0 /\\ Q e. ( SForm ` 2 ) )")
    c.add("sQ", "simprd", c.get("sg2"), "Q e. ( SForm ` 2 )")
    c.pair("qh2", "sQ", "fQ")
    UH = f"( {U} e. ( SForm ` 1 ) /\\ ( FSh ` {U} ) = {U} )"
    c.thm("uf", "tarskiuf", ["qh2", "a"], f"( ( ( Q e. ( SForm ` 2 ) /\\ ( "
          f"FSh ` Q ) = Q ) /\\ {AH} ) -> {UH} )", UH)
    c.add("sU", "simpld", c.get("uf"), f"{U} e. ( SForm ` 1 )")
    c.add("fU", "simprd", c.get("uf"), f"( FSh ` {U} ) = {U}")
    nn0sf(c, "sU", U, "1", "U0")
    c.trip("uuk", "sU", "fU", "U0")
    c.thm("st", "tarskisent", ["uuk"], f"( ( {U} e. ( SForm ` 1 ) /\\ ( FSh "
          f"` {U} ) = {U} /\\ {U} e. NN0 ) -> {S0} e. Sentn )",
          f"{S0} e. Sentn")
    a1(c, "zz", "rzntasg", f"{Z} e. {NM}")
    c.trip("uzz", "U0", "zz", "zz")
    UZ = f"( {U} Consn {Z} )"
    i1 = c.thm("i1", "tarskiinst", ["uf", "uzz"],
               f"( ( {UH} /\\ ( {U} e. NN0 /\\ {Z} e. {NM} /\\ {Z} e. {NM} ) "
               f") -> ( {TRU(S0)} <-> {UZ} {SAT(U)} {Z} ) )",
               f"( {TRU(S0)} <-> {UZ} {SAT(U)} {Z} )")
    c.pair("sQa", "sQ", "all")
    c.pair("gq", "gf", "sQa")
    c.pair("uz", "U0", "zz")
    GU = f"( G ` {U} )"
    i2 = c.thm("i2", "tarskiu", ["gq", "a", "uz"],
               f"( ( ( G : NN0 --> NN0 /\\ ( Q e. ( SForm ` 2 ) /\\ {ALLQ} ) "
               f") /\\ {AH} /\\ ( {U} e. NN0 /\\ {Z} e. {NM} ) ) -> ( {UZ} "
               f"{SAT(U)} {Z} <-> {TRU(SUB('A', GU))} ) )",
               f"( {UZ} {SAT(U)} {Z} <-> {TRU(SUB('A', GU))} )")
    gu, _ = gs.inst(c, c.get("dg"), DGT, [(U, c.get("sU"))])
    c.put("gu", f"{GU} = {NS}", gu)
    t = ("br", W0, "|=n", ("ov", "0", ("fv", "FSubst", "A"),
                           ("fv", "Numn", GU)))
    t1, i3 = S.cong(P, t, {GU: (NS, gu)})
    assert R(t1) == TRU(SUB("A", NS))
    c.thm("ns", "godel1sneg", ["st"], f"( {S0} e. Sentn -> {NS} e. Sentn )",
          f"{NS} e. Sentn")
    i5 = c.thm("i5", "godel1neg", ["st"], f"( {S0} e. Sentn -> ( {TRU(NS)} "
               f"<-> -. {TRU(S0)} ) )", f"( {TRU(NS)} <-> -. {TRU(S0)} )")
    ch = c.ext(ALLS, "h")
    i4, _ = gs.inst(ch, ch.get("h"), ALLST, [(NS, ch.get("ns"))])
    s = S.add("bitrd", f"{ch.get('i1')} {ch.get('i2')}")
    s = S.add("bitrd", f"{s} {S.add('adantr', i3, f'( {ch.s} -> ( {TRU(SUB(chr(65), GU))} <-> {TRU(SUB(chr(65), NS))} ) )')}")
    s = S.add("bitrd", f"{s} {i4}")
    s = S.add("bitrd", f"{s} {ch.get('i5')}")
    s = S.add("ex", s, f"( {P} -> ( {ALLS} -> ( {TRU(S0)} <-> -. "
              f"{TRU(S0)} ) ) )")
    pm = S.add("pm5.19", "", f"-. ( {TRU(S0)} <-> -. {TRU(S0)} )")
    pm = S.add("a1i", pm, f"( {P} -> -. ( {TRU(S0)} <-> -. {TRU(S0)} ) )")
    S.add("mtod", f"{pm} {s}")
    return thm("tarskidiag", "The diagonal argument of Tarski's theorem:  "
               "if ` G ` maps each semiformula ` n ` of level one to the "
               "negation of its instance at its own numeral and ` Q ` "
               "defines the graph of ` G ` , then no semiformula ` A ` of "
               "level one without free variables defines truth, since the "
               "instance of the formula of ~ tarskiu at its own numeral "
               "would be true exactly when it is not true.",
               f"( {P} -> -. {ALLS} )", S.steps)


def lem_tarski():
    S = Steps()
    GP = f"( G e. PrimRec /\\ {DG} )"
    P = f"( {GP} /\\ {AH} )"
    QHq = QH.replace("Q", "q")
    ALLQq = ALLQ.replace("Q", "q")
    c = Ctx(S, P)
    c.add("gp", "simpl", "", GP)
    c.add("g", "simpld", c.get("gp"), "G e. PrimRec")
    c.add("dg", "simprd", c.get("gp"), DG)
    c.add("a", "simpr", "", AH)
    c.thm("gf", "primrecf", ["g"], "( G e. PrimRec -> G : NN0 --> NN0 )",
          "G : NN0 --> NN0")
    ss = S.add("sigma1pprimrec", "", "PrimRec C_ Sigma1Rel")
    c.add("gs", "syl", f"{c.get('g')} {S.add('sseli', ss, '( G e. PrimRec -> G e. Sigma1Rel )')}",
          "G e. Sigma1Rel")
    pr = S.add("fzo0to2pr", "")
    i1 = S.add("eleqtrri", f"{S.add('prid2', S.add('1ex', ''), '1 e. { 0 , 1 }')} {pr}",
               "1 e. ( 0 ..^ 2 )")
    i0 = S.add("eleqtrri", f"{S.add('prid1', S.add('c0ex', ''), '0 e. { 0 , 1 }')} {pr}",
               "0 e. ( 0 ..^ 2 )")
    ii = S.add("pm3.2i", f"{i1} {i0}",
               "( 1 e. ( 0 ..^ 2 ) /\\ 0 e. ( 0 ..^ 2 ) )")
    c.add("ii", "a1i", ii, "( 1 e. ( 0 ..^ 2 ) /\\ 0 e. ( 0 ..^ 2 ) )")
    c.thm("mr", "sigma1mren", ["gs", "ii"],
          f"( ( G e. Sigma1Rel /\\ ( 1 e. ( 0 ..^ 2 ) /\\ 0 e. ( 0 ..^ 2 ) "
          f") ) -> E. q {QHq} )", f"E. q {QHq}")
    cq = c.ext(QHq, "qh")
    cq.pair("gd", "gf", "dg")
    d = cq.thm("d", "tarskidiag", ["gd", "qh", "a"],
               f"( ( {GDH} /\\ {QHq} /\\ {AH} ) -> -. {ALLS} )",
               f"-. {ALLS}")
    d = S.add("ex", d, f"( {P} -> ( {QHq} -> -. {ALLS} ) )")
    d = S.add("exlimdv", d, f"( {P} -> ( E. q {QHq} -> -. {ALLS} ) )")
    S.add("mpd", f"{c.get('mr')} {d}")
    assert ALLQq != ALLQ
    return thm("tarskilem", "Tarski's theorem for a given primitive "
               "recursive diagonal function ` G ` :  its graph is defined "
               "by a Sigma-1 formula by ~ sigma1mren , and ~ tarskidiag "
               "applies.", f"( {P} -> -. {ALLS} )", S.steps)


def tarski_thm():
    S = Steps()
    DGg = R(("ral", "n", "( SForm ` 1 )", ("eq", ("fv", "g", "n"),
                                           DGT[3][2])))
    GP = f"( g e. PrimRec /\\ {DGg} )"
    ALLSt = R(gs.Steps().eqv("A", "t", ALLST)[0])
    BODY = f"( ( FSh ` t ) = t /\\ {ALLSt} )"
    l = S.add("tarskilem", "", f"( ( {GP} /\\ ( t e. ( SForm ` 1 ) /\\ ( FSh "
              f"` t ) = t ) ) -> -. {ALLSt} )")
    l = S.add("expr", l, f"( ( {GP} /\\ t e. ( SForm ` 1 ) ) -> ( ( FSh ` t "
              f") = t -> -. {ALLSt} ) )")
    im = S.add("imnan", "", f"( ( ( FSh ` t ) = t -> -. {ALLSt} ) <-> -. "
               f"{BODY} )")
    l = S.add("sylib", f"{l} {im}")
    l = S.add("ralrimiva", l, f"( {GP} -> A. t e. ( SForm ` 1 ) -. {BODY} )")
    rn = S.add("ralnex", "", f"( A. t e. ( SForm ` 1 ) -. {BODY} <-> -. E. t "
               f"e. ( SForm ` 1 ) {BODY} )")
    l = S.add("sylib", f"{l} {rn}")
    l = S.add("rexlimiva", l, f"( E. g e. PrimRec {DGg} -> -. E. t e. ( "
              f"SForm ` 1 ) {BODY} )")
    pd = S.add("prsynfdiag", "", f"E. g e. PrimRec {DGg}")
    S.add("ax-mp", f"{pd} {l}")
    return thm("tarski", "Tarski's undefinability of truth:  no formula "
               "` t ` with one bound variable and no free variable defines "
               "truth in the standard model, that is, satisfies "
               "` ( CCfld |`s NN0 ) |=n ( 0 ( FSubst `` t ) ( Numn `` s ) ) "
               "<-> ( CCfld |`s NN0 ) |=n s ` for every sentence ` s ` .  "
               "The proof applies ~ tarskilem to the diagonal function "
               "~ prsynfdiag .",
               f"-. E. t e. ( SForm ` 1 ) {BODY}", S.steps, infra=False,
               lean="undefinability__of__truth", module=TARSKI)


ALL += [sent_lemma(), res_lemma(), inst_lemma(), q_lemma(), rn_lemma(),
        t_lemma(), uf_lemma(), u_lemma(), diag_lemma(), lem_tarski(),
        tarski_thm()]
