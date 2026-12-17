"""Substitution for free variables: ` TFRewn ` in term codes and ` FFRewn `
in formula codes.  Recursion equations, closure of semiterms and
semiformulas, negation, the shift ` FSh ` and the identity as special
cases, commutation with ` FSubst ` , composition, the lemma of the
universal rule of the sequent calculus, and the semantics.  The structure
follows agent_gre1.py and agent_gre2.py, which do the same for ` TRewn `
and ` FRewn ` ."""
import agent_gre1 as g1
import agent_gre2 as g2
import agent_gfsc as gf
import agent_gtcl as gt
from agent_gre1 import (Steps, FSteps, R, sub, res, numne, code, tapply,
                        mpo, frecs, TCTORS, TCL, TTAG, FCTORS, ctor, MAP,
                        TAG, FST, SND, ARG, CT, TAIL, inmap, GTB)

AUTHOR = "opus"
MOD = None
INFRA = ("Substitution for free variables corresponds to rewriting of free "
         "variables, Rew.rewrite, in the Foundation library for Lean.")
gf.LEM["consncl"] = ("( ( A e. X /\\ B e. ( X ^m NN0 ) ) -> ( A Consn B ) e. "
                     "( X ^m NN0 ) )")
ap = gf.ap
fv2 = gf.fv2
eqt = gt.eqt


def thm(label, text, concl, steps, dv=None):
    """Packs one theorem and registers its statement for ` ap ` ."""
    out = dict(label=label, lean=None, module=MOD, text=f"{text}  {INFRA}",
               hyps=[], concl=concl, steps=steps)
    if dv:
        out["dvlines"] = dv
    return g1.reg(out)


def thm2(label, text, concl, steps, dvars, bound):
    """Packs a theorem whose bound variables ` bound ` are distinct from
    each other and from the statement variables ` dvars ` ."""
    lines = []
    if bound:
        dv = " ".join(bound)
        lines = [f"$d {dv} {v} $." for v in dvars]
        if len(bound) > 1:
            lines.insert(0, f"$d {dv} $.")
    return thm(label, text, concl, steps, lines)


# Terms: ` TFRewn ` .

def tbody(s):
    return ("if", ("eq", CT, "1"), ("fv", s, ("fv", "CArg", "x")), TAIL)


DFT = f"|- TFRewn = ( s e. _V |-> {frecs(tbody('s'))} )"
TRS = "( TFRewn ` S )"
FRS = frecs(tbody("S"))
TDV = ["$d g s x $.", "$d g s x S $."]


def tfrewnfrecs():
    P = "S e. V"
    S = Steps()
    d = S.add("df-tfrewn", "", DFT)
    cs = "s = S"
    i = S.add("id", "", f"( {cs} -> {cs} )")
    C1, sc = S.cong(cs, tbody("s"), {"s": ("S", i)})
    me = S.add("mpoeq3dv", sc, f"( {cs} -> {mpo(tbody('s'))} = {mpo(C1)} )")
    r = S.add("eqidd", "", f"( {cs} -> < = < )")
    a = S.add("eqidd", "", f"( {cs} -> NN0 = NN0 )")
    fe = S.via("syl3anc", f"{r} {a} {me}", "frecseq123",
               f"( ( < = < /\\ NN0 = NN0 /\\ {mpo(tbody('s'))} = {mpo(C1)} ) "
               f"-> {frecs(tbody('s'))} = {FRS} )")
    sv = S.add("elex", "", f"( {P} -> S e. _V )")
    e = S.add("eqid", "", f"{FRS} = {FRS}")
    fn = S.add("nn0frecs1", e)
    nx = S.add("nn0ex", "")
    fx = S.add("fnex", "", f"( ( {FRS} Fn NN0 /\\ NN0 e. _V ) -> "
               f"{FRS} e. _V )")
    x = S.add("mp2an", f"{fn} {nx} {fx}")
    xe = S.add("a1i", x, f"( {P} -> {FRS} e. _V )")
    S.add("fvmptd3", f"{d} {fe} {sv} {xe}", f"( {P} -> {TRS} = {FRS} )")
    return thm("tfrewnfrecs", "The substitution ~ df-tfrewn of the terms "
               "` ( S `` i ) ` for the free variables in a term is a function "
               "defined by recursion over all smaller codes.",
               f"|- ( {P} -> {TRS} = {FRS} )", S.steps, TDV)


def tfrewnfn():
    P = "S e. V"
    S = Steps()
    fr = S.add("tfrewnfrecs", "", f"( {P} -> {TRS} = {FRS} )")
    e = S.add("eqid", "", f"{FRS} = {FRS}")
    fn = S.add("nn0frecs1", e)
    b = S.add("fneq1d", fr, f"( {P} -> ( {TRS} Fn NN0 <-> {FRS} Fn NN0 ) )")
    S.add("mpbiri", f"{fn} {b}")
    return thm("tfrewnfn", "The substitution ~ df-tfrewn for the free "
               "variables of a term is a function on ` NN0 ` .",
               f"|- ( {P} -> {TRS} Fn NN0 )", S.steps, TDV)


def tunfold(N, F=TRS, s="S"):
    return sub(tbody(s), {"x": N, "g": res(F, N)})


def tfrewnval():
    P = "( S e. V /\\ N e. NN0 )"
    S = Steps()
    sv = S.add("simpl", "", f"( {P} -> S e. V )")
    n = S.add("simpr", "", f"( {P} -> N e. NN0 )")
    fr = S.via("syl", sv, "tfrewnfrecs", f"( S e. V -> {TRS} = {FRS} )")
    a = S.add("fveq1d", fr, f"( {P} -> ( {TRS} ` N ) = ( {FRS} ` N ) )")
    e = S.add("eqid", "", f"{FRS} = {FRS}")
    G = mpo(tbody("S"))
    HF = res(FRS, "N")
    H = res(TRS, "N")
    b0 = S.add("nn0frecs2", e, f"( N e. NN0 -> ( {FRS} ` N ) = "
               f"( N {G} {HF} ) )")
    b = S.add("syl", f"{n} {b0}")
    frc = S.add("eqcomd", fr)
    r = S.add("reseq1d", frc, f"( {P} -> {HF} = {H} )")
    o = S.add("oveq2d", r, f"( {P} -> ( N {G} {HF} ) = ( N {G} {H} ) )")
    ctx = f"( x = N /\\ g = {H} )"
    sx = S.add("simpl", "", f"( {ctx} -> x = N )")
    sg = S.add("simpr", "", f"( {ctx} -> g = {H} )")
    D, cs = S.cong(ctx, tbody("S"), {"x": ("N", sx), "g": (H, sg)})
    assert R(D) == R(tunfold("N"))
    gi = S.add("eqid", "", f"{G} = {G}")
    ov = S.add("ovmpoga", f"{cs} {gi}",
               f"( ( N e. _V /\\ {H} e. _V /\\ {R(D)} e. _V ) -> "
               f"( N {G} {H} ) = {R(D)} )")
    nv = S.add("elexd", n)
    fx = S.add("fvex", "", f"{TRS} e. _V")
    hx = S.add("resex", fx, f"{H} e. _V")
    hv = S.add("a1i", hx, f"( {P} -> {H} e. _V )")
    dv = S.exists(P, D, {"N": nv})
    c = S.add("syl3anc", f"{nv} {hv} {dv} {ov}")
    e1 = S.add("eqtrd", f"{a} {b}")
    e2 = S.add("eqtrd", f"{e1} {o}")
    S.add("eqtrd", f"{e2} {c}")
    return thm("tfrewnval", "The value of the substitution ~ df-tfrewn for "
               "free variables at a code ` N ` , unfolded from its "
               "definition with ~ nn0frecs2 .",
               f"|- ( {P} -> ( {TRS} ` N ) = {R(D)} )", S.steps,
               TDV + ["$d g x N $."])


def tfrewnctor(c):
    N, vs, tag = TCTORS[c]
    P = "( " + " /\\ ".join(["S e. V"] + [f"{v} e. NN0" for v in vs]) + " )"
    if not vs:
        P = "S e. V"
    S = Steps()
    if vs:
        sels = ["simpl", "simpr"] if len(vs) == 1 else ["simp1", "simp2",
                                                        "simp3"]
        sv = S.add(sels[0], "", f"( {P} -> S e. V )")
        fs = {v: S.add(sels[i + 1], "", f"( {P} -> {v} e. NN0 )")
              for i, v in enumerate(vs)}
    else:
        sv = S.add("id", "", f"( {P} -> S e. V )")
        fs = {}
    n = tapply(S, P, fs, vs, TCL[c], f"{N} e. NN0")
    ts = tapply(S, P, fs, vs, TTAG[c], f"( CTag ` {N} ) = {tag}")
    E = tunfold(N)
    cur = S.via("syl2anc", f"{sv} {n}", "tfrewnval",
                f"( ( S e. V /\\ {N} e. NN0 ) -> ( {TRS} ` {N} ) = {R(E)} )")
    for cv in (1, 4, 5):
        if cv == tag:
            new = E[2]
            st = S.add("iftrued", ts, f"( {P} -> {R(E)} = {R(new)} )")
            cur = S.add("eqtrd", f"{cur} {st}")
            E = new
            break
        ne = S.add("eqnetrd", f"{ts} " + S.add(
            "a1i", numne(S, tag, cv), f"( {P} -> {tag} =/= {cv} )"))
        nn = S.add("neneqd", ne)
        new = E[3]
        st = S.add("iffalsed", nn, f"( {P} -> {R(E)} = {R(new)} )")
        cur = S.add("eqtrd", f"{cur} {st}")
        E = new
    H = res(TRS, N)
    if c in ("pln", "mun"):
        mp = {}
        for acc, v, gt_ in (("CFst", "A", "gt1"), ("CSnd", "B", "gt2")):
            key = f"( {H} ` ( {acc} ` {N} ) )"
            word = {"CFst": "fst", "CSnd": "snd"}[acc]
            a = tapply(S, P, fs, vs, f"tc{c}{word}", f"( {acc} ` {N} ) = {v}")
            h1 = S.add("fveq2d", a, f"( {P} -> {key} = ( {H} ` {v} ) )")
            lt = tapply(S, P, fs, vs, f"tc{c}{gt_}", f"{v} < {N}")
            h2 = S.via("syl3anc", f"{n} {fs[v]} {lt}", "nn0frecsres",
                       f"( ( {N} e. NN0 /\\ {v} e. NN0 /\\ {v} < {N} ) -> "
                       f"( {H} ` {v} ) = ( {TRS} ` {v} ) )")
            mp[key] = (f"( {TRS} ` {v} )", S.add("eqtrd", f"{h1} {h2}"))
        E2, s = S.cong(P, E, mp)
        cur = S.add("eqtrd", f"{cur} {s}")
        E = E2
    elif c == "fvar":
        key = f"( CArg ` {N} )"
        a = tapply(S, P, fs, vs, "tcfvararg", f"{key} = A")
        E2, s = S.cong(P, E, {key: ("A", a)})
        cur = S.add("eqtrd", f"{cur} {s}")
        E = E2
    concl = f"|- ( {P} -> ( {TRS} ` {N} ) = {R(E)} )"
    return thm(f"tfrewn{c}", TTEXT[c], concl, S.steps)


TTEXT = {
    "bvar": "Substitution ~ df-tfrewn for free variables leaves a bound "
            "variable unchanged.",
    "fvar": "Substitution ~ df-tfrewn for free variables replaces the free "
            "variable of number ` A ` by the term ` ( S `` A ) ` .",
    "zero": "Substitution ~ df-tfrewn for free variables leaves the constant "
            "zero unchanged.",
    "one": "Substitution ~ df-tfrewn for free variables leaves the constant "
           "one unchanged.",
    "pln": "Substitution ~ df-tfrewn for free variables in a sum substitutes "
           "in both summands.",
    "mun": "Substitution ~ df-tfrewn for free variables in a product "
           "substitutes in both factors.",
}


# Formulas: ` FFRewn ` .

def lift(s):
    return ("co", "TBSh", s)


def L(s):
    return R(lift(s))


def fchain(s):
    TR_ = ("fv", "TFRewn", s)
    atom = ("ov", ("fv", TR_, FST), "NPair", ("fv", TR_, SND))
    conn = ("ov", ("fv", ("fv", "g", FST), s), "NPair",
            ("fv", ("fv", "g", SND), s))
    quant = ("fv", ("fv", "g", ARG), lift(s))
    return ("if", ("br", TAG, "<", "4"), code(TAG, atom),
            ("if", ("br", TAG, "<", "6"), "x",
             ("if", ("br", TAG, "<", "8"), code(TAG, conn),
              ("if", ("br", TAG, "<", "; 1 0"), code(TAG, quant), "x"))))


FBODY = ("mpt", "s", MAP, fchain("s"))
DFF = f"|- FFRewn = frecs ( < , NN0 , ( x e. _V , g e. _V |-> {R(FBODY)} ) )"


def ffrewnfn():
    S = Steps()
    d = S.add("df-ffrewn", "", DFF)
    S.add("nn0frecs1", d)
    return thm("ffrewnfn", "The substitution ~ df-ffrewn for free variables "
               "is defined on all codes.", "|- FFRewn Fn NN0", S.steps,
               ["$d g s x $."])


def ffrewnval():
    H = res("FFRewn", "N")
    P0 = f"( x = N /\\ g = {H} )"
    S = Steps()
    sx = S.add("simpl", "", f"( {P0} -> x = N )")
    sg = S.add("simpr", "", f"( {P0} -> g = {H} )")
    D, sb = S.cong(P0, FBODY, {"x": ("N", sx), "g": (H, sg)})
    dd = S.add("df-ffrewn", "", DFF)
    v = S.add("nn0frecsval", f"{dd} {sb}",
              f"( ( N e. NN0 /\\ {R(D)} e. _V ) -> ( FFRewn ` N ) = {R(D)} )")
    mx = S.add("ovex", "", f"{MAP} e. _V")
    de = S.add("mptex", mx, f"{R(D)} e. _V")
    S.add("mpan2", f"{de} {v}")
    return thm("ffrewnval", "The value of the substitution ~ df-ffrewn for "
               "free variables at a code ` N ` , a function of the "
               "substitution ` s ` , unfolded from its definition with "
               "~ nn0frecsval .",
               f"|- ( N e. NN0 -> ( FFRewn ` N ) = {R(D)} )", S.steps,
               ["$d g s x $.", "$d g s x N $."])


def fsubE(N, s):
    return sub(fchain("s"), {"x": N, "g": res("FFRewn", N), "s": s})


def ffrewnlemval():
    P = f"( N e. NN0 /\\ S e. {MAP} )"
    S = Steps()
    n = S.add("simpl", "", f"( {P} -> N e. NN0 )")
    sm = S.add("simpr", "", f"( {P} -> S e. {MAP} )")
    D = sub(FBODY, {"x": "N", "g": res("FFRewn", "N")})
    v = S.via("syl", n, "ffrewnval",
              f"( N e. NN0 -> ( FFRewn ` N ) = {R(D)} )")
    C1 = f"( {P} /\\ s = S )"
    ss = S.add("simpr", "", f"( {C1} -> s = S )")
    E, se = S.cong(C1, D[3], {"s": ("S", ss)})
    assert R(E) == R(fsubE("N", "S"))
    nv = S.add("elexd", n)
    ex = S.exists(P, E, {"N": nv})
    S.add("fvmptd", f"{v} {se} {sm} {ex}")
    return thm("ffrewnlemval", "The value of ~ df-ffrewn at a code ` N ` "
               "and a substitution ` S ` .  Lemma for the equations of "
               "substitution for free variables at each formula "
               "constructor.",
               f"|- ( {P} -> ( ( FFRewn ` N ) ` S ) = {R(E)} )", S.steps,
               ["$d s N $.", "$d s S $."])


def fapp(x, s="S"):
    return f"( ( FFRewn ` {x} ) ` {s} )"


def tapp(x, s="S"):
    return f"( ( TFRewn ` {s} ) ` {x} )"


SM = f"S e. {MAP}"


def ffrewnctor(stem):
    tok, t, kind = FCTORS[stem]
    S = Steps()
    N0 = ctor(stem, "A", "B")
    AB = "( A e. NN0 /\\ B e. NN0 )"
    if kind == "atom":
        X, Y = tapp("A"), tapp("B")
    elif kind == "conn":
        X, Y = fapp("A"), fapp("B")
    elif kind == "quant":
        X = fapp("A", L("S"))
    XY = f"( {X} e. NN0 /\\ {Y} e. NN0 )" if kind in ("atom", "conn") \
        else None
    if kind == "const":
        P = SM
        sm = S.add("id", "", f"( {P} -> {SM} )")
        nn = S.a1(P, f"fc{stem}nn0", f"{N0} e. NN0")
    else:
        if kind == "quant":
            P = f"( {SM} /\\ A e. NN0 /\\ {X} e. NN0 )"
        else:
            P = f"( {SM} /\\ {AB} /\\ {XY} )"
        sm = S.add("simp1", "", f"( {P} -> {SM} )")
        ab = S.add("simp2", "", f"( {P} -> "
                   f"{'A e. NN0' if kind == 'quant' else AB} )")
        ex = S.add("simp3", "", f"( {P} -> "
                   f"{XY if XY else X + ' e. NN0'} )")
    ante = "A e. NN0" if kind == "quant" else AB

    def fact(name, stmt):
        if kind == "const":
            return S.a1(P, name, stmt)
        return S.via("syl", ab, name, f"( {ante} -> {stmt} )")

    if kind != "const":
        nn = fact(f"fc{stem}nn0", f"{N0} e. NN0")
    E = fsubE(N0, "S")
    lhs = fapp(N0)
    cur = S.via("syl2anc", f"{nn} {sm}", "ffrewnlemval",
                f"( ( {N0} e. NN0 /\\ {SM} ) -> {lhs} = {R(E)} )")
    TG = f"( CTag ` {N0} )"
    tageq = fact(f"fc{stem}tag", f"{TG} = {t}")
    lim = {"atom": "4", "const": "6", "conn": "8", "quant": "; 1 0"}[kind]
    nlim = {"const": "4", "conn": "6", "quant": "8"}.get(kind)
    while True:
        c = E[1][3]
        if c == lim:
            cnd = fact(f"fc{stem}taglt", f"{TG} < {c}")
            i = S.add("iftrued", cnd, f"( {P} -> {R(E)} = {R(E[2])} )")
            cur = S.add("eqtrd", f"{cur} {i}")
            E = E[2]
            break
        if c == nlim:
            cnd = fact(f"fc{stem}tagnlt", f"-. {TG} < {c}")
        else:
            br = S.add("breq1d", tageq,
                       f"( {P} -> ( {TG} < {c} <-> {t} < {c} ) )")
            r1 = S.add(f"{c}re", "")
            r2 = S.add(f"{t}re", "")
            ns = S.add("ltnsymi", f"{r1} {r2}",
                       f"( {c} < {t} -> -. {t} < {c} )")
            lt = S.add(f"{c}lt{t}", "")
            n = S.add("ax-mp", f"{lt} {ns}")
            n = S.add("a1i", n, f"( {P} -> -. {t} < {c} )")
            cnd = S.add("mtbird", f"{n} {br}")
        i = S.add("iffalsed", cnd, f"( {P} -> {R(E)} = {R(E[3])} )")
        cur = S.add("eqtrd", f"{cur} {i}")
        E = E[3]
    if kind == "const":
        rhs = N0
    else:
        m = {TG: (t, tageq)}
        H = res("FFRewn", N0)
        if kind == "atom":
            m[f"( CFst ` {N0} )"] = ("A", fact(f"fc{stem}fst",
                                               f"( CFst ` {N0} ) = A"))
            m[f"( CSnd ` {N0} )"] = ("B", fact(f"fc{stem}snd",
                                               f"( CSnd ` {N0} ) = B"))
        else:
            if kind == "conn":
                parts = (("CFst", "A", "fst", "lt1", "simpld"),
                         ("CSnd", "B", "snd", "lt2", "simprd"))
            else:
                parts = (("CArg", "A", "arg", "lt", None),)
            for pr, Z, sf, sl, sp in parts:
                pe = fact(f"fc{stem}{sf}", f"( {pr} ` {N0} ) = {Z}")
                h1 = S.add("fveq2d", pe, f"( {P} -> ( {H} ` ( {pr} ` "
                           f"{N0} ) ) = ( {H} ` {Z} ) )")
                zn = S.add(sp, ab) if sp else ab
                lt = fact(f"fc{stem}{sl}", f"{Z} < {N0}")
                h2 = S.via("syl3anc", f"{nn} {zn} {lt}", "nn0frecsres",
                           f"( ( {N0} e. NN0 /\\ {Z} e. NN0 /\\ {Z} < {N0} "
                           f") -> ( {H} ` {Z} ) = ( FFRewn ` {Z} ) )")
                m[f"( {H} ` ( {pr} ` {N0} ) )"] = (
                    f"( FFRewn ` {Z} )", S.add("eqtrd", f"{h1} {h2}"))
        new, l4 = S.cong(P, E, m)
        cur = S.add("eqtrd", f"{cur} {l4}")
        if kind == "quant":
            rhs = ctor(stem, X)
            cv = S.via("syl", ex, f"fc{stem}val",
                       f"( {X} e. NN0 -> {rhs} = {R(new)} )")
        else:
            rhs = ctor(stem, X, Y)
            cv = S.via("syl", ex, f"fc{stem}val",
                       f"( {XY} -> {rhs} = {R(new)} )")
        cur = S.add("eqtr4d", f"{cur} {cv}")
    return thm(f"ffrewn{stem}", FTEXT[stem],
               f"|- ( {P} -> {lhs} = {rhs} )", S.steps)


FTEXT = {
    "eq": "Substitution ~ df-ffrewn for free variables in an equation "
          "substitutes in both terms with ~ df-tfrewn .",
    "ne": "Substitution for free variables in a negated equation "
          "substitutes in both terms.",
    "lt": "Substitution for free variables in an order comparison "
          "substitutes in both terms.",
    "nlt": "Substitution for free variables in a negated order comparison "
           "substitutes in both terms.",
    "top": "Substitution ~ df-ffrewn for free variables leaves the true "
           "formula unchanged.",
    "bot": "Substitution ~ df-ffrewn for free variables leaves the false "
           "formula unchanged.",
    "an": "Substitution ~ df-ffrewn for free variables in a conjunction "
          "substitutes in both parts.",
    "or": "Substitution ~ df-ffrewn for free variables in a disjunction "
          "substitutes in both parts.",
    "al": "Substitution ~ df-ffrewn for free variables in a universal "
          "quantification substitutes in the body the terms with their "
          "bound variables shifted by ~ df-tbsh .",
    "ex": "Substitution ~ df-ffrewn for free variables in an existential "
          "quantification substitutes in the body the terms with their "
          "bound variables shifted by ~ df-tbsh .",
}
FSTEMS = ["eq", "ne", "lt", "nlt", "top", "bot", "an", "or", "al", "ex"]

PART12 = ([tfrewnfrecs(), tfrewnfn(), tfrewnval()]
          + [tfrewnctor(c) for c in TCTORS]
          + [ffrewnfn(), ffrewnval(), ffrewnlemval()]
          + [ffrewnctor(s) for s in FSTEMS])


# Substitutions of closed terms.

SF0 = "S : NN0 --> ( STerm ` 0 )"
FB = ["a", "b", "n", "p", "x", "y"]


def TF(x, s="S"):
    return f"( ( TFRewn ` {s} ) ` {x} )"


def FF(x, s="S"):
    return f"( ( FFRewn ` {x} ) ` {s} )"


def CO(f, g):
    return f"( {f} o. {g} )"


def FNG(x):
    return f"( FNeg ` {x} )"


def closed(S, c, sf="sf", F="S", tag=""):
    """Facts ` sx ` ( ` F e. _V ` ) and ` sM ` ( ` F e. ( NN0 ^m NN0 ) ` )
    from the fact ` sf ` stating ` F : NN0 --> ( STerm ` 0 ) ` ."""
    nx = S.a1(c.s, "nn0ex", "NN0 e. _V")
    ap(c, "fex", [sf, nx], key="sx" + tag, F=F, A="NN0",
       B="( STerm ` 0 )", C="_V")
    m0 = inmap(S, c, sf, F, M="0")
    ap(c, "frewnlemmap", [m0], key="sM" + tag, S=F, M="0")


def ffrewntbsh0():
    S = FSteps()
    c = gf.start(S, SF0, [("sf", SF0)])
    ss = S.a1(c.s, "stermss", "( STerm ` 0 ) C_ NN0")
    sn = ap(c, "fss", ["sf", ss], F="S", A="NN0", B="( STerm ` 0 )",
            C="NN0")
    f1 = ap(c, "fnfco", [S.a1(c.s, "tbshfn", "TBSh Fn NN0"), sn], F="TBSh",
            A="NN0", G="S", B="NN0")
    f2 = ap(c, "ffn", ["sf"], F="S", A="NN0", B="( STerm ` 0 )")
    ci = c.ext("x e. NN0")
    a = ap(ci, "fvco3", ["sf", "cond"], G="S", A="NN0", B="( STerm ` 0 )",
           C="x", F="TBSh")
    v = ap(ci, "ffvelcdm", ["sf", "cond"], F="S", A="NN0",
           B="( STerm ` 0 )", C="x")
    b = ap(ci, "eqthnptbsh", [v], A="( S ` x )")
    e = S.add("eqtrd", f"{a} {b}")
    S.add("eqfnfvd", f"{f1} {f2} {e}", f"( {SF0} -> {CO('TBSh', 'S')} = S )")
    return thm2("ffrewntbsh0", "Shifting the bound variables with ~ df-tbsh "
                "does not change a substitution of closed terms, by "
                "~ eqthnptbsh .  So for closed terms the substitution "
                "~ df-ffrewn keeps the same terms under quantifiers.",
                f"|- ( {SF0} -> {CO('TBSh', 'S')} = S )", S.steps, ["S"],
                ["x"])


def ffrewnq0(k, q):
    S = FSteps()
    X0 = f"{FF('A')} e. NN0"
    ph = f"( {SF0} /\\ A e. NN0 /\\ {X0} )"
    c = gf.start(S, ph, [("sf", SF0), ("a0", "A e. NN0"), ("x0", X0)])
    closed(S, c)
    tb = ap(c, "ffrewntbsh0", ["sf"])
    TBS = CO("TBSh", "S")
    e1 = S.cong(c.s, ("fv", ("fv", "FFRewn", "A"), TBS), {TBS: ("S", tb)})[1]
    x1 = S.add("eqeltrd", f"{e1} {c.get('x0')}")
    l = ap(c, f"ffrewn{k}", ["sM", "a0", x1], A="A")
    r = fv2(c, q, e1, FF("A", TBS), FF("A"))
    S.add("eqtrd", f"{l} {r}")
    word = "universal" if k == "al" else "existential"
    return thm(f"ffrewn{k}0", f"Substitution ~ df-ffrewn of closed terms "
               f"for free variables in a {word} quantification substitutes "
               "the same terms in the body, by ~ ffrewntbsh0 .",
               f"|- ( {ph} -> {FF(f'( {q} ` A )')} = ( {q} ` {FF('A')} ) )",
               S.steps)


def tfrewncl():
    S = FSteps()
    ph = f"( A e. ( STerm ` N ) /\\ {SF0} )"
    base = gf.start(S, ph, [("as", "A e. ( STerm ` N )"), ("sf", SF0)])
    ap(base, "stermdm", ["as"], key="n", A="A", N="N")
    closed(S, base)
    P = ("el", ("fv", "( TFRewn ` S )", "t"), "( STerm ` N )")

    def bv(c):
        e = ap(c, "tfrewnbvar", ["sx", "a0"], V="_V", A="a")
        b = ap(c, "stermbvar", ["n", "a0"], A="a")
        m = S.add("mpbird", f"{c.get('lt')} {b}")
        return S.add("eqeltrd", f"{e} {m}")

    def fv(c):
        e = ap(c, "tfrewnfvar", ["sx", "a0"], V="_V", A="a")
        v = ap(c, "ffvelcdm", ["sf", "a0"], F="S", A="NN0",
               B="( STerm ` 0 )", C="a")
        m = ap(c, "eqthnpstm", [v, "n"], A="( S ` a )")
        return S.add("eqeltrd", f"{e} {m}")

    def const(k):
        def f(c):
            e = ap(c, f"tfrewn{k}", ["sx"], V="_V")
            m = ap(c, f"sterm{k}", ["n"])
            return S.add("eqeltrd", f"{e} {m}")
        return f

    def op(k):
        def f(c):
            e = ap(c, f"tfrewn{k}", ["sx", "a0", "b0"], V="_V", A="a",
                   B="b")
            m = ap(c, f"sterm{k}cl", ["pa", "pb"], A=TF("a"), B=TF("b"))
            return S.add("eqeltrd", f"{e} {m}")
        return f

    cases = dict(bv=bv, fv=fv, zero=const("zero"), one=const("one"),
                 pln=op("pln"), mun=op("mun"))
    gt.induct(S, base, "N", P, cases, "A", base.get("as"))
    return thm2("tfrewncl", "Substitution ~ df-tfrewn of closed terms for "
                "the free variables of a semiterm with ` N ` bound variables "
                "gives a semiterm with ` N ` bound variables.  Proved by "
                "structural induction with ~ stermind .",
                f"|- ( {ph} -> {TF('A')} e. ( STerm ` N ) )", S.steps,
                ["A", "N", "S"], GTB)


def fbase(S, ph, keys):
    """Base context of a formula induction on ` A e. ( SForm ` N ) ` with a
    substitution ` S ` of closed terms."""
    base = gf.start(S, ph, keys)
    ap(base, "sfnegdm", ["fA"], key="nN", A="A", N="N")
    gf.fnn0(base, "A", "N", "fA", "A0")
    closed(S, base)
    return base


def ffrewncl():
    S = FSteps()
    ph = f"( A e. ( SForm ` N ) /\\ {SF0} )"
    base = fbase(S, ph, [("fA", "A e. ( SForm ` N )"), ("sf", SF0)])
    P = ("el", ("fv", ("fv", "FFRewn", "y"), "S"), ("fv", "SForm", "x"))
    I = gf.Ind(S, P)

    def atom(c, k, o):
        ts, t0 = [], []
        for v in ("a", "b"):
            ts.append(ap(c, "tfrewncl", ["s" + v, "sf"], A=v, N="n",
                         key="ts" + v))
            t0.append(gf.tnn0(c, TF(v), "n", "ts" + v, "t0" + v))
        e = ap(c, f"ffrewn{k}", ["sM", ["a0", "b0"], t0], A="a", B="b")
        m = ap(c, f"sform{k}", ["n0"] + t0, N="n", A=TF("a"), B=TF("b"))
        j = S.add("jca", " ".join(ts))
        return S.add("eqeltrd", f"{e} {S.add('mpbird', f'{j} {m}')}")

    def const(c, k, X):
        e = ap(c, f"ffrewn{k}", ["sM"])
        m = ap(c, f"sform{k}", ["n0"], N="n")
        return S.add("eqeltrd", f"{e} {m}")

    def bin_(c, k, o):
        t0 = [gf.fnn0(c, FF(v), "n", "p" + v, "x0" + v) for v in ("a", "b")]
        e = ap(c, f"ffrewn{k}", ["sM", ["a0", "b0"], t0], A="a", B="b")
        m = ap(c, f"sform{k}", ["n0"] + t0, N="n", A=FF("a"), B=FF("b"))
        j = S.add("jca", f"{c.get('pa')} {c.get('pb')}")
        return S.add("eqeltrd", f"{e} {S.add('mpbird', f'{j} {m}')}")

    def quant(c, k, q, sk):
        y0 = gf.fnn0(c, FF("a"), "( n + 1 )", "pa", "y0")
        e = ap(c, f"ffrewn{k}0", ["sf", "a0", y0], A="a")
        m = ap(c, f"sform{sk}", ["n0", y0], N="n", A=FF("a"))
        mb = S.add("mpbird", f"{c.get('pa')} {m}")
        return S.add("eqeltrd", f"{e} {mb}")

    I.run(base, dict(atom=atom, const=const, bin=bin_, quant=quant),
          "N", "A", "nN", "fA", "A0")
    return thm2("ffrewncl", "Substitution ~ df-ffrewn of closed terms for "
                "the free variables of a semiformula with ` N ` bound "
                "variables gives a semiformula with ` N ` bound variables.  "
                "Proved by structural induction with ~ sformind .",
                f"|- ( {ph} -> {FF('A')} e. ( SForm ` N ) )", S.steps,
                ["A", "N", "S"], FB)


NEG = g2.NEG
NEGC = g2.NEGC
NEGB = g2.NEGB
NEGQ = g2.NEGQ


def ffrewnneg():
    S = FSteps()
    ph = f"( A e. ( SForm ` N ) /\\ {SF0} )"
    base = fbase(S, ph, [("fA", "A e. ( SForm ` N )"), ("sf", SF0)])
    P = ("eq", ("fv", ("fv", "FFRewn", ("fv", "FNeg", "y")), "S"),
         ("fv", "FNeg", ("fv", ("fv", "FFRewn", "y"), "S")))
    I = gf.Ind(S, P)

    def lcong(d, X, new, step):
        return S.cong(d.s, ("fv", ("fv", "FFRewn", FNG(X)), "S"),
                      {FNG(X): (new, step)})[1]

    def atom(d, k, o):
        X = f"( a {o} b )"
        o2 = NEG[k]
        k2 = {v: kk for kk, v in gf.ATOMS}[o2]
        t0 = []
        for v in ("a", "b"):
            ap(d, "tfrewncl", ["s" + v, "sf"], key="tc" + v, A=v, N="n")
            t0.append(gf.tnn0(d, TF(v), "n", "tc" + v, "t0" + v))
        l1 = ap(d, f"fneg{k}", [["a0", "b0"]], A="a", B="b")
        l1 = lcong(d, X, f"( a {o2} b )", l1)
        l2 = ap(d, f"ffrewn{k2}", ["sM", ["a0", "b0"], t0], A="a", B="b")
        r1 = ap(d, f"ffrewn{k}", ["sM", ["a0", "b0"], t0], A="a", B="b")
        r1 = fv2(d, "FNeg", r1, FF(X), f"( {TF('a')} {o} {TF('b')} )")
        r2 = ap(d, f"fneg{k}", [t0], A=TF("a"), B=TF("b"))
        return S.add("eqtr4d", f"{eqt(S, l1, l2)} {eqt(S, r1, r2)}")

    def const(d, k, X):
        X2 = NEGC[k]
        k2 = {v: kk for kk, v in gf.CONSTS}[X2]
        l1 = lcong(d, X, X2, ap(d, f"fneg{k}", []))
        l2 = ap(d, f"ffrewn{k2}", ["sM"])
        r1 = fv2(d, "FNeg", ap(d, f"ffrewn{k}", ["sM"]), FF(X), X)
        r2 = ap(d, f"fneg{k}", [])
        return S.add("eqtr4d", f"{eqt(S, l1, l2)} {eqt(S, r1, r2)}")

    def bin_(d, k, o):
        X = f"( a {o} b )"
        o2 = NEGB[k]
        k2 = {v: kk for kk, v in gf.BINS}[o2]
        x0, g0, y0 = [], [], []
        for v in ("a", "b"):
            ap(d, "ffrewncl", ["f" + v, "sf"], key="x" + v, A=v, N="n")
            x0.append(gf.fnn0(d, FF(v), "n", "x" + v, "x0" + v))
            ap(d, "sfnegcl", ["f" + v], key="g" + v, A=v, N="n")
            g0.append(gf.fnn0(d, FNG(v), "n", "g" + v, "g0" + v))
            ap(d, "ffrewncl", ["g" + v, "sf"], key="y" + v, A=FNG(v), N="n")
            y0.append(gf.fnn0(d, FF(FNG(v)), "n", "y" + v, "y0" + v))
        l1 = ap(d, f"fneg{k}", [["a0", "b0"]], A="a", B="b")
        l1 = lcong(d, X, f"( {FNG('a')} {o2} {FNG('b')} )", l1)
        l2 = ap(d, f"ffrewn{k2}", ["sM", g0, y0], A=FNG("a"), B=FNG("b"))
        l3 = S.add("oveq12d", f"{d.get('pa')} {d.get('pb')}",
                   f"( {d.s} -> ( {FF(FNG('a'))} {o2} {FF(FNG('b'))} ) = "
                   f"( {FNG(FF('a'))} {o2} {FNG(FF('b'))} ) )")
        r1 = ap(d, f"ffrewn{k}", ["sM", ["a0", "b0"], x0], A="a", B="b")
        r1 = fv2(d, "FNeg", r1, FF(X), f"( {FF('a')} {o} {FF('b')} )")
        r2 = ap(d, f"fneg{k}", [x0], A=FF("a"), B=FF("b"))
        return S.add("eqtr4d", f"{eqt(S, l1, l2, l3)} {eqt(S, r1, r2)}")

    def quant(d, k, q, sk):
        X = f"( {q} ` a )"
        N1 = "( n + 1 )"
        k2, q2 = NEGQ[k]
        Y = FF("a")
        ap(d, "ffrewncl", ["fa", "sf"], key="ya", A="a", N=N1)
        y0 = gf.fnn0(d, Y, N1, "ya", "y0")
        ap(d, "sfnegcl", ["fa"], key="ga", A="a", N=N1)
        g0 = gf.fnn0(d, FNG("a"), N1, "ga", "g0")
        Y2 = FF(FNG("a"))
        ap(d, "ffrewncl", ["ga", "sf"], key="y2", A=FNG("a"), N=N1)
        y20 = gf.fnn0(d, Y2, N1, "y2", "y20")
        l1 = ap(d, f"fneg{k}", ["a0"], A="a")
        l1 = lcong(d, X, f"( {q2} ` {FNG('a')} )", l1)
        l2 = ap(d, f"ffrewn{k2}0", ["sf", g0, y20], A=FNG("a"))
        l3 = fv2(d, q2, d.get("pa"), Y2, FNG(Y))
        r1 = ap(d, f"ffrewn{k}0", ["sf", "a0", y0], A="a")
        r1 = fv2(d, "FNeg", r1, FF(X), f"( {q} ` {Y} )")
        r2 = ap(d, f"fneg{k}", [y0], A=Y)
        return S.add("eqtr4d", f"{eqt(S, l1, l2, l3)} {eqt(S, r1, r2)}")

    I.run(base, dict(atom=atom, const=const, bin=bin_, quant=quant),
          "N", "A", "nN", "fA", "A0")
    return thm2("ffrewnneg", "Substitution ~ df-ffrewn of closed terms for "
                "free variables commutes with the negation ~ df-fneg of a "
                "semiformula.  Proved by structural induction with "
                "~ sformind .",
                f"|- ( {ph} -> {FF(FNG('A'))} = {FNG(FF('A'))} )", S.steps,
                ["A", "N", "S"], FB)


PART3 = [ffrewntbsh0(), ffrewnq0("al", "A.n"), ffrewnq0("ex", "E.n"),
         tfrewncl(), ffrewncl(), ffrewnneg()]


# The shift of free variables as a substitution.

SH = "( k e. NN0 |-> ( FVar ` ( k + 1 ) ) )"
SHT = ("mpt", "k", "NN0", ("fv", "FVar", ("ov", "k", "+", "1")))


def ffrewnshf():
    S = FSteps()
    c = gt.Ctx(S, "k e. NN0")
    z = S.a1(c.s, "0nn0", "0 e. NN0")
    k1 = ap(c, "peano2nn0", [S.add("id", "", "( k e. NN0 -> k e. NN0 )")],
            N="k")
    v = ap(c, "stermfvar", [z, k1], N="0", A="( k + 1 )")
    e = S.add("eqid", "", f"{SH} = {SH}")
    S.add("fmpti", f"{e} {v}", f"{SH} : NN0 --> ( STerm ` 0 )")
    return thm("ffrewnshf", "The substitution of the free variable "
               "` i + 1 ` for the free variable ` i ` , which gives the "
               "shift ~ df-fsh as a substitution ~ df-ffrewn , is a "
               "substitution of closed terms.",
               f"|- {SH} : NN0 --> ( STerm ` 0 )", S.steps)


def ffrewnshval():
    S = FSteps()
    ph = "K e. NN0"
    new, h = S.eqv("k", "K", SHT[3])
    e = S.add("eqid", "", f"{SH} = {SH}")
    i = S.add("id", "", f"( {ph} -> {ph} )")
    x = S.add("fvexd", "", f"( {ph} -> {gf.R(new)} e. _V )")
    S.add("fvmptd3", f"{e} {h} {i} {x}",
          f"( {ph} -> ( {SH} ` K ) = {gf.R(new)} )")
    return thm("ffrewnshval", "The value of the substitution of "
               "~ ffrewnshf at ` K ` is the free variable ` K + 1 ` .",
               f"|- ( {ph} -> ( {SH} ` K ) = {gf.R(new)} )", S.steps,
               ["$d k K $."])


def shfacts(S, c):
    """Facts ` shf ` , ` sx ` , ` sM ` for the shift substitution."""
    c.put("shf", f"{SH} : NN0 --> ( STerm ` 0 )",
          S.a1(c.s, "ffrewnshf", f"{SH} : NN0 --> ( STerm ` 0 )"))
    closed(S, c, "shf", SH)


def tfrewntsh():
    S = FSteps()
    ph = "A e. ( STerm ` N )"
    base = gf.start(S, ph, [("as", ph)])
    ap(base, "stermdm", ["as"], key="n", A="A", N="N")
    shfacts(S, base)
    TP = f"( TFRewn ` {SH} )"
    P = ("eq", ("fv", "TSh", "t"), ("fv", TP, "t"))

    def bv(c):
        l = ap(c, "tshbvar", ["a0"], A="a")
        r = ap(c, "tfrewnbvar", ["sx", "a0"], S=SH, V="_V", A="a")
        return S.add("eqtr4d", f"{l} {r}")

    def fv(c):
        l = ap(c, "tshfvar", ["a0"], A="a")
        r1 = ap(c, "tfrewnfvar", ["sx", "a0"], S=SH, V="_V", A="a")
        r2 = ap(c, "ffrewnshval", ["a0"], K="a")
        return S.add("eqtr4d", f"{l} {eqt(S, r1, r2)}")

    def const(k):
        def f(c):
            l = ap(c, f"tsh{k}", [])
            r = ap(c, f"tfrewn{k}", ["sx"], S=SH, V="_V")
            return S.add("eqtr4d", f"{l} {r}")
        return f

    def op(k, o):
        def f(c):
            l1 = ap(c, f"tsh{k}", [["a0", "b0"]], A="a", B="b")
            l2 = S.add("oveq12d", f"{c.get('pa')} {c.get('pb')}",
                       f"( {c.s} -> ( ( TSh ` a ) {o} ( TSh ` b ) ) = "
                       f"( {TF('a', SH)} {o} {TF('b', SH)} ) )")
            r = ap(c, f"tfrewn{k}", ["sx", "a0", "b0"], S=SH, V="_V", A="a",
                   B="b")
            return S.add("eqtr4d", f"{eqt(S, l1, l2)} {r}")
        return f

    cases = dict(bv=bv, fv=fv, zero=const("zero"), one=const("one"),
                 pln=op("pln", "+n"), mun=op("mun", ".n"))
    gt.induct(S, base, "N", P, cases, "A", base.get("as"))
    return thm2("tfrewntsh", "The shift ~ df-tsh of the free variables of a "
                "semiterm is the substitution ~ df-tfrewn of the free "
                "variable ` i + 1 ` for each free variable ` i ` .  Proved "
                "by structural induction with ~ stermind .",
                f"|- ( {ph} -> ( TSh ` A ) = {TF('A', SH)} )", S.steps,
                ["A", "N", "k"], GTB)


def ffrewnfsh():
    S = FSteps()
    ph = "A e. ( SForm ` N )"
    base = gf.start(S, ph, [("fA", ph)])
    ap(base, "sfnegdm", ["fA"], key="nN", A="A", N="N")
    gf.fnn0(base, "A", "N", "fA", "A0")
    shfacts(S, base)
    P = ("eq", ("fv", "FSh", "y"), ("fv", ("fv", "FFRewn", "y"), SH))
    I = gf.Ind(S, P)

    def atom(c, k, o):
        h0, t0, eqs = [], [], []
        for v in ("a", "b"):
            ap(c, "stermoptshcl", ["s" + v], key="sh" + v, A=v, N="n")
            h0.append(gf.tnn0(c, f"( TSh ` {v} )", "n", "sh" + v, "h0" + v))
            e = ap(c, "tfrewntsh", ["s" + v], A=v, N="n")
            eqs.append(e)
            t0.append(S.add("eqeltrrd", f"{e} {c.get('h0' + v)}"))
        l1 = ap(c, f"fsh{k}", [["a0", "b0"], h0], A="a", B="b")
        l2 = S.add("oveq12d", " ".join(eqs),
                   f"( {c.s} -> ( ( TSh ` a ) {o} ( TSh ` b ) ) = "
                   f"( {TF('a', SH)} {o} {TF('b', SH)} ) )")
        r = ap(c, f"ffrewn{k}", ["sM", ["a0", "b0"], t0], S=SH, A="a",
               B="b")
        return S.add("eqtr4d", f"{eqt(S, l1, l2)} {r}")

    def const(c, k, X):
        l = ap(c, f"fsh{k}", [])
        r = ap(c, f"ffrewn{k}", ["sM"], S=SH)
        return S.add("eqtr4d", f"{l} {r}")

    def bin_(c, k, o):
        f0, x0 = [], []
        for v in ("a", "b"):
            ap(c, "sformopshcl", ["f" + v], key="F" + v, A=v, N="n")
            f0.append(gf.fnn0(c, f"( FSh ` {v} )", "n", "F" + v, "F0" + v))
            x0.append(S.add("eqeltrrd", f"{c.get('p' + v)} "
                            f"{c.get('F0' + v)}"))
        l1 = ap(c, f"fsh{k}", [["a0", "b0"], f0], A="a", B="b")
        l2 = S.add("oveq12d", f"{c.get('pa')} {c.get('pb')}",
                   f"( {c.s} -> ( ( FSh ` a ) {o} ( FSh ` b ) ) = "
                   f"( {FF('a', SH)} {o} {FF('b', SH)} ) )")
        r = ap(c, f"ffrewn{k}", ["sM", ["a0", "b0"], x0], S=SH, A="a",
               B="b")
        return S.add("eqtr4d", f"{eqt(S, l1, l2)} {r}")

    def quant(c, k, q, sk):
        N1 = "( n + 1 )"
        ap(c, "sformopshcl", ["fa"], key="Fa", A="a", N=N1)
        f0 = gf.fnn0(c, "( FSh ` a )", N1, "Fa", "F0a")
        y0 = S.add("eqeltrrd", f"{c.get('pa')} {c.get(f0)}")
        l1 = ap(c, f"fsh{k}", ["a0", f0], A="a")
        l2 = fv2(c, q, c.get("pa"), "( FSh ` a )", FF("a", SH))
        r = ap(c, f"ffrewn{k}0", ["shf", "a0", y0], S=SH, A="a")
        return S.add("eqtr4d", f"{eqt(S, l1, l2)} {r}")

    I.run(base, dict(atom=atom, const=const, bin=bin_, quant=quant),
          "N", "A", "nN", "fA", "A0")
    return thm2("ffrewnfsh", "The shift ~ df-fsh of the free variables of "
                "a semiformula is the substitution ~ df-ffrewn of the free "
                "variable ` i + 1 ` for each free variable ` i ` .  Proved "
                "by structural induction with ~ sformind .",
                f"|- ( {ph} -> ( FSh ` A ) = {FF('A', SH)} )", S.steps,
                ["A", "N", "k"], FB)


PART4 = [ffrewnshf(), ffrewnshval(), tfrewntsh(), ffrewnfsh()]


# The identity substitution ` FVar ` .

FVF = "FVar : NN0 --> ( STerm ` 0 )"


def ffrewnfvarf():
    S = FSteps()
    fn = S.via("ax-mp", S.add("tcfvarf", ""), "ffn",
               "( FVar : NN0 --> NN0 -> FVar Fn NN0 )")
    z = S.add("0nn0", "")
    v = S.add("stermfvar", "", "( ( 0 e. NN0 /\\ x e. NN0 ) -> ( FVar ` x ) "
              "e. ( STerm ` 0 ) )")
    v = S.add("mpan", f"{z} {v}")
    r = S.add("rgen", v, "A. x e. NN0 ( FVar ` x ) e. ( STerm ` 0 )")
    b = S.add("ffnfv", "", f"( {FVF} <-> ( FVar Fn NN0 /\\ A. x e. NN0 ( "
              "FVar ` x ) e. ( STerm ` 0 ) ) )")
    S.add("mpbir2an", f"{fn} {r} {b}")
    return thm("ffrewnfvarf", "The function ` FVar ` of free variables is a "
               "substitution of closed terms.", f"|- {FVF}", S.steps)


def tfrewnid():
    S = FSteps()
    ph = "A e. ( STerm ` N )"
    base = gf.start(S, ph, [("as", ph)])
    ap(base, "stermdm", ["as"], key="n", A="A", N="N")
    base.put("ff", FVF, S.a1(ph, "ffrewnfvarf", FVF))
    closed(S, base, "ff", "FVar")
    T = "( TFRewn ` FVar )"
    P = ("eq", ("fv", T, "t"), "t")

    def bv(c):
        return ap(c, "tfrewnbvar", ["sx", "a0"], S="FVar", V="_V", A="a")

    def fv(c):
        return ap(c, "tfrewnfvar", ["sx", "a0"], S="FVar", V="_V", A="a")

    def const(k):
        return lambda c: ap(c, f"tfrewn{k}", ["sx"], S="FVar", V="_V")

    def op(k, o):
        def f(c):
            e = ap(c, f"tfrewn{k}", ["sx", "a0", "b0"], S="FVar", V="_V",
                   A="a", B="b")
            m = S.add("oveq12d", f"{c.get('pa')} {c.get('pb')}",
                      f"( {c.s} -> ( {TF('a', 'FVar')} {o} "
                      f"{TF('b', 'FVar')} ) = ( a {o} b ) )")
            return S.add("eqtrd", f"{e} {m}")
        return f

    cases = dict(bv=bv, fv=fv, zero=const("zero"), one=const("one"),
                 pln=op("pln", "+n"), mun=op("mun", ".n"))
    gt.induct(S, base, "N", P, cases, "A", base.get("as"))
    return thm2("tfrewnid", "Substitution ~ df-tfrewn of each free variable "
                "by itself does not change a semiterm.  Proved by "
                "structural induction with ~ stermind .",
                f"|- ( {ph} -> {TF('A', 'FVar')} = A )", S.steps,
                ["A", "N"], GTB)


def ffrewnid():
    S = FSteps()
    ph = "A e. ( SForm ` N )"
    base = gf.start(S, ph, [("fA", ph)])
    ap(base, "sfnegdm", ["fA"], key="nN", A="A", N="N")
    gf.fnn0(base, "A", "N", "fA", "A0")
    base.put("ff", FVF, S.a1(ph, "ffrewnfvarf", FVF))
    closed(S, base, "ff", "FVar")
    P = ("eq", ("fv", ("fv", "FFRewn", "y"), "FVar"), "y")
    I = gf.Ind(S, P)

    def atom(c, k, o):
        ids, t0 = [], []
        for v in ("a", "b"):
            i = ap(c, "tfrewnid", ["s" + v], A=v, N="n")
            ids.append(i)
            t0.append(S.add("eqeltrd", f"{i} {c.get(v + '0')}"))
        e = ap(c, f"ffrewn{k}", ["sM", ["a0", "b0"], t0], S="FVar", A="a",
               B="b")
        m = S.add("oveq12d", " ".join(ids),
                  f"( {c.s} -> ( {TF('a', 'FVar')} {o} {TF('b', 'FVar')} ) "
                  f"= ( a {o} b ) )")
        return S.add("eqtrd", f"{e} {m}")

    def const(c, k, X):
        return ap(c, f"ffrewn{k}", ["sM"], S="FVar")

    def bin_(c, k, o):
        x0 = [S.add("eqeltrd", f"{c.get('p' + v)} {c.get(v + '0')}")
              for v in ("a", "b")]
        e = ap(c, f"ffrewn{k}", ["sM", ["a0", "b0"], x0], S="FVar", A="a",
               B="b")
        m = S.add("oveq12d", f"{c.get('pa')} {c.get('pb')}",
                  f"( {c.s} -> ( {FF('a', 'FVar')} {o} {FF('b', 'FVar')} ) "
                  f"= ( a {o} b ) )")
        return S.add("eqtrd", f"{e} {m}")

    def quant(c, k, q, sk):
        y0 = S.add("eqeltrd", f"{c.get('pa')} {c.get('a0')}")
        e = ap(c, f"ffrewn{k}0", ["ff", "a0", y0], S="FVar", A="a")
        m = fv2(c, q, c.get("pa"), FF("a", "FVar"), "a")
        return S.add("eqtrd", f"{e} {m}")

    I.run(base, dict(atom=atom, const=const, bin=bin_, quant=quant),
          "N", "A", "nN", "fA", "A0")
    return thm2("ffrewnid", "Substitution ~ df-ffrewn of each free variable "
                "by itself does not change a semiformula.  Proved by "
                "structural induction with ~ sformind .",
                f"|- ( {ph} -> {FF('A', 'FVar')} = A )", S.steps,
                ["A", "N"], FB)


PART5 = [ffrewnfvarf(), tfrewnid(), ffrewnid()]


# Commutation with substitution for a bound variable.

TFS = "( TFRewn ` S )"


def TBs(x):
    return f"( TBSh ` {x} )"


def tfrewntbsh():
    S = FSteps()
    ph = f"( A e. ( STerm ` N ) /\\ {SF0} )"
    base = gf.start(S, ph, [("as", "A e. ( STerm ` N )"), ("sf", SF0)])
    ap(base, "stermdm", ["as"], key="n", A="A", N="N")
    closed(S, base)
    P = ("eq", ("fv", "TBSh", ("fv", TFS, "t")),
         ("fv", TFS, ("fv", "TBSh", "t")))
    BA, BA1 = "( BVar ` a )", "( BVar ` ( a + 1 ) )"

    def bv(c):
        l1 = fv2(c, "TBSh", ap(c, "tfrewnbvar", ["sx", "a0"], V="_V", A="a"),
                 TF(BA), BA)
        l2 = ap(c, "tbshbvar", ["a0"], A="a")
        r1 = fv2(c, TFS, ap(c, "tbshbvar", ["a0"], A="a"), TBs(BA), BA1)
        a1 = ap(c, "peano2nn0", ["a0"], N="a")
        r2 = ap(c, "tfrewnbvar", ["sx", a1], V="_V", A="( a + 1 )")
        return S.add("eqtr4d", f"{eqt(S, l1, l2)} {eqt(S, r1, r2)}")

    def fv(c):
        FA = "( FVar ` a )"
        l1 = fv2(c, "TBSh", ap(c, "tfrewnfvar", ["sx", "a0"], V="_V", A="a"),
                 TF(FA), "( S ` a )")
        v = ap(c, "ffvelcdm", ["sf", "a0"], F="S", A="NN0",
               B="( STerm ` 0 )", C="a")
        l2 = ap(c, "eqthnptbsh", [v], A="( S ` a )")
        r1 = fv2(c, TFS, ap(c, "tbshfvar", ["a0"], A="a"), TBs(FA), FA)
        r2 = ap(c, "tfrewnfvar", ["sx", "a0"], V="_V", A="a")
        return S.add("eqtr4d", f"{eqt(S, l1, l2)} {eqt(S, r1, r2)}")

    def const(k, X):
        def f(c):
            l1 = fv2(c, "TBSh", ap(c, f"tfrewn{k}", ["sx"], V="_V"), TF(X), X)
            l2 = ap(c, f"tbsh{k}", [])
            r1 = fv2(c, TFS, ap(c, f"tbsh{k}", []), TBs(X), X)
            r2 = ap(c, f"tfrewn{k}", ["sx"], V="_V")
            return S.add("eqtr4d", f"{eqt(S, l1, l2)} {eqt(S, r1, r2)}")
        return f

    def op(k, o):
        def f(c):
            X = f"( a {o} b )"
            e = ap(c, f"tfrewn{k}", ["sx", "a0", "b0"], V="_V", A="a", B="b")
            l1 = fv2(c, "TBSh", e, TF(X), f"( {TF('a')} {o} {TF('b')} )")
            t0, b0 = [], []
            for v in ("a", "b"):
                ap(c, "tfrewncl", ["s" + v, "sf"], key="tc" + v, A=v, N="N")
                t0.append(gf.tnn0(c, TF(v), "N", "tc" + v, "t0" + v))
                ap(c, "stermoptbshcl", ["s" + v], key="tb" + v, A=v, N="N")
                b0.append(gf.tnn0(c, TBs(v), "( N + 1 )", "tb" + v,
                                  "b0" + v))
            l2 = ap(c, f"tbsh{k}", [t0], A=TF("a"), B=TF("b"))
            l3 = S.add("oveq12d", f"{c.get('pa')} {c.get('pb')}",
                       f"( {c.s} -> ( {TBs(TF('a'))} {o} {TBs(TF('b'))} ) = "
                       f"( {TF(TBs('a'))} {o} {TF(TBs('b'))} ) )")
            r1 = fv2(c, TFS, ap(c, f"tbsh{k}", [["a0", "b0"]], A="a", B="b"),
                     TBs(X), f"( {TBs('a')} {o} {TBs('b')} )")
            r2 = ap(c, f"tfrewn{k}", ["sx"] + b0, V="_V", A=TBs("a"),
                    B=TBs("b"))
            return S.add("eqtr4d", f"{eqt(S, l1, l2, l3)} {eqt(S, r1, r2)}")
        return f

    cases = dict(bv=bv, fv=fv, zero=const("zero", "0n"),
                 one=const("one", "1n"), pln=op("pln", "+n"),
                 mun=op("mun", ".n"))
    gt.induct(S, base, "N", P, cases, "A", base.get("as"))
    return thm2("tfrewntbsh", "Substitution ~ df-tfrewn of closed terms for "
                "free variables commutes with the shift ~ df-tbsh of the "
                "bound variables of a semiterm.  Proved by structural "
                "induction with ~ stermind .",
                f"|- ( {ph} -> {TBs(TF('A'))} = {TF(TBs('A'))} )", S.steps,
                ["A", "N", "S"], GTB)


T0 = "( K TSubst U )"
T1 = f"( K TSubst {TF('U')} )"
KU = "( U e. ( STerm ` N ) /\\ K e. NN0 )"
PH7 = f"( A e. ( STerm ` N ) /\\ {SF0} /\\ {KU} )"


def tfrewntsb():
    S = FSteps()
    base = gf.start(S, PH7, [("as", "A e. ( STerm ` N )"), ("sf", SF0),
                             ("ku", KU)])
    base.put("uU", "U e. ( STerm ` N )", S.add("simpld", base.get("ku")))
    base.put("kK", "K e. NN0", S.add("simprd", base.get("ku")))
    ap(base, "stermdm", ["as"], key="n", A="A", N="N")
    closed(S, base)
    u0 = gf.tnn0(base, "U", "N", "uU", "u0")
    ap(base, "tfrewncl", ["uU", "sf"], key="tu", A="U", N="N")
    tu0 = gf.tnn0(base, TF("U"), "N", "tu", "tu0")
    P = ("eq", ("fv", TFS, ("fv", T0, "t")), ("fv", T1, ("fv", TFS, "t")))
    BA = "( BVar ` a )"
    BK = "( BVar ` K )"
    TU = TF("U")

    def bv(c):
        r1 = fv2(c, T1, ap(c, "tfrewnbvar", ["sx", "a0"], V="_V", A="a"),
                 TF(BA), BA)
        c2 = c.ext("a = K")
        x1 = fv2(c2, "BVar", c2.get("cond"), "a", "K")
        x1 = fv2(c2, T0, x1, BA, BK)
        x2 = ap(c2, "tsubstbvar", [["kK", u0]])
        x = fv2(c2, TFS, eqt(S, x1, x2), f"( {T0} ` {BA} )", "U")
        y1 = fv2(c2, "BVar", c2.get("cond"), "a", "K")
        y1 = fv2(c2, T1, y1, BA, BK)
        y2 = ap(c2, "tsubstbvar", [["kK", tu0]], U=TU)
        g1 = S.add("eqtr4d", f"{x} {eqt(S, y1, y2)}")
        c3 = c.ext("a =/= K")
        x1 = ap(c3, "tsubstbvarne", ["kK", u0, "a0"], A="a")
        x1 = S.add("mpd", f"{c3.get('cond')} {x1}")
        x1 = fv2(c3, TFS, x1, f"( {T0} ` {BA} )", BA)
        x2 = ap(c3, "tfrewnbvar", ["sx", "a0"], V="_V", A="a")
        y = ap(c3, "tsubstbvarne", ["kK", tu0, "a0"], U=TU, A="a")
        y = S.add("mpd", f"{c3.get('cond')} {y}")
        g2 = S.add("eqtr4d", f"{eqt(S, x1, x2)} {y}")
        g = S.add("pm2.61dane", f"{g1} {g2}",
                  f"( {c.s} -> {TF(f'( {T0} ` {BA} )')} = ( {T1} ` {BA} ) )")
        return S.add("eqtr4d", f"{g} {r1}")

    def fv(c):
        FA = "( FVar ` a )"
        l1 = fv2(c, TFS, ap(c, "tsubstfvar", ["kK", u0, "a0"], A="a"),
                 f"( {T0} ` {FA} )", FA)
        l2 = ap(c, "tfrewnfvar", ["sx", "a0"], V="_V", A="a")
        r1 = fv2(c, T1, ap(c, "tfrewnfvar", ["sx", "a0"], V="_V", A="a"),
                 TF(FA), "( S ` a )")
        v = ap(c, "ffvelcdm", ["sf", "a0"], F="S", A="NN0",
               B="( STerm ` 0 )", C="a")
        r2 = ap(c, "eqthnptsb", [v, tu0, "kK"], A="( S ` a )", U=TU)
        return S.add("eqtr4d", f"{eqt(S, l1, l2)} {eqt(S, r1, r2)}")

    def const(k, X):
        def f(c):
            l1 = fv2(c, TFS, ap(c, f"tsubst{k}", [["kK", u0]]),
                     f"( {T0} ` {X} )", X)
            l2 = ap(c, f"tfrewn{k}", ["sx"], V="_V")
            r1 = fv2(c, T1, ap(c, f"tfrewn{k}", ["sx"], V="_V"), TF(X), X)
            r2 = ap(c, f"tsubst{k}", [["kK", tu0]], U=TU)
            return S.add("eqtr4d", f"{eqt(S, l1, l2)} {eqt(S, r1, r2)}")
        return f

    def op(k, o):
        def f(c):
            X = f"( a {o} b )"
            l1 = fv2(c, TFS, ap(c, f"tsubst{k}", [["kK", u0], ["a0", "b0"]],
                                A="a", B="b"),
                     f"( {T0} ` {X} )", f"( ( {T0} ` a ) {o} ( {T0} ` b ) )")
            s0, t0 = [], []
            for v in ("a", "b"):
                ap(c, "stermoptsubstcl", ["s" + v, "uU", "kK"], key="ts" + v,
                   A=v)
                s0.append(gf.tnn0(c, f"( {T0} ` {v} )", "N", "ts" + v,
                                  "s0" + v))
                ap(c, "tfrewncl", ["s" + v, "sf"], key="tc" + v, A=v, N="N")
                t0.append(gf.tnn0(c, TF(v), "N", "tc" + v, "t0" + v))
            l2 = ap(c, f"tfrewn{k}", ["sx"] + s0, V="_V", A=f"( {T0} ` a )",
                    B=f"( {T0} ` b )")
            l3 = S.add("oveq12d", f"{c.get('pa')} {c.get('pb')}",
                       f"( {c.s} -> ( {TF(f'( {T0} ` a )')} {o} "
                       f"{TF(f'( {T0} ` b )')} ) = ( ( {T1} ` {TF('a')} ) "
                       f"{o} ( {T1} ` {TF('b')} ) ) )")
            r1 = fv2(c, T1, ap(c, f"tfrewn{k}", ["sx", "a0", "b0"], V="_V",
                               A="a", B="b"),
                     TF(X), f"( {TF('a')} {o} {TF('b')} )")
            r2 = ap(c, f"tsubst{k}", [["kK", tu0], t0], U=TU, A=TF("a"),
                    B=TF("b"))
            return S.add("eqtr4d", f"{eqt(S, l1, l2, l3)} {eqt(S, r1, r2)}")
        return f

    cases = dict(bv=bv, fv=fv, zero=const("zero", "0n"),
                 one=const("one", "1n"), pln=op("pln", "+n"),
                 mun=op("mun", ".n"))
    gt.induct(S, base, "N", P, cases, "A", base.get("as"))
    return thm2("tfrewntsb", "Substitution ~ df-tfrewn of closed terms for "
                "free variables after substitution ~ df-tsubst of ` U ` for "
                "the bound variable of index ` K ` in a semiterm is the "
                "substitution of the substituted term for that bound "
                "variable after it.  Proved by structural induction with "
                "~ stermind .",
                f"|- ( {PH7} -> {TF(f'( {T0} ` A )')} = "
                f"( {T1} ` {TF('A')} ) )", S.steps,
                ["A", "N", "S", "U", "K"], GTB)


def ffrewnfsb():
    S = FSteps()
    ph = f"( A e. ( SForm ` N ) /\\ {SF0} /\\ {KU} )"
    base = fbase(S, ph, [("fA", "A e. ( SForm ` N )"), ("sf", SF0),
                         ("ku", KU)])
    base.put("uU", "U e. ( STerm ` N )", S.add("simpld", base.get("ku")))
    base.put("kK", "K e. NN0", S.add("simprd", base.get("ku")))
    TFT = ("fv", TFS, "v")
    P = ("ral", "q", "NN0", ("ral", "v", ("fv", "STerm", "x"),
         ("eq", ("fv", ("fv", "FFRewn", ("ov", "q", ("fv", "FSubst", "y"),
                                         "v")), "S"),
          ("ov", "q", ("fv", "FSubst", ("fv", ("fv", "FFRewn", "y"), "S")),
           TFT))))
    I = gf.Ind(S, P)
    TQ = "( q TSubst v )"
    TV = TF("v")
    TQ2 = f"( q TSubst {TV} )"

    def FSq(x, u="v", q="q"):
        return f"( {q} ( FSubst ` {x} ) {u} )"

    def pre(d):
        gf.tnn0(d, "v", "n", "m_v", "v0")
        if not d.has("tv"):
            ap(d, "tfrewncl", ["m_v", "sf"], key="tv", A="v", N="n")
        gf.tnn0(d, TV, "n", "tv", "tv0")

    def lcong(d, X, new, step):
        return S.cong(d.s, ("fv", ("fv", "FFRewn", X), "S"),
                      {X: (new, step)})[1]

    def atom(c, k, o):
        X = f"( a {o} b )"

        def body(d):
            pre(d)
            s0, r0, t0, u0, eqs = [], [], [], [], []
            for v in ("a", "b"):
                ap(d, "stermoptsubstcl", ["s" + v, "m_v", "m_q"],
                   key="ts" + v, A=v, N="n", U="v", K="q")
                s0.append(gf.tnn0(d, f"( {TQ} ` {v} )", "n", "ts" + v,
                                  "s0" + v))
                ap(d, "tfrewncl", ["ts" + v, "sf"], key="rc" + v,
                   A=f"( {TQ} ` {v} )", N="n")
                r0.append(gf.tnn0(d, TF(f"( {TQ} ` {v} )"), "n", "rc" + v,
                                  "r0" + v))
                ap(d, "tfrewncl", ["s" + v, "sf"], key="tc" + v, A=v, N="n")
                t0.append(gf.tnn0(d, TF(v), "n", "tc" + v, "t0" + v))
                ap(d, "stermoptsubstcl", ["tc" + v, "tv", "m_q"],
                   key="us" + v, A=TF(v), N="n", U=TV, K="q")
                u0.append(gf.tnn0(d, f"( {TQ2} ` {TF(v)} )", "n", "us" + v,
                                  "u0" + v))
                eqs.append(ap(d, "tfrewntsb", ["s" + v, "sf",
                                               ["m_v", "m_q"]],
                              A=v, N="n", U="v", K="q"))
            Y = f"( ( {TQ} ` a ) {o} ( {TQ} ` b ) )"
            l1 = ap(d, f"fsubst{k}", [["m_q", "v0"], ["a0", "b0"], s0],
                    K="q", U="v", A="a", B="b")
            l1 = lcong(d, FSq(X), Y, l1)
            l2 = ap(d, f"ffrewn{k}", ["sM", s0, r0], A=f"( {TQ} ` a )",
                    B=f"( {TQ} ` b )")
            l3 = S.add("oveq12d", " ".join(eqs),
                       f"( {d.s} -> ( {TF(f'( {TQ} ` a )')} {o} "
                       f"{TF(f'( {TQ} ` b )')} ) = ( ( {TQ2} ` {TF('a')} ) "
                       f"{o} ( {TQ2} ` {TF('b')} ) ) )")
            r1 = ap(d, f"ffrewn{k}", ["sM", ["a0", "b0"], t0], A="a", B="b")
            r1 = gf.opcong(d, "q", FF(X), TV, r1,
                           f"( {TF('a')} {o} {TF('b')} )")
            r2 = ap(d, f"fsubst{k}", [["m_q", "tv0"], t0, u0], K="q", U=TV,
                    A=TF("a"), B=TF("b"))
            return S.add("eqtr4d", f"{eqt(S, l1, l2, l3)} {eqt(S, r1, r2)}")
        return gf.intro(c, I.px("n", X), body)

    def const(c, k, X):
        def body(d):
            pre(d)
            l1 = lcong(d, FSq(X), X, ap(d, f"fsubst{k}", [["m_q", "v0"]],
                                        K="q", U="v"))
            l2 = ap(d, f"ffrewn{k}", ["sM"])
            r1 = gf.opcong(d, "q", FF(X), TV, ap(d, f"ffrewn{k}", ["sM"]), X)
            r2 = ap(d, f"fsubst{k}", [["m_q", "tv0"]], K="q", U=TV)
            return S.add("eqtr4d", f"{eqt(S, l1, l2)} {eqt(S, r1, r2)}")
        return gf.intro(c, I.px("n", X), body)

    def bin_(c, k, o):
        X = f"( a {o} b )"

        def body(d):
            pre(d)
            x0, s0, y0, z0, ih = [], [], [], [], []
            for v in ("a", "b"):
                ap(d, "sformopsubstcl", ["f" + v, "m_v", "m_q"],
                   key="fs" + v, A=v, N="n", U="v", K="q")
                s0.append(gf.fnn0(d, FSq(v), "n", "fs" + v, "s0" + v))
                ap(d, "ffrewncl", ["fs" + v, "sf"], key="y" + v, A=FSq(v),
                   N="n")
                y0.append(gf.fnn0(d, FF(FSq(v)), "n", "y" + v, "y0" + v))
                ap(d, "ffrewncl", ["f" + v, "sf"], key="x" + v, A=v, N="n")
                x0.append(gf.fnn0(d, FF(v), "n", "x" + v, "x0" + v))
                ap(d, "sformopsubstcl", ["x" + v, "tv", "m_q"],
                   key="z" + v, A=FF(v), N="n", U=TV, K="q")
                z0.append(gf.fnn0(d, FSq(FF(v), TV), "n", "z" + v,
                                  "z0" + v))
                u = gf.use(d, I.px("n", v), "p" + v).ral("q", "m_q").ral(
                    "v", "m_v")
                ih.append(u.st)
            Y = f"( {FSq('a')} {o} {FSq('b')} )"
            l1 = ap(d, f"fsubst{k}", [["m_q", "v0"], ["a0", "b0"], s0],
                    K="q", U="v", A="a", B="b")
            l1 = lcong(d, FSq(X), Y, l1)
            l2 = ap(d, f"ffrewn{k}", ["sM", s0, y0], A=FSq("a"), B=FSq("b"))
            l3 = S.add("oveq12d", " ".join(ih),
                       f"( {d.s} -> ( {FF(FSq('a'))} {o} {FF(FSq('b'))} ) = "
                       f"( {FSq(FF('a'), TV)} {o} {FSq(FF('b'), TV)} ) )")
            r1 = ap(d, f"ffrewn{k}", ["sM", ["a0", "b0"], x0], A="a", B="b")
            r1 = gf.opcong(d, "q", FF(X), TV, r1,
                           f"( {FF('a')} {o} {FF('b')} )")
            r2 = ap(d, f"fsubst{k}", [["m_q", "tv0"], x0, z0], K="q", U=TV,
                    A=FF("a"), B=FF("b"))
            return S.add("eqtr4d", f"{eqt(S, l1, l2, l3)} {eqt(S, r1, r2)}")
        return gf.intro(c, I.px("n", X), body)

    def quant(c, k, qt, sk):
        X = f"( {qt} ` a )"
        N1 = "( n + 1 )"
        Q1 = "( q + 1 )"

        def body(d):
            pre(d)
            ap(d, "peano2nn0", ["m_q"], key="q1", N="q")
            ap(d, "stermoptbshcl", ["m_v"], key="bv", A="v", N="n")
            W = FSq("a", TBs("v"), Q1)
            ap(d, "sformopsubstcl", ["fa", "bv", "q1"], key="fy", A="a",
               N=N1, U=TBs("v"), K=Q1)
            fy0 = gf.fnn0(d, W, N1, "fy", "fy0")
            ap(d, "ffrewncl", ["fy", "sf"], key="ffy", A=W, N=N1)
            ffy0 = gf.fnn0(d, FF(W), N1, "ffy", "ffy0")
            ap(d, "ffrewncl", ["fa", "sf"], key="ya", A="a", N=N1)
            y0 = gf.fnn0(d, FF("a"), N1, "ya", "y0")
            ap(d, "stermoptbshcl", ["tv"], key="btv", A=TV, N="n")
            Z = FSq(FF("a"), TBs(TV), Q1)
            ap(d, "sformopsubstcl", ["ya", "btv", "q1"], key="zz", A=FF("a"),
               N=N1, U=TBs(TV), K=Q1)
            zz0 = gf.fnn0(d, Z, N1, "zz", "zz0")
            u = gf.use(d, I.px(N1, "a"), "pa").ral(Q1, "q1").ral(TBs("v"),
                                                                 "bv")
            cm = S.add("eqcomd", ap(d, "tfrewntbsh", ["m_v", "sf"], A="v",
                                    N="n"))
            t = ("ov", Q1, ("fv", "FSubst", FF("a")), TF(TBs("v")))
            ih2 = S.cong(d.s, t, {TF(TBs("v")): (TBs(TV), cm)})[1]
            ih = S.add("eqtrd", f"{u.st} {ih2}")
            l1 = ap(d, f"fsubst{k}", [["m_q", "v0"], "a0", fy0], K="q",
                    U="v", A="a")
            l1 = lcong(d, FSq(X), f"( {qt} ` {W} )", l1)
            l2 = ap(d, f"ffrewn{k}0", ["sf", fy0, ffy0], A=W)
            l3 = fv2(d, qt, ih, FF(W), Z)
            r1 = ap(d, f"ffrewn{k}0", ["sf", "a0", y0], A="a")
            r1 = gf.opcong(d, "q", FF(X), TV, r1, f"( {qt} ` {FF('a')} )")
            r2 = ap(d, f"fsubst{k}", [["m_q", "tv0"], y0, zz0], K="q", U=TV,
                    A=FF("a"))
            return S.add("eqtr4d", f"{eqt(S, l1, l2, l3)} {eqt(S, r1, r2)}")
        return gf.intro(c, I.px("n", X), body)

    st = I.run(base, dict(atom=atom, const=const, bin=bin_, quant=quant),
               "N", "A", "nN", "fA", "A0")
    gf.Inst(base, I.px("N", "A"), st).ral("K", "kK").ral("U", "uU")
    return thm2("ffrewnfsb", "Substitution ~ df-ffrewn of closed terms for "
                "free variables after substitution ~ df-fsubst of ` U ` for "
                "the bound variable of index ` K ` in a semiformula is the "
                "substitution of the substituted term for that bound "
                "variable after it.  Proved by structural induction with "
                "~ sformind .",
                f"|- ( {ph} -> {FF(FSq('A', 'U', 'K'))} = "
                f"{FSq(FF('A'), TF('U'), 'K')} )", S.steps,
                ["A", "N", "S", "U", "K"], FB + ["q", "r", "v", "j"])


PART7 = [tfrewntbsh(), tfrewntsb(), ffrewnfsb()]


# Composition.

SR0 = "R : NN0 --> ( STerm ` 0 )"
TRR = "( TFRewn ` R )"
GC = CO(TRR, "S")


def tfrewncof():
    S = FSteps()
    ph = f"( {SF0} /\\ {SR0} )"
    c = gf.start(S, ph, [("sf", SF0), ("rf", SR0)])
    closed(S, c, "rf", "R", "R")
    gfn = ap(c, "tfrewnfn", ["sxR"], S="R", V="_V")

    def val(ci):
        return ap(ci, "tfrewncl", ["xi", "rf"], A="( S ` i )", N="0", S="R")
    g2.compf(c, TRR, gfn, "S", "sf", "0", "( STerm ` 0 )", val)
    return thm2("tfrewncof", "Substituting closed terms with ~ df-tfrewn in "
                "each term of a substitution of closed terms gives a "
                "substitution of closed terms.",
                f"|- ( {ph} -> {GC} : NN0 --> ( STerm ` 0 ) )", S.steps,
                ["S", "R"], ["i"])


def cobase(S, ph, keys):
    """Facts for the substitutions ` S ` , ` R ` and their composite."""
    if keys[0][0] == "as":
        base = gf.start(S, ph, keys)
        ap(base, "stermdm", ["as"], key="n", A="A", N="N")
        closed(S, base)
    else:
        base = fbase(S, ph, keys)
    closed(S, base, "rf", "R", "R")
    ap(base, "tfrewncof", ["sf", "rf"], key="gf")
    closed(S, base, "gf", GC, "G")
    return base


def tfrewnco():
    S = FSteps()
    ph = f"( A e. ( STerm ` N ) /\\ {SF0} /\\ {SR0} )"
    base = cobase(S, ph, [("as", "A e. ( STerm ` N )"), ("sf", SF0),
                          ("rf", SR0)])
    TG = f"( TFRewn ` {GC} )"
    P = ("eq", ("fv", TRR, ("fv", TFS, "t")), ("fv", TG, "t"))

    def bv(c):
        l1 = fv2(c, TRR, ap(c, "tfrewnbvar", ["sx", "a0"], V="_V", A="a"),
                 TF("( BVar ` a )"), "( BVar ` a )")
        l2 = ap(c, "tfrewnbvar", ["sxR", "a0"], S="R", V="_V", A="a")
        r = ap(c, "tfrewnbvar", ["sxG", "a0"], S=GC, V="_V", A="a")
        return S.add("eqtr4d", f"{eqt(S, l1, l2)} {r}")

    def fv(c):
        l = fv2(c, TRR, ap(c, "tfrewnfvar", ["sx", "a0"], V="_V", A="a"),
                TF("( FVar ` a )"), "( S ` a )")
        r1 = ap(c, "tfrewnfvar", ["sxG", "a0"], S=GC, V="_V", A="a")
        r2 = ap(c, "fvco3", ["sf", "a0"], G="S", A="NN0", B="( STerm ` 0 )",
                C="a", F=TRR)
        return S.add("eqtr4d", f"{l} {eqt(S, r1, r2)}")

    def const(k, X):
        def f(c):
            l1 = fv2(c, TRR, ap(c, f"tfrewn{k}", ["sx"], V="_V"), TF(X), X)
            l2 = ap(c, f"tfrewn{k}", ["sxR"], S="R", V="_V")
            r = ap(c, f"tfrewn{k}", ["sxG"], S=GC, V="_V")
            return S.add("eqtr4d", f"{eqt(S, l1, l2)} {r}")
        return f

    def op(k, o):
        def f(c):
            X = f"( a {o} b )"
            e = ap(c, f"tfrewn{k}", ["sx", "a0", "b0"], V="_V", A="a", B="b")
            l1 = fv2(c, TRR, e, TF(X), f"( {TF('a')} {o} {TF('b')} )")
            t0 = []
            for v in ("a", "b"):
                ap(c, "tfrewncl", ["s" + v, "sf"], key="tc" + v, A=v, N="N")
                t0.append(gf.tnn0(c, TF(v), "N", "tc" + v, "t0" + v))
            l2 = ap(c, f"tfrewn{k}", ["sxR"] + t0, S="R", V="_V", A=TF("a"),
                    B=TF("b"))
            l3 = S.add("oveq12d", f"{c.get('pa')} {c.get('pb')}",
                       f"( {c.s} -> ( {TF(TF('a'), 'R')} {o} "
                       f"{TF(TF('b'), 'R')} ) = ( {TF('a', GC)} {o} "
                       f"{TF('b', GC)} ) )")
            r = ap(c, f"tfrewn{k}", ["sxG", "a0", "b0"], S=GC, V="_V", A="a",
                   B="b")
            return S.add("eqtr4d", f"{eqt(S, l1, l2, l3)} {r}")
        return f

    cases = dict(bv=bv, fv=fv, zero=const("zero", "0n"),
                 one=const("one", "1n"), pln=op("pln", "+n"),
                 mun=op("mun", ".n"))
    gt.induct(S, base, "N", P, cases, "A", base.get("as"))
    return thm2("tfrewnco", "Composition of substitutions ~ df-tfrewn of "
                "closed terms for free variables in a semiterm: substituting "
                "with ` R ` after substituting with ` S ` is substituting "
                "with the terms of ` S ` substituted with ` R ` .  Proved by "
                "structural induction with ~ stermind .",
                f"|- ( {ph} -> {TF(TF('A'), 'R')} = {TF('A', GC)} )",
                S.steps, ["A", "N", "S", "R"], GTB)


def ffrewnco():
    S = FSteps()
    ph = f"( A e. ( SForm ` N ) /\\ {SF0} /\\ {SR0} )"
    base = cobase(S, ph, [("fA", "A e. ( SForm ` N )"), ("sf", SF0),
                          ("rf", SR0)])
    P = ("eq", ("fv", ("fv", "FFRewn", ("fv", ("fv", "FFRewn", "y"), "S")),
                "R"), ("fv", ("fv", "FFRewn", "y"), GC))
    I = gf.Ind(S, P)

    def lcong(d, X, new, step):
        return S.cong(d.s, ("fv", ("fv", "FFRewn", X), "R"),
                      {X: (new, step)})[1]

    def atom(d, k, o):
        X = f"( a {o} b )"
        t0, tt0, r0, eqs = [], [], [], []
        for v in ("a", "b"):
            ap(d, "tfrewncl", ["s" + v, "sf"], key="tc" + v, A=v, N="n")
            t0.append(gf.tnn0(d, TF(v), "n", "tc" + v, "t0" + v))
            ap(d, "tfrewncl", ["tc" + v, "rf"], key="tt" + v, A=TF(v), N="n",
               S="R")
            tt0.append(gf.tnn0(d, TF(TF(v), "R"), "n", "tt" + v, "tt0" + v))
            ap(d, "tfrewncl", ["s" + v, "gf"], key="rc" + v, A=v, N="n",
               S=GC)
            r0.append(gf.tnn0(d, TF(v, GC), "n", "rc" + v, "r0" + v))
            eqs.append(ap(d, "tfrewnco", ["s" + v, "sf", "rf"], A=v, N="n"))
        l1 = ap(d, f"ffrewn{k}", ["sM", ["a0", "b0"], t0], A="a", B="b")
        l1 = lcong(d, FF(X), f"( {TF('a')} {o} {TF('b')} )", l1)
        l2 = ap(d, f"ffrewn{k}", ["sMR", t0, tt0], S="R", A=TF("a"),
                B=TF("b"))
        l3 = S.add("oveq12d", " ".join(eqs),
                   f"( {d.s} -> ( {TF(TF('a'), 'R')} {o} {TF(TF('b'), 'R')} "
                   f") = ( {TF('a', GC)} {o} {TF('b', GC)} ) )")
        r = ap(d, f"ffrewn{k}", ["sMG", ["a0", "b0"], r0], S=GC, A="a",
               B="b")
        return S.add("eqtr4d", f"{eqt(S, l1, l2, l3)} {r}")

    def const(d, k, X):
        l1 = lcong(d, FF(X), X, ap(d, f"ffrewn{k}", ["sM"]))
        l2 = ap(d, f"ffrewn{k}", ["sMR"], S="R")
        r = ap(d, f"ffrewn{k}", ["sMG"], S=GC)
        return S.add("eqtr4d", f"{eqt(S, l1, l2)} {r}")

    def bin_(d, k, o):
        X = f"( a {o} b )"
        x0, xx0, y0 = [], [], []
        for v in ("a", "b"):
            ap(d, "ffrewncl", ["f" + v, "sf"], key="x" + v, A=v, N="n")
            x0.append(gf.fnn0(d, FF(v), "n", "x" + v, "x0" + v))
            ap(d, "ffrewncl", ["x" + v, "rf"], key="xx" + v, A=FF(v), N="n",
               S="R")
            xx0.append(gf.fnn0(d, FF(FF(v), "R"), "n", "xx" + v, "xx0" + v))
            ap(d, "ffrewncl", ["f" + v, "gf"], key="y" + v, A=v, N="n",
               S=GC)
            y0.append(gf.fnn0(d, FF(v, GC), "n", "y" + v, "y0" + v))
        l1 = ap(d, f"ffrewn{k}", ["sM", ["a0", "b0"], x0], A="a", B="b")
        l1 = lcong(d, FF(X), f"( {FF('a')} {o} {FF('b')} )", l1)
        l2 = ap(d, f"ffrewn{k}", ["sMR", x0, xx0], S="R", A=FF("a"),
                B=FF("b"))
        l3 = S.add("oveq12d", f"{d.get('pa')} {d.get('pb')}",
                   f"( {d.s} -> ( {FF(FF('a'), 'R')} {o} {FF(FF('b'), 'R')} "
                   f") = ( {FF('a', GC)} {o} {FF('b', GC)} ) )")
        r = ap(d, f"ffrewn{k}", ["sMG", ["a0", "b0"], y0], S=GC, A="a",
               B="b")
        return S.add("eqtr4d", f"{eqt(S, l1, l2, l3)} {r}")

    def quant(d, k, q, sk):
        X = f"( {q} ` a )"
        N1 = "( n + 1 )"
        ap(d, "ffrewncl", ["fa", "sf"], key="ya", A="a", N=N1)
        y0 = gf.fnn0(d, FF("a"), N1, "ya", "y0")
        ap(d, "ffrewncl", ["ya", "rf"], key="yy", A=FF("a"), N=N1, S="R")
        yy0 = gf.fnn0(d, FF(FF("a"), "R"), N1, "yy", "yy0")
        ap(d, "ffrewncl", ["fa", "gf"], key="yg", A="a", N=N1, S=GC)
        yg0 = gf.fnn0(d, FF("a", GC), N1, "yg", "yg0")
        l1 = ap(d, f"ffrewn{k}0", ["sf", "a0", y0], A="a")
        l1 = lcong(d, FF(X), f"( {q} ` {FF('a')} )", l1)
        l2 = ap(d, f"ffrewn{k}0", ["rf", y0, yy0], S="R", A=FF("a"))
        l3 = fv2(d, q, d.get("pa"), FF(FF("a"), "R"), FF("a", GC))
        r = ap(d, f"ffrewn{k}0", ["gf", "a0", yg0], S=GC, A="a")
        return S.add("eqtr4d", f"{eqt(S, l1, l2, l3)} {r}")

    I.run(base, dict(atom=atom, const=const, bin=bin_, quant=quant),
          "N", "A", "nN", "fA", "A0")
    return thm2("ffrewnco", "Composition of substitutions ~ df-ffrewn of "
                "closed terms for free variables in a semiformula: "
                "substituting with ` R ` after substituting with ` S ` is "
                "substituting with the terms of ` S ` substituted with "
                "` R ` .  Proved by structural induction with ~ sformind .",
                f"|- ( {ph} -> {FF(FF('A'), 'R')} = {FF('A', GC)} )",
                S.steps, ["A", "N", "S", "R"], FB)


PART8 = [tfrewncof(), tfrewnco(), ffrewnco()]


# The substitution used by the universal rule of the sequent calculus.

TSS = CO("TSh", "S")
SP = f"( ( FVar ` 0 ) Consn {TSS} )"
SPF = f"{SP} : NN0 --> ( STerm ` 0 )"


def spfacts(S, c):
    """Facts ` tsx ` ( ` ( TSh o. S ) e. _V ` ), ` f0x ` and ` spf ` ."""
    tx = g2.setex(S, c.s, "TSh", "tshfn")
    ap(c, "coexg", [tx, "sx"], key="tsx", A="TSh", V="_V", B="S", W="_V")
    c.put("f0x", "( FVar ` 0 ) e. _V",
          S.a1(c.s, "fvex", "( FVar ` 0 ) e. _V"))
    if not c.has("spf"):
        ap(c, "ffrewnspf", ["sf"], key="spf")


def ffrewnspf():
    S = FSteps()
    c = gf.start(S, SF0, [("sf", SF0)])
    z = S.a1(c.s, "0nn0", "0 e. NN0")
    f0 = ap(c, "stermfvar", [z, z], N="0", A="0")
    ap(c, "frewnxtshf", ["sf"], key="tsf", S="S", M="0")
    m = inmap(S, c, "tsf", TSS, M="0")
    e = ap(c, "consncl", [f0, m], A="( FVar ` 0 )", X="( STerm ` 0 )",
           B=TSS)
    ap(c, "elmapi", [e], A=SP, B="( STerm ` 0 )", C="NN0")
    return thm("ffrewnspf", "The substitution that keeps the free variable "
               "zero and replaces the free variable ` i + 1 ` by the shift "
               "~ df-tsh of the closed term ` ( S `` i ) ` is a substitution "
               "of closed terms.", f"|- ( {SF0} -> {SPF} )", S.steps)


def fnsub(S, c, F, fk, key):
    """Fact ` F : NN0 --> NN0 ` from ` fk ` : ` F : NN0 --> ( STerm ` 0 ) ` ."""
    ss = S.a1(c.s, "stermss", "( STerm ` 0 ) C_ NN0")
    ap(c, "fss", [fk, ss], key=key, F=F, A="NN0", B="( STerm ` 0 )",
       C="NN0")
    return key


def ffrewnspsh():
    S = FSteps()
    c = gf.start(S, SF0, [("sf", SF0)])
    closed(S, c)
    spfacts(S, c)
    closed(S, c, "spf", SP, "P")
    shfacts(S, c)
    TP = f"( TFRewn ` {SP} )"
    F = CO(TP, SH)
    f1 = ap(c, "fnfco", [ap(c, "tfrewnfn", ["sxP"], S=SP, V="_V"),
                         fnsub(S, c, SH, "shf", "shn")],
            F=TP, A="NN0", G=SH, B="NN0")
    f2 = ap(c, "fnfco", [S.a1(c.s, "tshfn", "TSh Fn NN0"),
                         fnsub(S, c, "S", "sf", "sn")],
            F="TSh", A="NN0", G="S", B="NN0")
    ci = c.ext("x e. NN0")
    x1 = ap(ci, "peano2nn0", ["cond"], N="x")
    a = ap(ci, "fvco3", ["shf", "cond"], G=SH, A="NN0", B="( STerm ` 0 )",
           C="x", F=TP)
    b = fv2(ci, TP, ap(ci, "ffrewnshval", ["cond"], K="x"), f"( {SH} ` x )",
            "( FVar ` ( x + 1 ) )")
    d = ap(ci, "tfrewnfvar", ["sxP", x1], S=SP, V="_V", A="( x + 1 )")
    e = ap(ci, "consnp1", ["f0x", "tsx", "cond"], A="( FVar ` 0 )", V="_V",
           B=TSS, W="_V", K="x")
    S.add("eqfnfvd", f"{f1} {f2} {eqt(S, a, b, d, e)}",
          f"( {SF0} -> {F} = {TSS} )")
    return thm2("ffrewnspsh", "Substituting with ~ df-tfrewn the terms of "
                "the substitution of ~ ffrewnspf in the free variables "
                "` i + 1 ` of ~ ffrewnshf gives the shifted terms of ` S ` .",
                f"|- ( {SF0} -> {F} = {TSS} )", S.steps, ["S", "k"], ["x"])


def ffrewnshco():
    S = FSteps()
    c = gf.start(S, SF0, [("sf", SF0)])
    closed(S, c)
    shfacts(S, c)
    TH = f"( TFRewn ` {SH} )"
    F = CO(TH, "S")
    sn = fnsub(S, c, "S", "sf", "sn")
    f1 = ap(c, "fnfco", [ap(c, "tfrewnfn", ["sx"], S=SH, V="_V"), sn],
            F=TH, A="NN0", G="S", B="NN0")
    f2 = ap(c, "fnfco", [S.a1(c.s, "tshfn", "TSh Fn NN0"), sn],
            F="TSh", A="NN0", G="S", B="NN0")
    ci = c.ext("x e. NN0")
    a = ap(ci, "fvco3", ["sf", "cond"], G="S", A="NN0", B="( STerm ` 0 )",
           C="x", F=TH)
    v = ap(ci, "ffvelcdm", ["sf", "cond"], F="S", A="NN0",
           B="( STerm ` 0 )", C="x")
    b = S.add("eqcomd", ap(ci, "tfrewntsh", [v], A="( S ` x )", N="0"))
    r = ap(ci, "fvco3", ["sf", "cond"], G="S", A="NN0", B="( STerm ` 0 )",
           C="x", F="TSh")
    S.add("eqfnfvd", f"{f1} {f2} " + S.add("eqtr4d", f"{eqt(S, a, b)} {r}"),
          f"( {SF0} -> {F} = {TSS} )")
    return thm2("ffrewnshco", "Substituting with ~ df-tfrewn the free "
                "variables ` i + 1 ` of ~ ffrewnshf in the terms of a "
                "substitution of closed terms shifts them with ~ df-tsh .",
                f"|- ( {SF0} -> {F} = {TSS} )", S.steps, ["S", "k"], ["x"])


def ffrewnfshsp():
    S = FSteps()
    ph = f"( A e. ( SForm ` N ) /\\ {SF0} )"
    c = gf.start(S, ph, [("fA", "A e. ( SForm ` N )"), ("sf", SF0)])
    closed(S, c)
    shfacts(S, c)
    ap(c, "ffrewnspf", ["sf"], key="spf")

    def fcong(X, s, new, step):
        return S.cong(c.s, ("fv", ("fv", "FFRewn", X), s),
                      {X: (new, step)})[1]

    def scong(X, s, new, step):
        return S.cong(c.s, ("fv", ("fv", "FFRewn", X), s),
                      {s: (new, step)})[1]

    e1 = ap(c, "ffrewnfsh", ["fA"], A="A")
    l1 = fcong("( FSh ` A )", SP, FF("A", SH), e1)
    l2 = ap(c, "ffrewnco", ["fA", "shf", "spf"], A="A", S=SH, R=SP)
    G1 = CO(f"( TFRewn ` {SP} )", SH)
    l3 = scong("A", G1, TSS, ap(c, "ffrewnspsh", ["sf"]))
    ap(c, "ffrewncl", ["fA", "sf"], key="x", A="A")
    r1 = ap(c, "ffrewnfsh", ["x"], A=FF("A"))
    r2 = ap(c, "ffrewnco", ["fA", "sf", "shf"], A="A", S="S", R=SH)
    G2 = CO(f"( TFRewn ` {SH} )", "S")
    r3 = scong("A", G2, TSS, ap(c, "ffrewnshco", ["sf"]))
    S.add("eqtr4d", f"{eqt(S, l1, l2, l3)} {eqt(S, r1, r2, r3)}")
    return thm("ffrewnfshsp", "Substitution ~ df-ffrewn in a shifted "
               "semiformula with the substitution of ~ ffrewnspf , which "
               "keeps the free variable zero and sends the free variable "
               "` i + 1 ` to the shifted term ` ( S `` i ) ` , is the shift "
               "~ df-fsh of the substitution with ` S ` .  Used for the "
               "universal rule of the sequent calculus.",
               f"|- ( {ph} -> {FF('( FSh ` A )', SP)} = "
               f"( FSh ` {FF('A')} ) )", S.steps)


def ffrewnfsbsp():
    S = FSteps()
    ph = f"( A e. ( SForm ` 1 ) /\\ {SF0} )"
    c = gf.start(S, ph, [("fA", "A e. ( SForm ` 1 )"), ("sf", SF0)])
    closed(S, c)
    spfacts(S, c)
    closed(S, c, "spf", SP, "P")
    z = S.a1(c.s, "0nn0", "0 e. NN0")
    o = S.a1(c.s, "1nn0", "1 e. NN0")
    ap(c, "sformopshcl", ["fA"], key="f1", A="A", N="1")
    v1 = ap(c, "stermfvar", [o, z], N="1", A="0")
    e = ap(c, "ffrewnfsb", ["f1", "spf", [v1, z]], A="( FSh ` A )", N="1",
           S=SP, U="( FVar ` 0 )", K="0")
    m1 = ap(c, "ffrewnfshsp", ["fA", "sf"], A="A", N="1")
    m2 = ap(c, "tfrewnfvar", ["sxP", z], S=SP, V="_V", A="0")
    m3 = ap(c, "consn0", ["f0x", "tsx"], A="( FVar ` 0 )", V="_V", B=TSS,
            W="_V")
    t = ("ov", "0", ("fv", "FSubst", FF("( FSh ` A )", SP)),
         TF("( FVar ` 0 )", SP))
    g = S.cong(c.s, t, {
        FF("( FSh ` A )", SP): (f"( FSh ` {FF('A')} )", m1),
        TF("( FVar ` 0 )", SP): ("( FVar ` 0 )", eqt(S, m2, m3))})[1]
    S.add("eqtrd", f"{e} {g}")
    return thm("ffrewnfsbsp", "Substitution with the substitution of "
               "~ ffrewnspf in the instance of a shifted semiformula with "
               "one bound variable at the free variable zero is the "
               "instance at the free variable zero of the shift of the "
               "substitution with ` S ` .  This is the fact used by the "
               "universal rule of the sequent calculus, which Foundation "
               "proves inside LK.Derivation.rewrite .",
               f"|- ( {ph} -> {FF('( 0 ( FSubst ` ( FSh ` A ) ) ( FVar ` 0 ) )', SP)} = "
               f"( 0 ( FSubst ` ( FSh ` {FF('A')} ) ) ( FVar ` 0 ) ) )",
               S.steps)


PART9 = [ffrewnspf(), ffrewnspsh(), ffrewnshco(), ffrewnfshsp(),
         ffrewnfsbsp()]


# Semantics: the value of a term and the satisfaction of a formula after
# substitution of closed terms for the free variables.

import agent_gsnd as G  # noqa: E402
import agent_gsem1 as T1  # noqa: E402
import agent_gre3 as g3  # noqa: E402

MW = "( ( Base ` W ) ^m NN0 )"
BW = "( Base ` W )"
SRG = "W e. SRing"
DV10 = (["$d a b c d e f g h i j k l m n o p q r s t u v w x y z $."]
        + [f"$d a b c d e f g h i j k l m n o p q r s t u v w x y z {c} $."
           for c in "A B C F N S W X".split()])


def MB(X):
    return f"{X} e. {MW}"


def INDT(b="B", f="F"):
    """The free assignment induced by ` S ` under the assignments."""
    return ("mpt", "k", "NN0", G.TVT(b, ("fv", "S", "k"), f))


def IND(b="B", f="F"):
    return G.R(INDT(b, f))


P10 = f"( {SRG} /\\ {SF0} /\\ ( {MB('B')} /\\ {MB('F')} ) )"


def thm10(label, text, concl, steps):
    if not concl.startswith("|- "):
        concl = "|- " + concl
    return g1.reg(dict(label=label, lean=None, module=MOD,
                       text=f"{text}  {INFRA}", hyps=[], concl=concl,
                       steps=steps, dvlines=DV10))


def tftrans():
    """The transformation ` ( TFRewn `` S ) ` for ` agent_gre3.sidev ` ."""
    def wrap(x):
        return f"( ( TFRewn ` S ) ` {x} )"

    def eq(c, ctor, args):
        if not args:
            X = T1.cterm(ctor, [])
            return T1.ap(c, ["sv"], f"tfrewn{ctor}",
                         f"( S e. _V -> {wrap(X)} = {X} )")
        return T1.ap(c, ["sv", "a0", "b0"], f"tfrewn{ctor}",
                     f"( ( S e. _V /\\ a e. NN0 /\\ b e. NN0 ) -> "
                     f"{wrap(T1.cterm(ctor, ['a', 'b']))} = "
                     f"{T1.cterm(ctor, [wrap('a'), wrap('b')])} )")

    def nn(c, v):
        s = T1.ap(c, [v + "S", "sf"], "tfrewncl", f"( ( {v} e. ( STerm ` N ) "
                  f"/\\ {SF0} ) -> {wrap(v)} e. ( STerm ` N ) )")
        return T1.ap(c, [s], "stermelnn0", f"( {wrap(v)} e. ( STerm ` N ) "
                     f"-> {wrap(v)} e. NN0 )")
    return dict(wrap=wrap, eq=eq, nn=nn)


def ffrewnstval():
    S = T1.Steps()
    ph = f"( {P10} /\\ A e. ( STerm ` N ) )"
    base = T1.Ctx(S, ph)
    base.add("p", "simpl", "", P10)
    base.add("w", "simp1d", base.get("p"), SRG)
    base.add("sf", "simp2d", base.get("p"), SF0)
    base.add("bf", "simp3d", base.get("p"), f"( {MB('B')} /\\ {MB('F')} )")
    base.add("bm", "simpld", base.get("bf"), MB("B"))
    base.add("hA", "simpr", "", "A e. ( STerm ` N )")
    T1.ap(base, ["hA"], "stermdm", "( A e. ( STerm ` N ) -> N e. NN0 )", "n")
    nx = S.a1(ph, "nn0ex", "NN0 e. _V")
    T1.ap(base, ["sf", nx], "fex", f"( ( {SF0} /\\ NN0 e. _V ) -> S e. _V )",
          "sv")
    I = IND()
    T1.ap(base, ["w", "sf", "bf"], "frewnsasg",
          f"( ( {SRG} /\\ {SF0} /\\ ( {MB('B')} /\\ {MB('F')} ) ) -> "
          f"{MB(I)} )", "im")
    base.add("bi", "jca", f"{base.get('bm')} {base.get('im')}",
             f"( {MB('B')} /\\ {MB(I)} )")
    Tr = tftrans()
    Ls = ("B", "F", "bf", Tr)
    Rs = ("B", I, "bi", None)
    P = ("eq", T1.vtree("B", ("fv", ("fv", "TFRewn", "S"), "t")),
         T1.vtree("B", "t", I))
    BS = ("ov", "B", ("fv", T1.TVT, ("fv", "S", "k")), "F")

    def bv(c):
        k = Tr["wrap"]("( BVar ` a )")
        r1 = T1.ap(c, ["sv", "a0"], "tfrewnbvar", f"( ( S e. _V /\\ a e. "
                   f"NN0 ) -> {k} = ( BVar ` a ) )")
        _, s0 = S.cong(c.s, T1.vtree("B", k), {k: ("( BVar ` a )", r1)})
        e1 = T1.ap(c, ["w", "bf", "a0"], "tvalnbvar",
                   g3.tvi2("bvar", "B", "F", ["a"]))
        e2 = T1.ap(c, ["w", "bi", "a0"], "tvalnbvar",
                   g3.tvi2("bvar", "B", I, ["a"]))
        return S.add("eqtr4d", f"{S.add('eqtrd', f'{s0} {e1}')} {e2}")

    def fv(c):
        k = Tr["wrap"]("( FVar ` a )")
        r1 = T1.ap(c, ["sv", "a0"], "tfrewnfvar", f"( ( S e. _V /\\ a e. "
                   f"NN0 ) -> {k} = ( S ` a ) )")
        _, s0 = S.cong(c.s, T1.vtree("B", k), {k: ("( S ` a )", r1)})
        e1 = T1.ap(c, ["w", "bi", "a0"], "tvalnfvar",
                   g3.tvi2("fvar", "B", I, ["a"]))
        cs = "k = a"
        i = S.add("id", "", f"( {cs} -> {cs} )")
        new, h = S.cong(cs, BS, {"k": ("a", i)})
        q = S.add("eqid", "", f"{I} = {I}")
        e = S.add("ovexd", "", f"( {c.s} -> {T1.R(new)} e. _V )")
        e2 = S.add("fvmptd3", f"{q} {h} {c.get('a0')} {e}",
                   f"( {c.s} -> ( {I} ` a ) = {T1.R(new)} )")
        return S.add("eqtr4d", f"{s0} {S.add('eqtrd', f'{e1} {e2}')}")

    cases = dict(bv=bv, fv=fv, zero=g3.gconst(Ls, Rs, "zero"),
                 one=g3.gconst(Ls, Rs, "one"), pln=g3.gop(Ls, Rs, "pln"),
                 mun=g3.gop(Ls, Rs, "mun"))
    st = T1.induct(S, base, "N", P, cases, "A", base.get("hA"))
    S.add("ex", st)
    eq = T1.R(T1.sub(P, {"t": "A"}))
    return thm10("ffrewnstval", "The value ~ df-tvaln of a semiterm after "
                 "the substitution ~ df-tfrewn of the closed terms "
                 "` ( S `` k ) ` for the free variables is the value of the "
                 "semiterm under the free assignment that sends ` k ` to the "
                 "value of ` ( S `` k ) ` .  Proved by structural induction "
                 "with ~ stermind .",
                 f"( {P10} -> ( A e. ( STerm ` N ) -> {eq} ) )", S.steps)


class GSteps(G.Steps):
    """Steps of ` agent_gsnd ` with closed facts under a context."""

    def a1(self, ctx, ref, stmt):
        s = self.add(ref, "", stmt)
        return self.add("a1i", s, f"( {ctx} -> {stmt} )")


def ffrewnsasgc():
    S = GSteps()
    H = f"( ( {MB('B')} /\\ {MB('F')} ) /\\ X e. {BW} )"
    ph = f"( {SRG} /\\ {SF0} /\\ {H} )"
    c = G.Ctx(S, ph)
    c.add("w", "simp1", "", SRG)
    c.add("sf", "simp2", "", SF0)
    c.add("h", "simp3", "", H)
    c.add("bf", "simpld", c.get("h"), f"( {MB('B')} /\\ {MB('F')} )")
    c.add("x", "simprd", c.get("h"), f"X e. {BW}")
    c.add("b", "simpld", c.get("bf"), MB("B"))
    c.add("f", "simprd", c.get("bf"), MB("F"))
    XB = "( X Consn B )"
    c.thm("xb", "consncl", ["x", "b"], f"( ( X e. {BW} /\\ {MB('B')} ) -> "
          f"{MB(XB)} )", MB(XB))
    c.trip("ms", "xb", "b", "f")
    ck = c.ext("k e. NN0", "k0")
    ck.put("sk", "( S ` k ) e. ( STerm ` 0 )", S.add(
        "ffvelcdmd", f"{ck.get('sf')} {ck.get('k0')}",
        f"( {ck.s} -> ( S ` k ) e. ( STerm ` 0 ) )"))
    E = "( 0 ..^ 0 )"
    r1 = S.add("reseq2i", S.add("fzo0", "", f"{E} = (/)"),
               f"( {XB} |` {E} ) = ( {XB} |` (/) )")
    r1 = S.add("eqtri", f"{r1} " + S.add("res0", "", f"( {XB} |` (/) ) = (/)"))
    r2 = S.add("reseq2i", S.add("fzo0", "", f"{E} = (/)"),
               f"( B |` {E} ) = ( B |` (/) )")
    r2 = S.add("eqtri", f"{r2} " + S.add("res0", "", "( B |` (/) ) = (/)"))
    r = S.add("eqtr4i", f"{r1} {r2}")
    ck.put("r", f"( {XB} |` {E} ) = ( B |` {E} )",
           S.add("a1i", r, f"( {ck.s} -> ( {XB} |` {E} ) = ( B |` {E} ) )"))
    ck.pair("sr", "sk", "r")
    v = ck.thm("v", "tvalnreseq", ["w", "ms", "sr"],
               f"( ( {SRG} /\\ ( {MB(XB)} /\\ {MB('B')} /\\ {MB('F')} ) "
               f"/\\ ( ( S ` k ) e. ( STerm ` 0 ) /\\ ( {XB} |` {E} ) = ( B "
               f"|` {E} ) ) ) -> {G.TV(XB, '( S ` k )', 'F')} = "
               f"{G.TV('B', '( S ` k )', 'F')} )",
               f"{G.TV(XB, '( S ` k )', 'F')} = {G.TV('B', '( S ` k )', 'F')}")
    S.add("mpteq2dva", v, f"( {ph} -> {IND(XB)} = {IND()} )")
    return thm10("ffrewnsasgc", "The free assignment induced by a "
                 "substitution of closed terms does not depend on the bound "
                 "assignment, by ~ tvalnreseq .  Used under quantifiers.",
                 f"( {ph} -> {IND(XB)} = {IND()} )", S.steps)


def QT(L, X, vs=("v",)):
    v = vs[0]
    return ("ral", v, MW, ("bi", ("br", v, G.SATT(
        ("fv", ("fv", "FFRewn", X), "S")), "F"),
        ("br", v, G.SATT(X), INDT(v))))


def Q(L, X):
    return G.R(QT(L, X))


H10 = f"( {SRG} /\\ {SF0} /\\ {MB('F')} )"
IV = IND("v")


def hopen(S, P, n):
    """The context ` P ` with ` H10 ` as its first part (of ` n ` )."""
    base = G.Ctx(S, P)
    if n == 1:
        base.add("H", "id", "", H10)
    else:
        base.add("H", "simp1" if n == 3 else "simpl", "", H10)
    base.add("w", "simp1d", base.get("H"), SRG)
    base.add("sf", "simp2d", base.get("H"), SF0)
    base.add("fm", "simp3d", base.get("H"), MB("F"))
    closed(S, base)
    return base


def qopen10(base):
    c, _ = G.intro(base, QT("N", "A"), 1)
    c.pair("vt", "vm", "fm")
    c.thm("im", "frewnsasg", ["w", "sf", "vt"],
          f"( ( {SRG} /\\ {SF0} /\\ ( {MB('v')} /\\ {MB('F')} ) ) -> "
          f"{MB(IV)} )", MB(IV))
    c.pair("vi", "vm", "im")
    return c


def ffrewnsatom():
    S = GSteps()
    P = f"( {H10} /\\ {G.ST('A')} /\\ {G.ST('C')} )"
    base = hopen(S, P, 3)
    base.add("sA", "simp2", "", G.ST("A"))
    base.add("sC", "simp3", "", G.ST("C"))
    for X in "AC":
        G.tnn0(base, "s" + X, X, "N", X + "0")
    base.pair("AC", "A0", "C0")
    c = qopen10(base)
    TR_ = {X: TF(X) for X in "AC"}
    tv = {}
    for X in "AC":
        c.thm("r" + X, "tfrewncl", ["s" + X, "sf"], f"( ( {G.ST(X)} /\\ "
              f"{SF0} ) -> {G.ST(TR_[X])} )", G.ST(TR_[X]))
        G.tnn0(c, "r" + X, TR_[X], "N", "r0" + X)
        EQ = f"{G.TV('v', TR_[X], 'F')} = {G.TV('v', X, IV)}"
        e = c.thm("q" + X, "ffrewnstval", ["w", "sf", "vt"],
                  f"( ( {SRG} /\\ {SF0} /\\ ( {MB('v')} /\\ {MB('F')} ) "
                  f") -> ( {G.ST(X)} -> {EQ} ) )", f"( {G.ST(X)} -> {EQ} )")
        tv[X] = S.add("mpd", f"{c.get('s' + X)} {e}")
    c.pair("rAC", "r0A", "r0C")
    res = []
    for k, op in G.ATOMS:
        X = f"( A {op} C )"
        Y = f"( {TR_['A']} {op} {TR_['C']} )"
        LX = FF(X)
        c.thm("e" + k, f"ffrewn{k}", ["sM", "AC", "rAC"],
              f"( ( S e. ( NN0 ^m NN0 ) /\\ ( A e. NN0 /\\ C e. NN0 ) /\\ "
              f"( {TR_['A']} e. NN0 /\\ {TR_['C']} e. NN0 ) ) -> {LX} = {Y} )",
              f"{LX} = {Y}")
        l1 = G.rewsat(c, c.get("e" + k), "v", LX, Y, "F")
        e = S.via("syl3anc", c.g("w", "r0A", "r0C"), f"satn{k}b",
                  G.satb(k, op, "v", "F", TR_["A"], TR_["C"], "SRing"))
        X0 = (G.TV("v", TR_["A"], "F"), G.TV("v", TR_["C"], "F"))
        X1 = (G.TV("v", "A", IV), G.TV("v", "C", IV))
        l2 = G.drop(c, e, "vt", G.XATOM(k, *X0))
        mid = G.atomrel(c, k, tv["A"], tv["C"], X0, X1)
        e = S.via("syl3anc", c.g("w", "A0", "C0"), f"satn{k}b",
                  G.satb(k, op, "v", IV, "A", "C", "SRing"))
        rr = G.drop(c, e, "vi", G.XATOM(k, *X1))
        res.append(G.close(S, G.chain(S, l1, l2, mid, rr), 1))
    G.conj4(S, res)
    Xs = [Q("N", f"( A {op} C )") for _, op in G.ATOMS]
    return thm10("ffrewnsatom", "Satisfaction of the substitution of closed "
                 "terms for the free variables of an atom is satisfaction of "
                 "the atom with the induced free assignment, by "
                 "~ ffrewnstval .  Lemma for ~ ffrewnsind .",
                 f"( {P} -> ( ( {Xs[0]} /\\ {Xs[1]} ) /\\ ( {Xs[2]} /\\ "
                 f"{Xs[3]} ) ) )", S.steps)


def ffrewnsconst():
    S = GSteps()
    base = hopen(S, H10, 1)
    c = qopen10(base)
    res = []
    for C, ref in (("T.n", "ffrewntop"), ("F.n", "ffrewnbot")):
        LX = FF(C)
        c.thm("e" + C, ref, ["sM"], f"( S e. ( NN0 ^m NN0 ) -> {LX} = {C} )",
              f"{LX} = {C}")
        l1 = G.rewsat(c, c.get("e" + C), "v", LX, C, "F")
        if C == "T.n":
            sides = []
            for f, mk in (("F", "vt"), (IV, "vi")):
                e = S.via("syl", c.get("w"), "satntopb", f"( {SRG} -> ( v "
                          f"{G.SAT(C)} {f} <-> ( {MB('v')} /\\ {MB(f)} ) ) )")
                sides.append(S.add("mpbird", f"{c.get(mk)} {e}"))
            x = S.add("2thd", " ".join(sides))
        else:
            sides = [S.via("syl", c.get("w"), "satnbotb", f"( {SRG} -> -. "
                           f"v {G.SAT(C)} {f} )") for f in ("F", IV)]
            x = S.add("2falsed", " ".join(sides))
        res.append(G.close(S, S.add("bitrd", f"{l1} {x}"), 1))
    S.add("jca", " ".join(res))
    return thm10("ffrewnsconst", "Substitution for free variables does not "
                 "change true and false, and their satisfaction does not "
                 "depend on the free assignment.  Lemma for ~ ffrewnsind .",
                 f"( {H10} -> ( {Q('N', 'T.n')} /\\ {Q('N', 'F.n')} ) )",
                 S.steps)


def ffrewnsbin():
    S = GSteps()
    P = f"( {H10} /\\ {G.SF('A')} /\\ {G.SF('C')} )"
    rA, hA = G.rename(S, QT("N", "A"), ["u"])
    rC, hC = G.rename(S, QT("N", "C"), ["u"])
    IH = f"( {Q('N', 'A')} /\\ {Q('N', 'C')} )"
    IHR = f"( {G.R(rA)} /\\ {G.R(rC)} )"
    base = G.Ctx(S, f"( {P} /\\ {IHR} )")
    base.add("P", "simpl", "", P)
    base.add("H", "simp1d", base.get("P"), H10)
    base.add("w", "simp1d", base.get("H"), SRG)
    base.add("sf", "simp2d", base.get("H"), SF0)
    base.add("fm", "simp3d", base.get("H"), MB("F"))
    closed(S, base)
    base.add("fA", "simp2d", base.get("P"), G.SF("A"))
    base.add("fC", "simp3d", base.get("P"), G.SF("C"))
    base.add("ih", "simpr", "", IHR)
    base.add("ihA", "simpld", base.get("ih"), G.R(rA))
    base.add("ihC", "simprd", base.get("ih"), G.R(rC))
    for X in "AC":
        G.nn0of(base, "f" + X, X, "N", X + "0")
    base.pair("AC", "A0", "C0")
    c = qopen10(base)
    FR_ = {X: FF(X) for X in "AC"}
    for X in "AC":
        c.thm("q" + X, "ffrewncl", ["f" + X, "sf"], f"( ( {G.SF(X)} /\\ "
              f"{SF0} ) -> {G.SF(FR_[X])} )", G.SF(FR_[X]))
        G.nn0of(c, "q" + X, FR_[X], "N", "q0" + X)
    c.pair("qAC", "q0A", "q0C")
    ih = {}
    for X, r in (("A", rA), ("C", rC)):
        ih[X], _ = G.inst(c, c.get("ih" + X), r, [("v", c.get("vm"))])
    res = []
    for k, op, ref in G.BINS:
        X = f"( A {op} C )"
        Y = f"( {FR_['A']} {op} {FR_['C']} )"
        LX = FF(X)
        c.thm("e" + k, f"ffrewn{k}", ["sM", "AC", "qAC"],
              f"( ( S e. ( NN0 ^m NN0 ) /\\ ( A e. NN0 /\\ C e. NN0 ) /\\ "
              f"( {FR_['A']} e. NN0 /\\ {FR_['C']} e. NN0 ) ) -> {LX} = {Y} )",
              f"{LX} = {Y}")
        l1 = G.rewsat(c, c.get("e" + k), "v", LX, Y, "F")
        l2 = S.via("syl3anc", c.g("w", "q0A", "q0C"), f"satn{k}b",
                   G.satb(k, op, "v", "F", FR_["A"], FR_["C"], "SRing"))
        mid = S.add(ref, f"{ih['A']} {ih['C']}")
        rr = S.via("syl3anc", c.g("w", "A0", "C0"), f"satn{k}b",
                   G.satb(k, op, "v", IV, "A", "C", "SRing"))
        res.append(G.close(S, G.chain(S, l1, l2, mid, rr), 1))
    fin = S.add("ex", S.add("jca", " ".join(res)))
    Xs = [Q("N", f"( A {op} C )") for _, op, _ in G.BINS]
    CON = f"( {Xs[0]} /\\ {Xs[1]} )"
    bb = S.add("imbi1i", S.add("anbi12i", f"{hA} {hC}"),
               f"( ( {IH} -> {CON} ) <-> ( {IHR} -> {CON} ) )")
    S.add("sylibr", f"{fin} {bb}")
    return thm10("ffrewnsbin", "Satisfaction of the substitution for free "
                 "variables in a conjunction or a disjunction is "
                 "satisfaction with the induced free assignment if this "
                 "holds for the parts.  Lemma for ~ ffrewnsind .",
                 f"( {P} -> ( {IH} -> {CON} ) )", S.steps)


def ffrewnsquant():
    S = GSteps()
    N1 = "( N + 1 )"
    P = f"( {H10} /\\ N e. NN0 /\\ {G.SF('A', N1)} )"
    rA, hA = G.rename(S, QT(N1, "A"), ["u"])
    IH = Q(N1, "A")
    base = G.Ctx(S, f"( {P} /\\ {G.R(rA)} )")
    base.add("P", "simpl", "", P)
    base.add("H", "simp1d", base.get("P"), H10)
    base.add("w", "simp1d", base.get("H"), SRG)
    base.add("sf", "simp2d", base.get("H"), SF0)
    base.add("fm", "simp3d", base.get("H"), MB("F"))
    closed(S, base)
    base.add("fA", "simp3d", base.get("P"), G.SF("A", N1))
    base.add("ihA", "simpr", "", G.R(rA))
    G.nn0of(base, "fA", "A", N1, "A0")
    c = qopen10(base)
    Y = FF("A")
    c.thm("y", "ffrewncl", ["fA", "sf"], f"( ( {G.SF('A', N1)} /\\ {SF0} ) "
          f"-> {G.SF(Y, N1)} )", G.SF(Y, N1))
    G.nn0of(c, "y", Y, N1, "y0")
    ca = c.ext(f"a e. {BW}", "a")
    AV = "( a Consn v )"
    ca.thm("av", "consncl", ["a", "vm"], f"( ( a e. {BW} /\\ {MB('v')} ) -> "
           f"{MB(AV)} )", MB(AV))
    ih, _ = G.inst(ca, ca.get("ihA"), rA, [(AV, ca.get("av"))])
    ca.pair("vta", "vt", "a")
    ue = ca.thm("ue", "ffrewnsasgc", ["w", "sf", "vta"],
                f"( ( {SRG} /\\ {SF0} /\\ ( ( {MB('v')} /\\ {MB('F')} ) "
                f"/\\ a e. {BW} ) ) -> {IND(AV)} = {IV} )",
                f"{IND(AV)} = {IV}")
    e2 = S.add("breq2d", ue, f"( {ca.s} -> ( {AV} {G.SAT('A')} {IND(AV)} "
               f"<-> {AV} {G.SAT('A')} {IV} ) )")
    mida = S.add("bitrd", f"{ih} {e2}")
    res = []
    for k, q, ref, _ in G.QS:
        X = f"( {q} ` A )"
        LX = FF(X)
        QY = f"( {q} ` {Y} )"
        c.thm("e" + k, f"ffrewn{k}0", ["sf", "A0", "y0"],
              f"( ( {SF0} /\\ A e. NN0 /\\ {Y} e. NN0 ) -> {LX} = {QY} )",
              f"{LX} = {QY}")
        l1 = G.rewsat(c, c.get("e" + k), "v", LX, QY, "F")
        body, st = G.satq(k, q, "v", "F", Y, "SRing")
        e = S.via("syl2anc", c.g("w", "y0"), f"satn{k}b", st)
        l2 = G.drop(c, e, "vt", body)
        mid = S.add(ref, mida)
        body, st = G.satq(k, q, "v", IV, "A", "SRing")
        e = S.via("syl2anc", c.g("w", "A0"), f"satn{k}b", st)
        rr = G.drop(c, e, "vi", body)
        res.append(G.close(S, G.chain(S, l1, l2, mid, rr), 1))
    fin = S.add("ex", S.add("jca", " ".join(res)))
    Xs = [Q("N", f"( {q} ` A )") for _, q, _, _ in G.QS]
    CON = f"( {Xs[0]} /\\ {Xs[1]} )"
    bb = S.add("imbi1i", hA, f"( ( {IH} -> {CON} ) <-> ( {G.R(rA)} -> "
               f"{CON} ) )")
    S.add("sylibr", f"{fin} {bb}")
    return thm10("ffrewnsquant", "Satisfaction of the substitution for free "
                 "variables in a quantification is satisfaction with the "
                 "induced free assignment if this holds for the body, using "
                 "~ ffrewnsasgc .  Lemma for ~ ffrewnsind .",
                 f"( {P} -> ( {IH} -> {CON} ) )", S.steps)


def ffrewnsat():
    S = GSteps()
    ph = f"( {P10} /\\ {G.SF('A')} )"
    c = G.Ctx(S, ph)
    c.add("p", "simpl", "", P10)
    c.add("w", "simp1d", c.get("p"), SRG)
    c.add("sf", "simp2d", c.get("p"), SF0)
    c.add("bf", "simp3d", c.get("p"), f"( {MB('B')} /\\ {MB('F')} )")
    c.add("b", "simpld", c.get("bf"), MB("B"))
    c.add("f", "simprd", c.get("bf"), MB("F"))
    c.add("a", "simpr", "", G.SF("A"))
    c.trip("H", "w", "sf", "f")
    q = c.thm("q", "ffrewnsind", ["H", "a"], f"( ( {H10} /\\ {G.SF('A')} ) "
              f"-> {Q('N', 'A')} )", Q("N", "A"))
    G.inst(c, q, QT("N", "A"), [("B", c.get("b"))])
    S.add("ex", f"s{S.n}")
    return thm10("ffrewnsat", "Substitution lemma for free variables: the "
                 "substitution ~ df-ffrewn of the closed terms ` ( S `` k ) ` "
                 "for the free variables of a semiformula is satisfied "
                 "exactly when the semiformula is satisfied with the free "
                 "assignment that sends ` k ` to the value of ` ( S `` k ) ` .",
                 f"( {P10} -> ( {G.SF('A')} -> ( B {G.SAT(FF('A'))} F <-> B "
                 f"{G.SAT('A')} {IND()} ) ) )", S.steps)


def ffrewnsind():
    t = G.assemble("ffrewnsind", "Satisfaction of the substitution of "
                   "closed terms for the free variables of a semiformula is "
                   "satisfaction with the induced free assignment, for all "
                   "bound assignments.  The proof is by induction with "
                   "~ sformind .", H10, QT, "ffrewnslem", "ffrewnsatom",
                   "ffrewnsconst", "ffrewnsbin", "ffrewnsquant")
    t["text"] = t["text"].replace(G.INFRA, INFRA)
    t["dvlines"] = DV10
    return g1.reg(t)


def ffrewnslem():
    t = G.mklem("ffrewnslem", QT, "ffrewnsind")
    t["text"] = t["text"].replace(G.INFRA, INFRA)
    t["dvlines"] = DV10
    return g1.reg(t)


PART10 = [ffrewnstval(), ffrewnsasgc(), ffrewnsatom(), ffrewnsconst(),
          ffrewnsbin(), ffrewnsquant(), ffrewnslem(), ffrewnsind(),
          ffrewnsat()]

ALL = PART12 + PART3 + PART4 + PART5 + PART7 + PART8 + PART9 + PART10
import os as _os  # noqa: E402
if _os.environ.get("GFV1_FROM"):
    _i = [t["label"] for t in ALL].index(_os.environ["GFV1_FROM"])
    ALL = ALL[_i:]
