"""Recursion equations for shift and substitution in formula codes."""
AUTHOR = "opus"
INFRA = (
    "This is set.mm infrastructure for codes of formulas of arithmetic, "
    "with no Lean counterpart."
)


def R(t):
    """Renders a term tree as set.mm tokens."""
    if isinstance(t, str):
        return t
    k = t[0]
    if k == "ov":
        return f"( {R(t[1])} {R(t[2])} {R(t[3])} )"
    if k == "fv":
        return f"( {R(t[1])} ` {R(t[2])} )"
    if k == "if":
        return f"if ( {R(t[1])} , {R(t[2])} , {R(t[3])} )"
    if k == "br":
        return f"{R(t[1])} {R(t[2])} {R(t[3])}"
    if k == "mpo":
        return f"( {t[1]} e. {R(t[2])} , {t[3]} e. {R(t[4])} |-> {R(t[5])} )"
    raise ValueError(k)


def sub(t, m):
    """Replaces subterms whose rendering is a key of ` m ` ."""
    if R(t) in m:
        return m[R(t)]
    if isinstance(t, str):
        return t
    if t[0] == "mpo":
        return ("mpo", t[1], sub(t[2], m), t[3], sub(t[4], m),
                sub(t[5], m))
    return (t[0],) + tuple(sub(x, m) for x in t[1:])


class Steps:
    """Collects worksheet steps with fresh names."""

    def __init__(self):
        self.steps = []
        self.n = 0

    def add(self, ref, hyps, formula=None):
        """Adds a step and returns its name."""
        self.n += 1
        name = f"s{self.n}"
        if formula:
            self.steps.append((name, ref, hyps, formula))
        else:
            self.steps.append((name, ref, hyps))
        return name

    def via(self, syl, hyps, ref, stmt):
        """Applies ` syl ` to steps ` hyps ` and an instance of ` ref ` ."""
        r = self.add(ref, "", "|- " + stmt)
        return self.add(syl, f"{hyps} {r}")

    def a1(self, ctx, ref, stmt):
        """Adds a closed fact ` stmt ` under the context ` ctx ` ."""
        s = self.add(ref, "", "|- " + stmt)
        return self.add("a1i", s, f"|- ( {ctx} -> {stmt} )")

    def cong(self, ctx, t, m):
        """Proves ` ( ctx -> t = t' ) ` , or a biconditional for a wff.

        Returns the new term and the step name, or the old term and None
        when nothing changes.
        """
        key = R(t)
        if key in m:
            return m[key]
        if isinstance(t, str):
            return t, None
        k = t[0]
        if k == "mpo":
            body, s = self.cong(ctx, t[5], m)
            if s is None:
                return t, None
            new = ("mpo", t[1], t[2], t[3], t[4], body)
            return new, self.add("mpoeq3dv", s, self.eqf(ctx, t, new))
        if k == "ov":
            parts = [t[2], t[1], t[3]]
        elif k == "fv":
            parts = [t[1], t[2]]
        elif k == "if":
            parts = [t[1], t[2], t[3]]
        else:
            parts = [t[1], t[3]]
        res = [self.cong(ctx, p, m) for p in parts]
        if all(s is None for _, s in res):
            return t, None
        olds = list(parts)
        if k == "ov":
            new = ("ov", res[1][0], res[0][0], res[2][0])
            if res[0][1] is None:
                res, olds, ref = res[1:], olds[1:], "oveq12d"
            else:
                ref = "oveq123d"
        elif k == "fv":
            new = ("fv", res[0][0], res[1][0])
            if res[0][1] is None:
                res, olds, ref = res[1:], olds[1:], "fveq2d"
            else:
                ref = "fveq12d"
        elif k == "if":
            new = ("if", res[0][0], res[1][0], res[2][0])
            ref = "ifbieq12d"
        else:
            new = ("br", res[0][0], t[2], res[1][0])
            ref = "breq12d"
        names = []
        for old, (nt, s) in zip(olds, res):
            if s is None:
                if isinstance(old, tuple) and old[0] == "br":
                    s = self.add("biidd", "",
                                 f"|- ( {ctx} -> ( {R(old)} <-> {R(old)} ) )")
                else:
                    s = self.add("eqidd", "",
                                 f"|- ( {ctx} -> {R(old)} = {R(old)} )")
            names.append(s)
        return new, self.add(ref, " ".join(names), self.eqf(ctx, t, new))

    def eqf(self, ctx, a, b):
        """Formula of an equality or biconditional under a context."""
        if isinstance(a, tuple) and a[0] == "br":
            return f"|- ( {ctx} -> ( {R(a)} <-> {R(b)} ) )"
        return f"|- ( {ctx} -> {R(a)} = {R(b)} )"


def thm(label, text, concl, steps, dv=None):
    """Packs one theorem with no Lean counterpart."""
    out = dict(label=label, lean=None, text=f"{text}  {INFRA}", hyps=[],
               concl=concl, steps=steps)
    if dv:
        out["dvlines"] = dv
    return out


TAG = ("fv", "CTag", "x")
FST = ("fv", "CFst", "x")
SND = ("fv", "CSnd", "x")
ARG = ("fv", "CArg", "x")


def code(tag, inner):
    """The tree of ` ( ( tag NPair inner ) + 1 ) ` ."""
    return ("ov", ("ov", tag, "NPair", inner), "+", "1")


def chain(atom, conn, quant):
    """The nested ` if ` on the tag shared by both definitions."""
    return ("if", ("br", TAG, "<", "4"), code(TAG, atom),
            ("if", ("br", TAG, "<", "6"), "x",
             ("if", ("br", TAG, "<", "8"), code(TAG, conn),
              ("if", ("br", TAG, "<", "; 1 0"), code(TAG, quant), "x"))))


TS = ("ov", "k", "TSubst", "u")
FSHB = chain(
    ("ov", ("fv", "TSh", FST), "NPair", ("fv", "TSh", SND)),
    ("ov", ("fv", "g", FST), "NPair", ("fv", "g", SND)),
    ("fv", "g", ARG))
FSUBSTB = ("mpo", "k", "NN0", "u", "NN0", chain(
    ("ov", ("fv", TS, FST), "NPair", ("fv", TS, SND)),
    ("ov", ("ov", "k", ("fv", "g", FST), "u"), "NPair",
     ("ov", "k", ("fv", "g", SND), "u")),
    ("ov", ("ov", "k", "+", "1"), ("fv", "g", ARG), ("fv", "TBSh", "u"))))


def dfrec(F, body):
    return (f"|- {F} = frecs ( < , NN0 , ( x e. _V , g e. _V |-> "
            f"{R(body)} ) )")


DFS = {"df-fsh": dfrec("FSh", FSHB), "df-fsubst": dfrec("FSubst", FSUBSTB)}


def res(F, T):
    return f"( {F} |` ( 0 ..^ {T} ) )"


def mapping(body, F, T):
    """The value of the recursion step at ` T ` ."""
    return sub(body, {"x": T, "g": res(F, T)})


EXS = {}


def exsteps(S, ctx, t):
    """Proves ` ( ctx -> t e. _V ) ` for an if tree of values."""
    if isinstance(t, tuple) and t[0] == "if":
        a = exsteps(S, ctx, t[2])
        b = exsteps(S, ctx, t[3])
        return S.add("ifexd", f"{a} {b}", f"|- ( {ctx} -> {R(t)} e. _V )")
    if isinstance(t, tuple) and t[0] == "ov":
        return S.add("ovexd", "", f"|- ( {ctx} -> {R(t)} e. _V )")
    return EXS[R(t)]


def fnthm(label, F, df, dv):
    return thm(label, f"The function ` {F} ` of ~ {df} is defined on all "
               "codes.", f"|- {F} Fn NN0",
               [("d", df, "", DFS[df]), ("a", "nn0frecs1", "d")], dv)


def valthm(label, F, body, df, dv, what):
    """Unfolds the definition at ` N ` with ~ nn0frecsval ."""
    H = res(F, "N")
    P0 = f"( x = N /\\ g = {H} )"
    S = Steps()
    sx = S.add("simpl", "", f"|- ( {P0} -> x = N )")
    sg = S.add("simpr", "", f"|- ( {P0} -> g = {H} )")
    D, sb = S.cong(P0, body, {"x": ("N", sx), "g": (H, sg)})
    assert R(D) == R(mapping(body, F, "N"))
    dd = S.add(df, "", DFS[df])
    v = S.add("nn0frecsval", f"{dd} {sb}",
              f"|- ( ( N e. NN0 /\\ {R(D)} e. _V ) -> "
              f"( {F} ` N ) = {R(D)} )")
    if body[0] == "mpo":
        ne = S.add("nn0ex", "")
        de = S.add("mpoex", f"{ne} {ne}", f"|- {R(D)} e. _V")
        S.add("mpan2", f"{de} {v}")
    else:
        i = S.add("id", "", "|- ( N e. NN0 -> N e. NN0 )")
        EXS.clear()
        EXS["N"] = S.add("elexd", i)
        ex = exsteps(S, "N e. NN0", D)
        S.add("mpdan", f"{ex} {v}")
    return thm(label, f"The value of {what} at a code ` N ` , unfolded "
               f"from its definition ~ {df} with ~ nn0frecsval .",
               f"|- ( N e. NN0 -> ( {F} ` N ) = {R(D)} )", S.steps, dv)


def fsubstE(T, K, U):
    return sub(mapping(FSUBSTB, "FSubst", T)[5], {"k": K, "u": U})


def fsubstlemval():
    P = "( N e. NN0 /\\ K e. NN0 /\\ U e. NN0 )"
    S = Steps()
    n = S.add("simp1", "", f"|- ( {P} -> N e. NN0 )")
    k = S.add("simp2", "", f"|- ( {P} -> K e. NN0 )")
    u = S.add("simp3", "", f"|- ( {P} -> U e. NN0 )")
    D = mapping(FSUBSTB, "FSubst", "N")
    v = S.via("syl", n, "fsubstval",
              f"( N e. NN0 -> ( FSubst ` N ) = {R(D)} )")
    C1 = f"( {P} /\\ ( k = K /\\ u = U ) )"
    sk = S.add("simprl", "", f"|- ( {C1} -> k = K )")
    su = S.add("simprr", "", f"|- ( {C1} -> u = U )")
    E, se = S.cong(C1, D[5], {"k": ("K", sk), "u": ("U", su)})
    assert R(E) == R(fsubstE("N", "K", "U"))
    EXS.clear()
    EXS["N"] = S.add("elexd", n)
    ex = exsteps(S, P, E)
    S.add("ovmpod", f"{v} {se} {k} {u} {ex}")
    return thm(
        "fsubstlemval", "The value of ~ df-fsubst at a code ` N ` , an "
        "index ` K ` and a term ` U ` .  Lemma for the equations of "
        "substitution at each formula constructor.",
        f"|- ( {P} -> ( K ( FSubst ` N ) U ) = {R(E)} )", S.steps,
        ["$d k u $.", "$d k K $.", "$d k N $.", "$d k U $.",
         "$d u K $.", "$d u N $.", "$d u U $."])


# Constructors: stem, token, tag, arity (2 atom, 2 conn, 1 quant, 0 const).
CTORS = {
    "eq": ("=n", "0", "atom"), "ne": ("=/=n", "1", "atom"),
    "lt": ("<n", "2", "atom"), "nlt": ("-.<n", "3", "atom"),
    "top": ("T.n", "4", "const"), "bot": ("F.n", "5", "const"),
    "an": ("/\\n", "6", "conn"), "or": ("\\/n", "7", "conn"),
    "al": ("A.n", "8", "quant"), "ex": ("E.n", "9", "quant"),
}
LTS = {"4": "4lt", "6": "6lt"}


def ctor(stem, a, b=None):
    tok, _, kind = CTORS[stem]
    if kind == "const":
        return tok
    if kind == "quant":
        return f"( {tok} ` {a} )"
    return f"( {a} {tok} {b} )"


def case(F, stem):
    """The equation of ` F ` ( fsh or fsubst ) at the constructor ` stem ` ."""
    tok, t, kind = CTORS[stem]
    S = Steps()
    N0 = ctor(stem, "A", "B")
    fsh = F == "fsh"
    Fc = "FSh" if fsh else "FSubst"

    def app(x):
        """The value of the operation at ` x ` ."""
        return f"( FSh ` {x} )" if fsh else f"( K ( FSubst ` {x} ) U )"

    def tapp(x):
        """The value of the term operation at ` x ` ."""
        return f"( TSh ` {x} )" if fsh else f"( ( K TSubst U ) ` {x} )"

    if kind == "atom":
        X, Y = tapp("A"), tapp("B")
    elif kind == "conn":
        X, Y = app("A"), app("B")
    elif kind == "quant":
        X = ("( FSh ` A )" if fsh else
             "( ( K + 1 ) ( FSubst ` A ) ( TBSh ` U ) )")
    AB = "( A e. NN0 /\\ B e. NN0 )"
    KU = "( K e. NN0 /\\ U e. NN0 )"
    XY = f"( {X} e. NN0 /\\ {Y} e. NN0 )" if kind in ("atom", "conn") \
        else None
    # Context and its parts.
    if kind == "const":
        P = f"{N0} e. NN0" if fsh else KU
    elif kind == "quant":
        P = (f"( A e. NN0 /\\ {X} e. NN0 )" if fsh else
             f"( {KU} /\\ A e. NN0 /\\ {X} e. NN0 )")
    else:
        P = f"( {AB} /\\ {XY} )" if fsh else f"( {KU} /\\ {AB} /\\ {XY} )"
    if fsh:
        if kind == "const":
            nn = S.add("id", "", f"|- ( {P} -> {P} )")
        else:
            ab = S.add("simpl", "", f"|- ( {P} -> "
                       f"{'A e. NN0' if kind == 'quant' else AB} )")
            ex = S.add("simpr", "", f"|- ( {P} -> "
                       f"{XY if XY else X + ' e. NN0'} )")
    else:
        if kind == "const":
            k = S.add("simpl", "", f"|- ( {P} -> K e. NN0 )")
            u = S.add("simpr", "", f"|- ( {P} -> U e. NN0 )")
            nn = S.a1(P, f"fc{stem}nn0", f"{N0} e. NN0")
        else:
            k = S.add("simp1l", "", f"|- ( {P} -> K e. NN0 )")
            u = S.add("simp1r", "", f"|- ( {P} -> U e. NN0 )")
            ab = S.add("simp2", "", f"|- ( {P} -> "
                       f"{'A e. NN0' if kind == 'quant' else AB} )")
            ex = S.add("simp3", "", f"|- ( {P} -> "
                       f"{XY if XY else X + ' e. NN0'} )")
    ante = "A e. NN0" if kind == "quant" else AB

    def fact(name, stmt):
        """An instance of a constructor fact under the context."""
        if kind == "const":
            return S.a1(P, name, stmt)
        return S.via("syl", ab, name, f"( {ante} -> {stmt} )")

    if kind != "const":
        nn = fact(f"fc{stem}nn0", f"{N0} e. NN0")
    # Unfold the definition.
    if fsh:
        D = mapping(FSHB, "FSh", N0)
        v = S.via("syl", nn, "fshval",
                  f"( {N0} e. NN0 -> ( FSh ` {N0} ) = {R(D)} )")
        E = D
        lhs = f"( FSh ` {N0} )"
    else:
        E = fsubstE(N0, "K", "U")
        lhs = f"( K ( FSubst ` {N0} ) U )"
        v = S.via("syl3anc", f"{nn} {k} {u}", "fsubstlemval",
                  f"( ( {N0} e. NN0 /\\ K e. NN0 /\\ U e. NN0 ) -> "
                  f"{lhs} = {R(E)} )")
    # Evaluate the nested if.
    TG = f"( CTag ` {N0} )"
    tageq = fact(f"fc{stem}tag", f"{TG} = {t}")
    lim = {"atom": "4", "const": "6", "conn": "8", "quant": "; 1 0"}[kind]
    nlim = {"const": "4", "conn": "6", "quant": "8"}.get(kind)
    cur = v
    while True:
        c = E[1][3]
        if c == lim:
            cnd = fact(f"fc{stem}taglt", f"{TG} < {c}")
            i = S.add("iftrued", cnd, f"|- ( {P} -> {R(E)} = {R(E[2])} )")
            cur = S.add("eqtrd", f"{cur} {i}")
            E = E[2]
            break
        if c == nlim:
            cnd = fact(f"fc{stem}tagnlt", f"-. {TG} < {c}")
        else:
            br = S.add("breq1d", tageq,
                       f"|- ( {P} -> ( {TG} < {c} <-> {t} < {c} ) )")
            r1 = S.add(f"{c}re", "")
            r2 = S.add(f"{t}re", "")
            ns = S.add("ltnsymi", f"{r1} {r2}",
                       f"|- ( {c} < {t} -> -. {t} < {c} )")
            lt = S.add(f"{c}lt{t}", "")
            n = S.add("ax-mp", f"{lt} {ns}")
            n = S.add("a1i", n, f"|- ( {P} -> -. {t} < {c} )")
            cnd = S.add("mtbird", f"{n} {br}")
        i = S.add("iffalsed", cnd, f"|- ( {P} -> {R(E)} = {R(E[3])} )")
        cur = S.add("eqtrd", f"{cur} {i}")
        E = E[3]
    # Rewrite the selected branch.
    if kind == "const":
        rhs = N0
    else:
        m = {TG: (t, tageq)}
        H = res(Fc, N0)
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
                h1 = S.add("fveq2d", pe, f"|- ( {P} -> ( {H} ` ( {pr} ` "
                           f"{N0} ) ) = ( {H} ` {Z} ) )")
                zn = S.add(sp, ab) if sp else ab
                lt = fact(f"fc{stem}{sl}", f"{Z} < {N0}")
                h2 = S.via("syl3anc", f"{nn} {zn} {lt}", "nn0frecsres",
                           f"( ( {N0} e. NN0 /\\ {Z} e. NN0 /\\ {Z} < {N0} "
                           f") -> ( {H} ` {Z} ) = ( {Fc} ` {Z} ) )")
                m[f"( {H} ` ( {pr} ` {N0} ) )"] = (
                    f"( {Fc} ` {Z} )", S.add("eqtrd", f"{h1} {h2}"))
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
    if fsh and kind == "const":
        a = S.add(f"fc{stem}nn0", "")
        S.add("ax-mp", f"{a} {cur}")
        return thm(f"fsh{stem}", TEXTS[stem][0] + " " + SHTXT,
                   f"|- {lhs} = {rhs}", S.steps)
    label = f"{F}{stem}"
    text = TEXTS[stem][0 if fsh else 1] + " " + (SHTXT if fsh else SUBTXT)
    return thm(label, text, f"|- ( {P} -> {lhs} = {rhs} )", S.steps)


SHTXT = "Equation of the shift of free variables ~ df-fsh ."
SUBTXT = "Equation of the substitution ~ df-fsubst ."
TEXTS = {
    "eq": ("The shift of an equation shifts both terms with ~ df-tsh .",
           "Substitution in an equation substitutes in both terms with "
           "~ df-tsubst ."),
    "ne": ("The shift of a negated equation shifts both terms.",
           "Substitution in a negated equation substitutes in both terms."),
    "lt": ("The shift of an order comparison shifts both terms.",
           "Substitution in an order comparison substitutes in both "
           "terms."),
    "nlt": ("The shift of a negated order comparison shifts both terms.",
            "Substitution in a negated order comparison substitutes in "
            "both terms."),
    "top": ("The shift leaves the true formula unchanged.",
            "Substitution leaves the true formula unchanged."),
    "bot": ("The shift leaves the false formula unchanged.",
            "Substitution leaves the false formula unchanged."),
    "an": ("The shift of a conjunction shifts both parts.",
           "Substitution in a conjunction substitutes in both parts."),
    "or": ("The shift of a disjunction shifts both parts.",
           "Substitution in a disjunction substitutes in both parts."),
    "al": ("The shift of a universal quantification shifts its body.",
           "Substitution in a universal quantification substitutes in the "
           "body for the next index the term shifted with ~ df-tbsh ."),
    "ex": ("The shift of an existential quantification shifts its body.",
           "Substitution in an existential quantification substitutes in "
           "the body for the next index the term shifted with ~ df-tbsh ."),
}
STEMS = ["eq", "ne", "lt", "nlt", "top", "bot", "an", "or", "al", "ex"]

ALL = (
    [
        fnthm("fshfn", "FSh", "df-fsh", ["$d g x $."]),
        valthm("fshval", "FSh", FSHB, "df-fsh",
               ["$d g x $.", "$d g N $.", "$d x N $."],
               "the shift of free variables ` FSh `"),
    ]
    + [case("fsh", s) for s in STEMS]
    + [
        fnthm("fsubstfn", "FSubst", "df-fsubst", ["$d g k u x $."]),
        valthm("fsubstval", "FSubst", FSUBSTB, "df-fsubst",
               ["$d g k u x $.", "$d g N $.", "$d k N $.", "$d u N $.",
                "$d x N $."],
               "the substitution ` FSubst `"),
        fsubstlemval(),
    ]
    + [case("fsubst", s) for s in STEMS]
)
