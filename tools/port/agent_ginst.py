"""Instances of the abstract incompleteness theorems at coded theories.

The abstract theorems of `agent_gaprv.py` are stated for classes ` S ` ,
` P ` , ` I ` , ` Z ` .  Here ` S ` is the set of coded sentences
` ( SForm ` 0 ) ` , ` P ` the formulas provable from a set ` T ` , ` I ` the
implication ` ->n ` restricted to sentences and ` Z ` the false formula
` F.n ` .  The provability operator and its fixed points stay hypotheses.
"""
import re

AUTHOR = "opus"
LIBRARY = "the Foundation library for Lean"
MOD = "Foundation.FirstOrder.Incompleteness.ProvabilityAbstraction.Basic"

S = "( SForm ` 0 )"
P = "{ p | T |-n p }"
I = f"( ->n |` ( {S} X. {S} ) )"
Z = "F.n"
BOUND = ["p", "q", "x", "y", "z"]


def r(t, mode):
    """Renders a term tree, ` mode ` is "I" (abstract) or "n" (concrete)."""
    if isinstance(t, str):
        return t
    if t[0] == "I":
        op = I if mode == "I" else "->n"
        return f"( {r(t[1], mode)} {op} {r(t[2], mode)} )"
    return f"( {t[1]} ` {r(t[2], mode)} )"


def w(f, mode):
    """Renders a wff tree."""
    if f[0] == "prv":
        if mode == "I":
            return f"{r(f[1], 'I')} e. {P}"
        return f"T |-n {r(f[1], 'n')}"
    if f[0] == "-.":
        return f"-. {w(f[1], mode)}"
    return f"( {w(f[1], mode)} {f[0]} {w(f[2], mode)} )"


def hasi(t):
    """Tells whether a term uses the implication ` I ` ."""
    return not isinstance(t, str) and (t[0] == "I" or
                                       any(hasi(c) for c in t[2:]))


def imp(a, b):
    return ("I", a, b)


def fv(a, f="B"):
    return ("fv", f, a)


def prv(t):
    return ("prv", t)


def neg(f):
    return ("-.", f)


class Pf:
    """Collects proof steps; ` ctx ` is the antecedent of deductions."""

    def __init__(self, ctx="ph"):
        self.ctx = ctx
        self.steps = []
        self.n = 0
        self.atoms = {}
        self.ops = {}
        self.memo = {}

    def raw(self, ref, refs, formula):
        self.n += 1
        name = f"s{self.n}"
        self.steps.append((name, ref, " ".join(refs), formula))
        return name

    def d(self, ref, refs, s):
        """Adds a step ` ( ctx -> s ) ` ."""
        return self.raw(ref, refs, f"|- ( {self.ctx} -> {s} )")

    def fbot(self):
        """Proves ` ( ctx -> F.n e. S ) ` ."""
        if "fbot" not in self.memo:
            a = self.raw("0nn0", [], "|- 0 e. NN0")
            b = self.raw("sformbot", [], f"|- ( 0 e. NN0 -> F.n e. {S} )")
            c = self.raw("ax-mp", [a, b], f"|- F.n e. {S}")
            self.memo["fbot"] = self.d("a1i", [c], f"F.n e. {S}")
        return self.memo["fbot"]

    def mem(self, t):
        """Proves ` ( ctx -> tN e. S ) ` ."""
        key = ("mem", r(t, "n"))
        if key in self.memo:
            return self.memo[key]
        if isinstance(t, str):
            out = self.fbot() if t == Z else self.atoms[t]
        elif t[0] == "fv":
            out = self.d("ffvelcdmd", [self.ops[t[1]], self.mem(t[2])],
                         f"{r(t, 'n')} e. {S}")
        else:
            a, b = r(t[1], "n"), r(t[2], "n")
            c = self.raw("lkndimcl", [], f"|- ( ( {a} e. {S} /\\ {b} e. {S}"
                         f" ) -> ( {a} ->n {b} ) e. {S} )")
            out = self.d("syl2anc", [self.mem(t[1]), self.mem(t[2]), c],
                         f"{r(t, 'n')} e. {S}")
        self.memo[key] = out
        return out

    def eq(self, t):
        """Proves ` ( ctx -> tI = tN ) ` , or None when they agree."""
        if not hasi(t):
            return None
        key = ("eq", r(t, "n"))
        if key in self.memo:
            return self.memo[key]
        if t[0] == "fv":
            out = self.d("fveq2d", [self.eq(t[2])],
                         f"{r(t, 'I')} = {r(t, 'n')}")
        else:
            ea, eb = self.eq(t[1]), self.eq(t[2])
            aI, bI = r(t[1], "I"), r(t[2], "I")
            aN, bN = r(t[1], "n"), r(t[2], "n")
            mid = f"( {aN} {I} {bN} )"
            c = self.raw("ovres", [], f"|- ( ( {aN} e. {S} /\\ {bN} e. {S} )"
                         f" -> {mid} = ( {aN} ->n {bN} ) )")
            s2 = self.d("syl2anc", [self.mem(t[1]), self.mem(t[2]), c],
                        f"{mid} = {r(t, 'n')}")
            if ea or eb:
                if ea and eb:
                    lab, refs = "oveq12d", [ea, eb]
                elif ea:
                    lab, refs = "oveq1d", [ea]
                else:
                    lab, refs = "oveq2d", [eb]
                s1 = self.d(lab, refs, f"( {aI} {I} {bI} ) = {mid}")
                out = self.d("eqtrd", [s1, s2], f"{r(t, 'I')} = {r(t, 'n')}")
            else:
                out = s2
        self.memo[key] = out
        return out

    def bi(self, f):
        """Proves ` ( ctx -> ( fI <-> fN ) ) ` ."""
        key = ("bi", w(f, "n"))
        if key in self.memo:
            return self.memo[key]
        goal = f"( {w(f, 'I')} <-> {w(f, 'n')} )"
        if f[0] == "prv":
            tN = r(f[1], "n")
            c = self.raw("prvnincel", [],
                         f"|- ( {tN} e. {P} <-> T |-n {tN} )")
            base = self.d("a1i", [c], f"( {tN} e. {P} <-> T |-n {tN} )")
            e = self.eq(f[1])
            if e:
                e1 = self.d("eleq1d", [e], f"( {r(f[1], 'I')} e. {P} <-> "
                            f"{tN} e. {P} )")
                out = self.d("bitrd", [e1, base], goal)
            else:
                out = base
        elif f[0] == "-.":
            out = self.d("notbid", [self.bi(f[1])], goal)
        else:
            lab = {"->": "imbi12d", "/\\": "anbi12d"}[f[0]]
            out = self.d(lab, [self.bi(f[1]), self.bi(f[2])], goal)
        self.memo[key] = out
        return out

    def toI(self, f, s):
        """From ` ( ctx -> fN ) ` get ` ( ctx -> fI ) ` ."""
        return self.d("mpbird", [s, self.bi(f)], w(f, "I"))

    def fromI(self, f, s):
        """From ` ( ctx -> fI ) ` get ` ( ctx -> fN ) ` ."""
        return self.d("mpbid", [s, self.bi(f)], w(f, "n"))


def dvs(t):
    words = set(t["concl"].split())
    for _, h in t["hyps"]:
        words.update(h.split())
    used = set(words)
    for st in t["steps"]:
        used.update(st[3].split())
    bv = [v for v in BOUND if v in used]
    cv = sorted(v for v in words if re.fullmatch(r"[A-Z]", v)) + ["ph"]
    out = []
    if len(bv) > 1:
        out.append("$d " + " ".join(bv) + " $.")
    for b in bv:
        out.append(f"$d {b} {' '.join(cv)} $.")
    return out


def thm(label, text, hyps, concl, steps, lean=None):
    t = dict(label=label, lean=lean, module=MOD, text=text, hyps=list(hyps),
             concl=concl, steps=steps)
    t["dvlines"] = dvs(t)
    return t


ALL = []
ALLS = f"A. x e. {S} A. y e. {S}"
X, Y = "x", "y"

# Membership in the set of provable formulas.
pf = Pf()
a = pf.raw("breq2", [], "|- ( p = A -> ( T |-n p <-> T |-n A ) )")
b = pf.raw("elab3g", [a], f"|- ( ( T |-n A -> A e. _V ) -> ( A e. {P} <-> "
           "T |-n A ) )")
c = pf.raw("prvnrel", [], "|- Rel |-n")
d = pf.raw("brrelex2i", [c], "|- ( T |-n A -> A e. _V )")
pf.raw("ax-mp", [d, b], f"|- ( A e. {P} <-> T |-n A )")
ALL.append(thm(
    "prvnincel",
    "Membership in the class of formulas provable from ` T ` , the class "
    "that plays the role of the provable sentences in the instances of the "
    "abstract incompleteness theorems such as ~ prvninc2 .",
    [], f"|- ( A e. {P} <-> T |-n A )", pf.steps))

# The implication on sentences.
pf = Pf()
fp = "( ( FNeg ` p ) \\/n q )"
a = pf.raw("ovex", [], f"|- {fp} e. _V")
b = pf.raw("a1i", [a], f"|- ( ( p e. NN0 /\\ q e. NN0 ) -> {fp} e. _V )")
c = pf.raw("rgen2", [b], f"|- A. p e. NN0 A. q e. NN0 {fp} e. _V")
d = pf.raw("df-imn", [], f"|- ->n = ( p e. NN0 , q e. NN0 |-> {fp} )")
d = pf.raw("fnmpo", [d], f"|- ( A. p e. NN0 A. q e. NN0 {fp} e. _V "
           "-> ->n Fn ( NN0 X. NN0 ) )")
e = pf.raw("ax-mp", [c, d], "|- ->n Fn ( NN0 X. NN0 )")
f = pf.raw("sformss", [], f"|- {S} C_ NN0")
g = pf.raw("xpss12", [], f"|- ( ( {S} C_ NN0 /\\ {S} C_ NN0 ) -> ( {S} X. "
           f"{S} ) C_ ( NN0 X. NN0 ) )")
h = pf.raw("mp2an", [f, f, g], f"|- ( {S} X. {S} ) C_ ( NN0 X. NN0 )")
i = pf.raw("fnssres", [], f"|- ( ( ->n Fn ( NN0 X. NN0 ) /\\ ( {S} X. {S} ) "
           f"C_ ( NN0 X. NN0 ) ) -> {I} Fn ( {S} X. {S} ) )")
j = pf.raw("mp2an", [e, h, i], f"|- {I} Fn ( {S} X. {S} )")
pf.ctx = f"( x e. {S} /\\ y e. {S} )"
pf.atoms = {X: pf.d("simpl", [], f"x e. {S}"),
            Y: pf.d("simpr", [], f"y e. {S}")}
k = pf.eq(imp(X, Y))
m = pf.d("eqeltrd", [k, pf.mem(imp(X, Y))], f"( x {I} y ) e. {S}")
n = pf.raw("rgen2", [m], f"|- {ALLS} ( x {I} y ) e. {S}")
FI = f"{I} : ( {S} X. {S} ) --> {S}"
o = pf.raw("ffnov", [], f"|- ( {FI} <-> ( {I} Fn ( {S} X. {S} ) /\\ "
           f"{ALLS} ( x {I} y ) e. {S} ) )")
pf.raw("mpbir2an", [j, n, o], f"|- {FI}")
ALL.append(thm(
    "prvnincf",
    "Implication ` ->n ` restricted to the coded sentences "
    "` ( SForm `` 0 ) ` is an operation on them, the hypothesis on ` I ` of "
    "the abstract theorems such as ~ aprvinc2 .",
    [], f"|- {FI}", pf.steps))

# Implication between sentences and provability.
pf = Pf(f"( A e. {S} /\\ C e. {S} )")
pf.atoms = {"A": pf.d("simpl", [], f"A e. {S}"),
            "C": pf.d("simpr", [], f"C e. {S}")}
pf.bi(prv(imp("A", "C")))
ALL.append(thm(
    "prvnincov",
    "For sentences ` A ` and ` C ` , the restricted implication of "
    "~ prvnincf gives ` ( A ->n C ) ` (by ~ ovres ), so it is provable from "
    "` T ` exactly when ` ( A ->n C ) ` is.",
    [], f"|- ( ( A e. {S} /\\ C e. {S} ) -> ( {w(prv(imp('A', 'C')), 'I')} "
    f"<-> T |-n ( A ->n C ) ) )", pf.steps))

# Modus ponens.
pf = Pf(f"( x e. {S} /\\ y e. {S} )")
pf.atoms = {X: pf.d("simpl", [], f"x e. {S}"),
            Y: pf.d("simpr", [], f"y e. {S}")}
a = pf.raw("prvndmp", [], f"|- ( ( y e. {S} /\\ T |-n x /\\ T |-n ( x ->n y "
           ") ) -> T |-n y )")
b = pf.raw("3exp", [a], f"|- ( y e. {S} -> ( T |-n x -> ( T |-n ( x ->n y ) "
           "-> T |-n y ) ) )")
c = pf.d("syl", [pf.atoms[Y], b], "( T |-n x -> ( T |-n ( x ->n y ) -> "
         "T |-n y ) )")
d = pf.d("impd", [c], "( ( T |-n x /\\ T |-n ( x ->n y ) ) -> T |-n y )")
hyp = ("/\\", prv(X), prv(imp(X, Y)))
MPW = f"( {w(hyp, 'I')} -> y e. {P} )"
e = pf.d("3imtr4d", [d, pf.bi(hyp), pf.bi(prv(Y))], MPW)
pf.raw("rgen2", [e], f"|- {ALLS} {MPW}")
ALL.append(thm(
    "prvnincmp",
    "The formulas provable from any class ` T ` are closed under modus "
    "ponens for the restricted implication of ~ prvnincf , the modus ponens "
    "hypothesis of the abstract theorems such as ~ aprvinc2 .  From "
    "~ prvndmp .",
    [], f"|- {ALLS} {MPW}", pf.steps))


def axiom(label, text, nv, body, lem, lemctx):
    """Axiom scheme lemma ` ( T e. V -> A. ... body ) ` ."""
    vs = "xyz"[:nv]
    ms = [f"{v} e. {S}" for v in vs]
    inner = ms[0] if nv == 1 else "( " + " /\\ ".join(ms) + " )"
    pf = Pf(f"( T e. V /\\ {inner} )")
    if nv == 1:
        pf.atoms = {"x": pf.d("simpr", [], ms[0])}
    elif nv == 2:
        pf.atoms = {"x": pf.d("simprl", [], ms[0]),
                    "y": pf.d("simprr", [], ms[1])}
    else:
        pf.atoms = {v: pf.d(f"simpr{k + 1}", [], ms[k])
                    for k, v in enumerate(vs)}
    f = prv(body)
    if lemctx:
        s = pf.raw(lem, [], f"|- ( {pf.ctx} -> {w(f, 'n')} )")
    else:
        tv = pf.d("simpl", [], "T e. V")
        c = pf.raw(lem, [], f"|- ( ( T e. V /\\ {ms[0]} /\\ {ms[1]} ) -> "
                   f"{w(f, 'n')} )")
        s = pf.d("syl3anc", [tv, pf.atoms["x"], pf.atoms["y"], c],
                 w(f, "n"))
    q = pf.toI(f, s)
    quant = " ".join(f"A. {v} e. {S}" for v in vs)
    lab = {1: "ralrimiva", 2: "ralrimivva", 3: "ralrimivvva"}[nv]
    concl = f"|- ( T e. V -> {quant} {w(f, 'I')} )"
    pf.raw(lab, [q], concl)
    return thm(label, text, [], concl, pf.steps)


ALL.append(axiom(
    "prvninck",
    "The axiom K holds for provability from any set ` T ` with the "
    "restricted implication of ~ prvnincf , the hypothesis on axiom K of "
    "the abstract theorems such as ~ aprvinc2 .  From ~ prvndax1 .",
    2, imp(X, imp(Y, X)), "prvndax1", False))
ALL.append(axiom(
    "prvnincs",
    "The axiom S holds for provability from any set ` T ` with the "
    "restricted implication of ~ prvnincf , the hypothesis on axiom S of "
    "the abstract theorems such as ~ aprvinc2 .  From ~ prvndax2 .",
    3, imp(imp(X, imp(Y, "z")), imp(imp(X, Y), imp(X, "z"))), "prvndax2",
    True))
ALL.append(axiom(
    "prvnincdn",
    "Double negation elimination holds for provability from any set ` T ` "
    "with the restricted implication of ~ prvnincf and the false formula "
    "` F.n ` , the hypothesis of the abstract theorems such as "
    "~ aprvinc1b .  From ~ prvndax3 .",
    1, imp(imp(imp(X, Z), Z), X), "prvndax3", True))

# D1 in abstract form.
HB = ("hb", f"|- ( ph -> B : {S} --> {S} )")
HD1 = ("hd1", f"|- ( ph -> A. x e. {S} ( T |-n x -> T |-n ( B ` x ) ) )")
pf = Pf(f"( ph /\\ x e. {P} )")
a = pf.d("simpr", [], f"x e. {P}")
c1 = pf.raw("prvnincel", [], f"|- ( x e. {P} <-> T |-n x )")
b = pf.d("sylib", [a, c1], "T |-n x")
c2 = pf.raw("prvnsf", [], f"|- ( T |-n x -> x e. {S} )")
c = pf.d("syl", [b, c2], f"x e. {S}")
h = pf.d("adantr", ["hd1"], body := HD1[1][len("|- ( ph -> "):-2])
c3 = pf.raw("rspa", [], f"|- ( ( {body} /\\ x e. {S} ) -> ( T |-n x -> "
            "T |-n ( B ` x ) ) )")
d = pf.d("syl2anc", [h, c, c3], "( T |-n x -> T |-n ( B ` x ) )")
e = pf.d("mpd", [b, d], "T |-n ( B ` x )")
c4 = pf.raw("prvnincel", [], f"|- ( ( B ` x ) e. {P} <-> T |-n ( B ` x ) )")
g = pf.d("sylibr", [e, c4], f"( B ` x ) e. {P}")
D1W = f"A. x e. {P} ( B ` x ) e. {P}"
pf.raw("ralrimiva", [g], f"|- ( ph -> {D1W} )")
ALL.append(thm(
    "prvnincd1",
    "The derivability condition D1 for an operator ` B ` on the coded "
    "sentences, stated with ` |-n ` , gives D1 in the form of the abstract "
    "theorems such as ~ aprvinc2 , where the provable sentences are the "
    "class of ~ prvnincel .",
    [HD1], f"|- ( ph -> {D1W} )", pf.steps))


def ralconv(label, text, nv, f, hname, op=None):
    """Turns ` ( ph -> A. x e. S fN ) ` into ` ( ph -> A. x e. S fI ) ` ."""
    vs = "xy"[:nv]
    quant = " ".join(f"A. {v} e. {S}" for v in vs)
    hc = (hname, f"|- ( ph -> {quant} {w(f, 'n')} )")
    ms = [f"{v} e. {S}" for v in vs]
    inner = ms[0] if nv == 1 else f"( {ms[0]} /\\ {ms[1]} )"
    pf = Pf(f"( ph /\\ {inner} )")
    if nv == 1:
        pf.atoms = {"x": pf.d("simpr", [], ms[0])}
        rs = pf.raw("rsp", [], f"|- ( {quant} {w(f, 'n')} -> ( {ms[0]} -> "
                    f"{w(f, 'n')} ) )")
    else:
        pf.atoms = {"x": pf.d("simprl", [], ms[0]),
                    "y": pf.d("simprr", [], ms[1])}
        rs = pf.raw("rsp2", [], f"|- ( {quant} {w(f, 'n')} -> ( {inner} -> "
                    f"{w(f, 'n')} ) )")
    hyps = [hc]
    if op:
        hyps = [(f"h{op.lower()}", f"|- ( ph -> {op} : {S} --> {S} )"), hc]
        pf.ops = {op: pf.d("adantr", [hyps[0][0]], f"{op} : {S} --> {S}")}
    s1 = pf.raw("syl", [hname, rs], f"|- ( ph -> ( {inner} -> "
                f"{w(f, 'n')} ) )")
    s2 = pf.raw("imp", [s1], f"|- ( {pf.ctx} -> {w(f, 'n')} )")
    q = pf.toI(f, s2)
    lab = {1: "ralrimiva", 2: "ralrimivva"}[nv]
    concl = f"|- ( ph -> {quant} {w(f, 'I')} )"
    pf.raw(lab, [q], concl)
    return thm(label, text, hyps, concl, pf.steps)


D2F = prv(imp(fv(imp(X, Y)), imp(fv(X), fv(Y))))
D3F = prv(imp(fv(X), fv(fv(X))))
KRF = ("->", prv(fv(X)), prv(X))
ROSF = ("->", prv(imp(X, Z)), prv(imp(fv(X, "R"), Z)))
ALL.append(ralconv(
    "prvnincd2",
    "The derivability condition D2 for an operator ` B ` on the coded "
    "sentences, stated with ` |-n ` and ` ->n ` , gives D2 in the form of "
    "the abstract theorems such as ~ aprvinc2 .",
    2, D2F, "hd2", "B"))
ALL.append(ralconv(
    "prvnincd3",
    "The derivability condition D3 for an operator ` B ` on the coded "
    "sentences, stated with ` |-n ` and ` ->n ` , gives D3 in the form of "
    "the abstract theorems such as ~ aprvinc2 .",
    1, D3F, "hd3", "B"))
ALL.append(ralconv(
    "prvninckr",
    "The Kreisel condition (soundness of ` B ` with respect to ` T ` ) "
    "stated with ` |-n ` gives the Kreisel condition in the form of the "
    "abstract theorem ~ aprvinc1b .",
    1, KRF, "hkr"))
ALL.append(ralconv(
    "prvnincrc",
    "The Rosser condition for an operator ` R ` on the coded sentences, "
    "stated with ` |-n ` and ` ->n ` , gives the Rosser condition in the "
    "form of the abstract theorem ~ aprvrosi .",
    1, ROSF, "hros", "R"))

# A refuted negation gives a refuted implication to falsity.
S3 = f"( T C_ {S} /\\ T e. V /\\ A e. {S} )"
U = "( T u. { A } )"
pf = Pf(f"( {S3} /\\ T |-n ( FNeg ` A ) )")
ts = pf.d("simpl1", [], f"T C_ {S}")
tv = pf.d("simpl2", [], "T e. V")
am = pf.d("simpl3", [], f"A e. {S}")
nf = pf.d("simpr", [], "T |-n ( FNeg ` A )")
a = pf.d("snssd", [am], f"{{ A }} C_ {S}")
us = pf.d("unssd", [ts, a], f"{U} C_ {S}")
c = pf.raw("snex", [], "|- { A } e. _V")
c = pf.d("a1i", [c], "{ A } e. _V")
c2 = pf.raw("unexg", [], f"|- ( ( T e. V /\\ {{ A }} e. _V ) -> {U} e. _V )")
ue = pf.d("syl2anc", [tv, c, c2], f"{U} e. _V")
c3 = pf.raw("snidg", [], f"|- ( A e. {S} -> A e. {{ A }} )")
a2 = pf.d("syl", [am, c3], "A e. { A }")
c3 = pf.raw("elun2", [], f"|- ( A e. {{ A }} -> A e. {U} )")
a3 = pf.d("syl", [a2, c3], f"A e. {U}")
c4 = pf.raw("prvnax", [], f"|- ( ( {U} C_ {S} /\\ {U} e. _V /\\ A e. {U} ) "
            f"-> {U} |-n A )")
ua = pf.d("syl3anc", [us, ue, a3, c4], f"{U} |-n A")
c5 = pf.raw("ssun1", [], f"|- T C_ {U}")
c5 = pf.d("a1i", [c5], f"T C_ {U}")
c6 = pf.raw("prvnss", [], f"|- ( ( T C_ {U} /\\ {U} e. _V /\\ T |-n "
            f"( FNeg ` A ) ) -> {U} |-n ( FNeg ` A ) )")
un = pf.d("syl3anc", [c5, ue, nf, c6], f"{U} |-n ( FNeg ` A )")
c7 = pf.raw("prvndcon", [], f"|- ( ( F.n e. {S} /\\ {U} |-n A /\\ {U} |-n "
            f"( FNeg ` A ) ) -> {U} |-n F.n )")
uz = pf.d("syl3anc", [pf.fbot(), ua, un, c7], f"{U} |-n F.n")
c8 = pf.raw("prvnddedr", [], f"|- ( A e. {S} -> ( {U} |-n F.n -> T |-n "
            "( A ->n F.n ) ) )")
c9 = pf.d("syl", [am, c8], f"( {U} |-n F.n -> T |-n ( A ->n F.n ) )")
z = pf.d("mpd", [uz, c9], "T |-n ( A ->n F.n )")
NEGC = f"|- ( {S3} -> ( T |-n ( FNeg ` A ) -> T |-n ( A ->n F.n ) ) )"
pf.raw("ex", [z], NEGC)
ALL.append(thm(
    "prvnincneg",
    "If a set of sentences ` T ` proves the negation of a sentence ` A ` , "
    "then it proves ` ( A ->n F.n ) ` , by the deduction theorem "
    "~ prvnddedr and ~ prvndcon .",
    [], NEGC, pf.steps))


# Main theorems.
G, A, K, Q = "G", "A", "K", "Q"
HYPS = {
    "ht": "|- ( ph -> T e. V )",
    "hss": f"|- ( ph -> T C_ {S} )",
    "hb": HB[1],
    "hd1": HD1[1],
    "hd2": f"|- ( ph -> {ALLS} {w(D2F, 'n')} )",
    "hd3": f"|- ( ph -> A. x e. {S} {w(D3F, 'n')} )",
    "hkr": f"|- ( ph -> A. x e. {S} {w(KRF, 'n')} )",
    "hg": f"|- ( ph -> G e. {S} )",
    "hg1": f"|- ( ph -> {w(prv(imp(G, imp(fv(G), Z))), 'n')} )",
    "hg2": f"|- ( ph -> {w(prv(imp(imp(fv(G), Z), G)), 'n')} )",
    "ha": f"|- ( ph -> A e. {S} )",
    "hkk": f"|- ( ph -> K e. {S} )",
    "hk1": f"|- ( ph -> {w(prv(imp(K, imp(fv(K), A))), 'n')} )",
    "hk2": f"|- ( ph -> {w(prv(imp(imp(fv(K), A), K)), 'n')} )",
    "hr": f"|- ( ph -> R : {S} --> {S} )",
    "hr1": f"|- ( ph -> A. x e. {S} ( T |-n x -> T |-n ( R ` x ) ) )",
    "hros": f"|- ( ph -> A. x e. {S} {w(ROSF, 'n')} )",
    "hq": f"|- ( ph -> Q e. {S} )",
    "hq1": f"|- ( ph -> {w(prv(imp(Q, imp(fv(Q, 'R'), Z))), 'n')} )",
    "hq2": f"|- ( ph -> {w(prv(imp(imp(fv(Q, 'R'), Z), Q)), 'n')} )",
}
FIX = {"hg1": prv(imp(G, imp(fv(G), Z))), "hg2": prv(imp(imp(fv(G), Z), G)),
       "hk1": prv(imp(K, imp(fv(K), A))), "hk2": prv(imp(imp(fv(K), A), K)),
       "hq1": prv(imp(Q, imp(fv(Q, "R"), Z))),
       "hq2": prv(imp(imp(fv(Q, "R"), Z), Q))}


def body(s):
    return s[len("|- ( ph -> "):-2]


def absh(pf, k):
    """Proves the abstract hypothesis ` k ` in context ` ph ` ."""
    if k == "hi":
        c = pf.raw("prvnincf", [], f"|- {FI}")
        return pf.d("a1i", [c], FI)
    if k == "hmp":
        c = pf.raw("prvnincmp", [], f"|- {ALLS} {MPW}")
        return pf.d("a1i", [c], f"{ALLS} {MPW}")
    if k in ("hk", "hs", "hdn"):
        lab, nv, f = {
            "hk": ("prvninck", 2, imp(X, imp(Y, X))),
            "hs": ("prvnincs", 3, imp(imp(X, imp(Y, "z")),
                                      imp(imp(X, Y), imp(X, "z")))),
            "hdn": ("prvnincdn", 1, imp(imp(imp(X, Z), Z), X))}[k]
        quant = " ".join(f"A. {v} e. {S}" for v in "xyz"[:nv])
        s = f"{quant} {w(prv(f), 'I')}"
        c = pf.raw(lab, [], f"|- ( T e. V -> {s} )")
        return pf.d("syl", ["ht", c], s)
    if k == "hz":
        return pf.fbot()
    if k in ("hb", "hg", "ha", "hkk", "hr", "hq"):
        return k
    if k == "hd1":
        return pf.d("prvnincd1", ["hd1"], D1W)
    if k == "hr1":
        return pf.d("prvnincd1", ["hr1"], D1W.replace("B", "R"))
    if k in ("hd2", "hd3", "hkr", "hros"):
        lab, nv, f, ops = {
            "hd2": ("prvnincd2", 2, D2F, ["hb"]),
            "hd3": ("prvnincd3", 1, D3F, ["hb"]),
            "hkr": ("prvninckr", 1, KRF, []),
            "hros": ("prvnincrc", 1, ROSF, ["hr"])}[k]
        quant = " ".join(f"A. {v} e. {S}" for v in "xy"[:nv])
        return pf.d(lab, ops + [k], f"{quant} {w(f, 'I')}")
    if k in FIX:
        return pf.toI(FIX[k], k)
    raise KeyError(k)


def inst(label, text, mine, lemma, order, wf, lean=None, extra=None):
    """Instantiates the abstract theorem ` lemma ` ."""
    pf = Pf()
    pf.atoms = {"G": "hg", "A": "ha", "K": "hkk", "Q": "hq"}
    pf.ops = {"B": "hb", "R": "hr"}
    refs = [absh(pf, k) for k in order]
    a = pf.d(lemma, refs, w(wf, "I"))
    out = pf.fromI(wf, a)
    if extra:
        out = extra(pf, out)
    hyps = [(k, HYPS[k]) for k in mine]
    return thm(label, text, hyps, pf.steps[-1][3], pf.steps, lean)


NOTE = ("  The derivability conditions and the fixed point are hypotheses, so "
        "this theorem reduces the incompleteness theorems for a coded theory "
        "to constructing a provability formula and the diagonal lemma.")
CONS = neg(prv(Z))
ALL.append(inst(
    "prvninc2",
    "Second incompleteness theorem for coded theories: if ` B ` is an "
    "operator on the coded sentences satisfying the derivability conditions "
    "D1, D2 and D3 for ` T ` , and ` G ` is a fixed point of "
    "` ( ( B `` G ) ->n F.n ) ` , then a consistent ` T ` does not prove its "
    "consistency statement ` ( ( B `` F.n ) ->n F.n ) ` ." + NOTE
    + "  Instance of ~ aprvinc2 .",
    ["ht", "hb", "hd1", "hd2", "hd3", "hg", "hg1", "hg2"], "aprvinc2",
    ["hi", "hmp", "hk", "hs", "hb", "hd1", "hd2", "hd3", "hz", "hg", "hg1",
     "hg2"], ("->", CONS, neg(prv(imp(fv(Z), Z))))))
ALL.append(inst(
    "prvninc1",
    "First incompleteness theorem for coded theories, first half: if ` B ` "
    "satisfies D1 for ` T ` and ` T ` proves ` ( G ->n ( ( B `` G ) ->n "
    "F.n ) ) ` , then a consistent ` T ` does not prove the Goedel sentence "
    "` G ` ." + NOTE + "  Instance of ~ aprvinc1 .",
    ["hb", "hd1", "hg", "hg1"], "aprvinc1",
    ["hi", "hmp", "hb", "hd1", "hz", "hg", "hg1"],
    ("->", CONS, neg(prv(G)))))
ALL.append(inst(
    "prvninc1b",
    "First incompleteness theorem for coded theories, second half: if "
    "` B ` satisfies the Kreisel condition for ` T ` and ` T ` proves "
    "` ( ( ( B `` G ) ->n F.n ) ->n G ) ` , then a consistent ` T ` does "
    "not prove ` ( G ->n F.n ) ` ." + NOTE + "  Instance of ~ aprvinc1b .",
    ["ht", "hb", "hg", "hg2", "hkr"], "aprvinc1b",
    ["hi", "hmp", "hk", "hs", "hb", "hz", "hg", "hg2", "hdn", "hkr"],
    ("->", CONS, neg(prv(imp(G, Z))))))

# The negation of the Goedel sentence.
INC1B = ["ht", "hb", "hg", "hg2", "hkr"]
NG = "T |-n ( FNeg ` G )"
pf = Pf()
a = pf.raw("prvninc1b", INC1B, "|- ( ph -> ( -. T |-n F.n -> -. T |-n ( G "
           "->n F.n ) ) )")
c = pf.raw("prvnincneg", [], f"|- ( ( T C_ {S} /\\ T e. V /\\ G e. {S} ) -> "
           f"( {NG} -> T |-n ( G ->n F.n ) ) )")
b = pf.d("syl3anc", ["hss", "ht", "hg", c], f"( {NG} -> T |-n ( G ->n F.n "
         ") )")
b = pf.d("con3d", [b], f"( -. T |-n ( G ->n F.n ) -> -. {NG} )")
NGC = f"|- ( ph -> ( -. T |-n F.n -> -. {NG} ) )"
pf.raw("syld", [a, b], NGC)
ALL.append(thm(
    "prvninc1n",
    "First incompleteness theorem for coded theories, second half with "
    "negation: if ` B ` satisfies the Kreisel condition for a set of "
    "sentences ` T ` and ` T ` proves ` ( ( ( B `` G ) ->n F.n ) ->n G ) ` , "
    "then a consistent ` T ` does not prove the negation of ` G ` ." + NOTE
    + "  From ~ prvninc1b and ~ prvnincneg .",
    [(k, HYPS[k]) for k in ["hss", "ht", "hb", "hg", "hg2", "hkr"]], NGC,
    pf.steps))

pf = Pf()
a = pf.raw("prvninc1", ["hb", "hd1", "hg", "hg1"],
           "|- ( ph -> ( -. T |-n F.n -> -. T |-n G ) )")
b = pf.raw("prvninc1n", ["hss", "ht", "hb", "hg", "hg2", "hkr"], NGC)
INDC = f"|- ( ph -> ( -. T |-n F.n -> ( -. T |-n G /\\ -. {NG} ) ) )"
pf.raw("jcad", [a, b], INDC)
ALL.append(thm(
    "prvnincind",
    "First incompleteness theorem for coded theories: if ` B ` satisfies "
    "D1 and the Kreisel condition for a set of sentences ` T ` and ` G ` "
    "is a fixed point of ` ( ( B `` G ) ->n F.n ) ` provably in ` T ` , "
    "then in a consistent ` T ` the sentence ` G ` is independent: neither "
    "it nor its negation is provable." + NOTE
    + "  See ~ prvninc1 and ~ prvninc1n .",
    [(k, HYPS[k]) for k in ["hss", "ht", "hb", "hd1", "hg", "hg1", "hg2",
                            "hkr"]], INDC, pf.steps))

ALL.append(inst(
    "prvnincloeb",
    "Loeb's theorem for coded theories: if ` B ` satisfies the derivability "
    "conditions D1, D2 and D3 for ` T ` and ` K ` is a fixed point of "
    "` ( ( B `` K ) ->n A ) ` provably in ` T ` , then ` T ` proves ` A ` "
    "as soon as it proves ` ( ( B `` A ) ->n A ) ` .  The derivability "
    "conditions and the fixed point are hypotheses, so this reduces Loeb's "
    "theorem for a coded theory to constructing a provability formula and "
    "the diagonal lemma.  Instance of ~ aprvloeb .",
    ["ht", "hb", "hd1", "hd2", "hd3", "hkk", "ha", "hk1", "hk2"], "aprvloeb",
    ["hi", "hmp", "hk", "hs", "hb", "hd1", "hd2", "hd3", "hkk", "ha", "hk1",
     "hk2"], ("->", prv(imp(fv(A), A)), prv(A))))
ALL.append(inst(
    "prvnincros",
    "Rosser's form of the first incompleteness theorem for coded theories: "
    "if ` R ` satisfies D1 and the Rosser condition for ` T ` and ` Q ` is "
    "a fixed point of ` ( ( R `` Q ) ->n F.n ) ` provably in ` T ` , then in "
    "a consistent ` T ` the sentence ` Q ` is neither provable nor "
    "refutable.  The Rosser condition and the fixed point are hypotheses, "
    "so this reduces Rosser's theorem for a coded theory to constructing a "
    "Rosser provability formula and the diagonal lemma.  Instance of "
    "~ aprvrosi .",
    ["hr", "hr1", "hq", "hq1", "hq2", "hros"], "aprvrosi",
    ["hi", "hmp", "hr", "hr1", "hz", "hq", "hq1", "hq2", "hros"],
    ("->", CONS, ("/\\", neg(prv(Q)), neg(prv(imp(Q, Z)))))))
