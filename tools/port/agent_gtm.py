"""The Henkin term model: from a deductively closed, consistent and complete
set ` H ` of sentences with witnesses that contains PA minus, the closed
terms modulo provable equality form a structure, and a formula is satisfied
in it exactly when its instance is in ` H ` (the truth lemma).  This is the
model-building half of the completeness theorem.  The Foundation library
for Lean proves completeness differently, by proof search, so these
theorems have no Lean counterpart."""
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import agent_gr0p as gr  # noqa: E402
from agent_gr0p import K, LEM, split_top  # noqa: E402
from agent_glk import Pf, txt, rr  # noqa: E402
import agent_glk  # noqa: E402

agent_glk.WEQ.setdefault("\\/", "orbi12d")
agent_glk.WEQ.setdefault("<->", "bibi12d")

AUTHOR = "opus"
INFRA = ("This is part of the Henkin term model, with no Lean counterpart "
         "(Foundation proves completeness by proof search).")

S0 = "( SForm ` 0 )"
S1 = "( SForm ` 1 )"
T0 = "( STerm ` 0 )"

HYPS = [
    ("h1", "|- ( ph -> H C_ ( SForm ` 0 ) )"),
    ("h2", "|- ( ph -> A. p e. ( SForm ` 0 ) ( H |-n p -> p e. H ) )"),
    ("h3", "|- ( ph -> -. F.n e. H )"),
    ("h4", "|- ( ph -> A. p e. ( SForm ` 0 ) ( p e. H \\/ ( FNeg ` p ) "
     "e. H ) )"),
    ("h5", "|- ( ph -> A. p e. ( SForm ` 1 ) ( ( E.n ` p ) e. H -> "
     "E. u e. ( STerm ` 0 ) ( 0 ( FSubst ` p ) u ) e. H ) )"),
    ("h6", "|- ( ph -> PAmn C_ H )"),
]
H2 = "A. p e. ( SForm ` 0 ) ( H |-n p -> p e. H )"
H4 = "A. p e. ( SForm ` 0 ) ( p e. H \\/ ( FNeg ` p ) e. H )"
H5 = ("A. p e. ( SForm ` 1 ) ( ( E.n ` p ) e. H -> E. u e. ( STerm ` 0 ) "
      "( 0 ( FSubst ` p ) u ) e. H )")

# Definition letters: setvars that never occur as working bound variables,
# so that the defined classes may be substituted for their class variables.
RL = ["xO", "yO"]
PL = []
DEFR = ("hr", "|- R = { <. xO , yO >. | ( ( xO e. ( STerm ` 0 ) /\\ yO e. "
        "( STerm ` 0 ) ) /\\ ( xO =n yO ) e. H ) }")
DEFL = ("hl", "|- L = { <. xO , yO >. | ( ( xO e. ( STerm ` 0 ) /\\ yO e. "
        "( STerm ` 0 ) ) /\\ ( ( xO <n yO ) e. H \\/ ( xO =n yO ) e. H ) "
        ") }")
DEFQ = ("hq", "|- Q = ( { <. ( Base ` ndx ) , ( STerm ` 0 ) >. , <. ( +g "
        "` ndx ) , +n >. , <. ( .r ` ndx ) , .n >. } u. { <. ( le ` ndx ) , "
        "L >. } )")
DEFW = ("hw", "|- W = ( Q /s R )")
BOUND = list("abcdefghijklmnopqrstuvwxyz")
CLASSES = ["ph", "A", "B", "C", "D", "E", "F", "G", "H", "I", "J", "K", "L",
           "M", "N", "O", "P", "Q", "R", "S", "T", "U", "V", "W", "X", "Y",
           "Z"]
# Classes that contain the definition letters.
NOPAIR = {v: {"R", "L", "Q", "W"} for v in RL}

ALL = []
MINE = {}
DFULL = {}


def dvs(t):
    words = set(t["concl"].split())
    for _, h in t["hyps"]:
        words.update(h.split())
    used = set(t["concl"].split())
    for st in t["steps"]:
        if len(st) > 3:
            used.update(st[3].split())
    for st in t["steps"]:
        used |= DFULL.get(st[1], set())
    hv = set()
    for _, h in t["hyps"]:
        hv.update(v for v in h.split() if v in BOUND + RL and v not in used)
    DFULL[t["label"]] = set(v for v in BOUND + RL if v in used and v in
                            words)
    used |= hv
    bv = [v for v in BOUND + RL + PL if v in used]
    cv = [v for v in CLASSES if v in words]
    out = []
    if len(bv) > 1:
        out.append("$d " + " ".join(bv) + " $.")
    for b in bv:
        for c in cv:
            if b in hv and c not in ("ph", "H"):
                continue
            if c not in NOPAIR.get(b, ()):
                out.append(f"$d {b} {c} $.")
    return out


def thm(label, text, concl, steps, hyps=None, extra=()):
    hyps = list(HYPS if hyps is None else hyps)
    if not concl.startswith("|- "):
        concl = "|- " + concl
    t = dict(label=label, lean=None, text=f"{text}  {INFRA}", hyps=hyps,
             concl=concl, steps=steps)
    t["dvlines"] = dvs(t) + list(extra)
    ALL.append(t)
    LEM[label] = concl[3:]
    MINE[label] = [h for h, _ in hyps]
    return t


class KH(K):
    """A context that passes this module's hypotheses to its theorems."""

    def sub(self, extra):
        c = KH(self.P, f"( {self.s} /\\ {extra} )", self)
        c.facts[extra] = self.P.s("simpr", [], f"|- ( {c.s} -> {extra} )")
        return c

    def get(self, rhs):
        try:
            return super().get(rhs)
        except KeyError:
            if rhs not in LAZY:
                raise
        root = self
        while root.parent is not None:
            root = root.parent
        root.add("syl", ["ph", LAZY[rhs]], rhs)
        return super().get(rhs)

    def add(self, ref, hyps, rhs):
        hs = [self.get(h) if (" " in h or h == "ph") else h for h in hyps]
        n = self.P.s(ref, hs, f"|- ( {self.s} -> {rhs} )")
        self.facts[rhs] = n
        return n

    def sform(self, x, L):
        t = x.split()
        if t[:3] == ["(", "FNeg", "`"] and t[-1] == ")":
            self.th("sfnegcl", A=" ".join(t[3:-1]), N=L)
            return
        if t[:2] in (["(", "A.n"], ["(", "E.n"]) and t[2] == "`" \
                and t[-1] == ")" and L.isdigit():
            a = " ".join(t[3:-1])
            lab = "sformaln" if t[1] == "A.n" else "sformexn"
            gr.up(self, a, int(L))
            self.need(f"{L} e. NN0")
            bi = self.th(lab, N=L, A=a)
            self.add("mpbird", [f"{a} e. ( SForm ` ( {L} + 1 ) )", bi],
                     f"{x} e. ( SForm ` {L} )")
            return
        super().sform(x, L)

    def th(self, label, **m):
        if label not in MINE:
            return super().th(label, **m)
        st = gr.inst(label, m)
        ps = split_top(st, "->")
        if ps and len(ps) == 2:
            ant, con = ps
            self.need(ant)
            s = self.P.s(label, MINE[label], "|- " + st)
            self.add("syl", [ant, s], con)
            return con
        n = self.P.s(label, MINE[label], "|- " + st)
        self.add("a1i", [n], st)
        return st


LAZY = {}


def start(parts):
    """A context for the antecedent ` parts ` whose first part is ` ph ` ,
    with the facts of the hypotheses about ` H ` ."""
    P = Pf()
    Hs = gr.conj(parts)
    c = KH(P, Hs, parts=parts)
    for p in parts:
        c.splitall(p)
    ph = c.get("ph")
    for name, st in HYPS:
        rhs = st[3:].split(" -> ", 1)[1][:-2]
        if name in ("h1", "h3", "h6"):
            c.add("syl", [ph, name], rhs)
        else:
            LAZY[rhs] = name
    c.th("ssexg", A="H", B=S0, C="_V")
    c.cl("pamneqss", "EQn C_ PAmn")
    c.add("sstrd", ["EQn C_ PAmn", "PAmn C_ H"], "EQn C_ H")
    return P, Hs, c


LEM.update({
    "sformexn": "( ( N e. NN0 /\\ A e. NN0 ) -> ( ( E.n ` A ) e. ( SForm ` "
                "N ) <-> A e. ( SForm ` ( N + 1 ) ) ) )",
    "prvnqei": "( ( A e. ( SForm ` 1 ) /\\ U e. ( STerm ` 0 ) /\\ T |-n ( "
               "0 ( FSubst ` A ) U ) ) -> T |-n ( E.n ` A ) )",
    "prvnlani": "( ( T C_ ( SForm ` 0 ) /\\ ( A e. ( SForm ` 0 ) /\\ B e. "
                "( SForm ` 0 ) ) /\\ ( T |-n A /\\ T |-n B ) ) -> T |-n ( A "
                "/\\n B ) )",
    "eqthnpan1": "( ( A e. ( SForm ` 0 ) /\\ B e. ( SForm ` 0 ) /\\ T |-n "
                 "( A /\\n B ) ) -> T |-n A )",
    "eqthnpan2": "( ( A e. ( SForm ` 0 ) /\\ B e. ( SForm ` 0 ) /\\ T |-n "
                 "( A /\\n B ) ) -> T |-n B )",
    "eqthnpor1": "( ( T C_ ( SForm ` 0 ) /\\ B e. ( SForm ` 0 ) /\\ T |-n "
                 "A ) -> T |-n ( A \\/n B ) )",
    "eqthnpor2": "( ( T e. V /\\ A e. ( SForm ` 0 ) /\\ T |-n B ) -> T |-n "
                 "( A \\/n B ) )",
    "eqthnpnor": "( ( T C_ ( SForm ` 0 ) /\\ ( A e. ( SForm ` 0 ) /\\ B e. "
                 "( SForm ` 0 ) ) /\\ ( T |-n ( FNeg ` A ) /\\ T |-n ( FNeg "
                 "` B ) ) ) -> T |-n ( FNeg ` ( A \\/n B ) ) )",
    "fnegal": "( A e. NN0 -> ( FNeg ` ( A.n ` A ) ) = ( E.n ` ( FNeg ` A ) "
              ") )",
    "fnegex": "( A e. NN0 -> ( FNeg ` ( E.n ` A ) ) = ( A.n ` ( FNeg ` A ) "
              ") )",
    "sformtop": "( N e. NN0 -> T.n e. ( SForm ` N ) )",
    "stermzero": "( N e. NN0 -> 0n e. ( STerm ` N ) )",
    "stermone": "( N e. NN0 -> 1n e. ( STerm ` N ) )",
})


def p_prv():
    P, Hs, c = start(["ph", f"A e. {S0}"])
    c2 = c.sub("A e. H")
    c2.th("prvnax", T="H", V="_V", A="A")
    c.add("ex", [c2.get("H |-n A")], "( A e. H -> H |-n A )")
    c.inst(H2, ["A"])
    c.add("impbid", ["( A e. H -> H |-n A )", "( H |-n A -> A e. H )"],
          "( A e. H <-> H |-n A )")
    return thm("tmdlprv", "A sentence is in the deductively closed set "
               "` H ` exactly when ` H ` proves it.",
               f"( {Hs} -> ( A e. H <-> H |-n A ) )", P.steps)


def prv(c, X):
    """From ` X e. H ` known in ` c ` , ` H |-n X ` ."""
    bi = c.th("tmdlprv", A=X)
    return c.add("mpbid", [f"{X} e. H", bi], f"H |-n {X}")


def unprv(c, X):
    """From ` H |-n X ` known in ` c ` , ` X e. H ` ."""
    bi = c.th("tmdlprv", A=X)
    return c.add("mpbird", [f"H |-n {X}", bi], f"{X} e. H")


def p_neg():
    P, Hs, c = start(["ph", f"A e. {S0}"])
    NA = "( FNeg ` A )"
    c2 = c.sub(f"{NA} e. H")
    c3 = c2.sub("A e. H")
    c3.th("sfnegcl", A="A", N="0")
    prv(c3, "A")
    prv(c3, NA)
    c3.th("sformbot", N="0")
    c3.th("prvndcon", B="F.n", T="H", A="A")
    unprv(c3, "F.n")
    c2.add("ex", [c3.get("F.n e. H")], "( A e. H -> F.n e. H )")
    c2.add("mtod", ["-. F.n e. H", "( A e. H -> F.n e. H )"], "-. A e. H")
    c.add("ex", [c2.get("-. A e. H")], f"( {NA} e. H -> -. A e. H )")
    c.inst(H4, ["A"])
    c.add("ord", [f"( A e. H \\/ {NA} e. H )"], f"( -. A e. H -> {NA} e. H )")
    c.add("impbid", [f"( {NA} e. H -> -. A e. H )",
                     f"( -. A e. H -> {NA} e. H )"],
          f"( {NA} e. H <-> -. A e. H )")
    return thm("tmdlneg", "The negation of a sentence is in the consistent "
               "and complete set ` H ` exactly when the sentence is not.",
               f"( {Hs} -> ( {NA} e. H <-> -. A e. H ) )", P.steps)


def p_an():
    P, Hs, c = start(["ph", f"( A e. {S0} /\\ B e. {S0} )"])
    X = "( A /\\n B )"
    c2 = c.sub(f"{X} e. H")
    prv(c2, X)
    for v, lab in (("A", "eqthnpan1"), ("B", "eqthnpan2")):
        c2.th(lab, A="A", B="B", T="H")
        unprv(c2, v)
    c2.add("jca", ["A e. H", "B e. H"], "( A e. H /\\ B e. H )")
    c.add("ex", [c2.get("( A e. H /\\ B e. H )")],
          f"( {X} e. H -> ( A e. H /\\ B e. H ) )")
    c3 = c.sub("( A e. H /\\ B e. H )")
    c3.splitall("( A e. H /\\ B e. H )")
    prv(c3, "A")
    prv(c3, "B")
    c3.th("prvnlani", T="H", A="A", B="B")
    unprv(c3, X)
    c.add("ex", [c3.get(f"{X} e. H")],
          f"( ( A e. H /\\ B e. H ) -> {X} e. H )")
    c.add("impbid", [f"( {X} e. H -> ( A e. H /\\ B e. H ) )",
                     f"( ( A e. H /\\ B e. H ) -> {X} e. H )"],
          f"( {X} e. H <-> ( A e. H /\\ B e. H ) )")
    return thm("tmdlan", "A conjunction of sentences is in the deductively "
               "closed set ` H ` exactly when both parts are.",
               f"( {Hs} -> ( {X} e. H <-> ( A e. H /\\ B e. H ) ) )",
               P.steps)


def p_or():
    P, Hs, c = start(["ph", f"( A e. {S0} /\\ B e. {S0} )"])
    X = "( A \\/n B )"
    O = "( A e. H \\/ B e. H )"
    c2 = c.sub(f"{X} e. H")
    c3 = c2.sub(f"-. {O}")
    e = c3.P.s("ioran", [], f"|- ( -. {O} <-> ( -. A e. H /\\ -. B e. H ) )")
    c3.add("sylib", [f"-. {O}", e], "( -. A e. H /\\ -. B e. H )")
    c3.splitall("( -. A e. H /\\ -. B e. H )")
    for v in "AB":
        bi = c3.th("tmdlneg", A=v)
        c3.add("mpbird", [f"-. {v} e. H", bi], f"( FNeg ` {v} ) e. H")
        prv(c3, f"( FNeg ` {v} )")
    c3.th("eqthnpnor", T="H", A="A", B="B")
    unprv(c3, f"( FNeg ` {X} )")
    bi = c3.th("tmdlneg", A=X)
    c3.add("mpbid", [f"( FNeg ` {X} ) e. H", bi], f"-. {X} e. H")
    c3.add("pm2.21dd", [f"{X} e. H", f"-. {X} e. H"], O)
    c2.add("pm2.18da", [c3.get(O)], O)
    c.add("ex", [c2.get(O)], f"( {X} e. H -> {O} )")
    ca = c.sub("A e. H")
    prv(ca, "A")
    ca.th("eqthnpor1", T="H", A="A", B="B")
    unprv(ca, X)
    c.add("ex", [ca.get(f"{X} e. H")], f"( A e. H -> {X} e. H )")
    cb = c.sub("B e. H")
    prv(cb, "B")
    cb.th("eqthnpor2", T="H", V="_V", A="A", B="B")
    unprv(cb, X)
    c.add("ex", [cb.get(f"{X} e. H")], f"( B e. H -> {X} e. H )")
    c.add("jaod", [f"( A e. H -> {X} e. H )", f"( B e. H -> {X} e. H )"],
          f"( {O} -> {X} e. H )")
    c.add("impbid", [f"( {X} e. H -> {O} )", f"( {O} -> {X} e. H )"],
          f"( {X} e. H <-> {O} )")
    return thm("tmdlor", "A disjunction of sentences is in the consistent "
               "and complete set ` H ` exactly when one of the parts is.",
               f"( {Hs} -> ( {X} e. H <-> {O} ) )", P.steps)


SUB0 = "( 0 ( FSubst ` A ) u )"
EXU = f"E. u e. {T0} {SUB0} e. H"
ALU = f"A. u e. {T0} {SUB0} e. H"


def p_ex():
    P, Hs, c = start(["ph", f"A e. {S1}"])
    X = "( E.n ` A )"
    c.inst(H5, ["A"])
    cu = c.sub(f"u e. {T0}")
    cv = cu.sub(f"{SUB0} e. H")
    prv(cv, SUB0)
    cv.th("prvnqei", A="A", U="u", T="H")
    gr.up(cv, "A", 0)
    cv.cl("0nn0", "0 e. NN0")
    cv.th("sformexn", N="0", A="A")
    cv.add("mpbird", ["A e. ( SForm ` ( 0 + 1 ) )",
                      f"( {X} e. ( SForm ` 0 ) <-> A e. ( SForm ` ( 0 + 1 "
                      ") ) )"], f"{X} e. ( SForm ` 0 )")
    unprv(cv, X)
    cu.add("ex", [cv.get(f"{X} e. H")], f"( {SUB0} e. H -> {X} e. H )")
    c.add("rexlimdva", [cu.get(f"( {SUB0} e. H -> {X} e. H )")],
          f"( {EXU} -> {X} e. H )")
    c.add("impbid", [f"( {X} e. H -> {EXU} )", f"( {EXU} -> {X} e. H )"],
          f"( {X} e. H <-> {EXU} )")
    return thm("tmdlex", "An existential sentence is in the set ` H ` with "
               "witnesses exactly when some closed instance is.",
               f"( {Hs} -> ( {X} e. H <-> {EXU} ) )", P.steps)


def p_al():
    P, Hs, c = start(["ph", f"A e. {S1}"])
    X = "( A.n ` A )"
    NA = "( FNeg ` A )"
    gr.up(c, "A", 0)
    c.cl("0nn0", "0 e. NN0")
    c.th("sformaln", N="0", A="A")
    c.add("mpbird", ["A e. ( SForm ` ( 0 + 1 ) )",
                     f"( {X} e. ( SForm ` 0 ) <-> A e. ( SForm ` ( 0 + 1 "
                     ") ) )"], f"{X} e. ( SForm ` 0 )")
    c2 = c.sub(f"{X} e. H")
    cu = c2.sub(f"u e. {T0}")
    prv(cu, X)
    cu.th("prvnqai", A="A", U="u", T="H")
    unprv(cu, SUB0)
    rr = cu.P.s("ralrimiva", [cu.get(f"{SUB0} e. H")],
                f"|- ( {c2.s} -> {ALU} )")
    c2.facts[ALU] = rr
    c.add("ex", [c2.get(ALU)], f"( {X} e. H -> {ALU} )")
    c3 = c.sub(f"-. {X} e. H")
    bi = c3.th("tmdlneg", A=X)
    c3.add("mpbird", [f"-. {X} e. H", bi], f"( FNeg ` {X} ) e. H")
    e = c3.th("fnegal", A="A")
    EN = f"( E.n ` {NA} )"
    c3.add("eqeltrrd", [e, f"( FNeg ` {X} ) e. H"], f"{EN} e. H")
    c3.th("sfnegcl", A="A", N="1")
    bi = c3.th("tmdlex", A=NA)
    SN = f"( 0 ( FSubst ` {NA} ) u )"
    EX2 = f"E. u e. {T0} {SN} e. H"
    c3.add("mpbid", [f"{EN} e. H", bi], EX2)
    c4 = c3.sub(f"u e. {T0}")
    c4.cl("1nn0", "1 e. NN0")
    c4.th("eqthnpstm", A="u", N="1")
    e = c4.th("sfnegopsubst", A="A", U="u", K="0", N="1")
    c4.add("eleq1d", [e], f"( {SN} e. H <-> ( FNeg ` {SUB0} ) e. H )")
    gr.up(c4, "A", 0)
    c4.th("sformopsubstlw", A="A", U="u", K="0")
    bi = c4.th("tmdlneg", A=SUB0)
    c4.add("bitrd", [f"( {SN} e. H <-> ( FNeg ` {SUB0} ) e. H )", bi],
           f"( {SN} e. H <-> -. {SUB0} e. H )")
    c4.add("biimpd", [f"( {SN} e. H <-> -. {SUB0} e. H )"],
           f"( {SN} e. H -> -. {SUB0} e. H )")
    NEX = f"E. u e. {T0} -. {SUB0} e. H"
    c3.add("reximdva", [c4.get(f"( {SN} e. H -> -. {SUB0} e. H )")],
           f"( {EX2} -> {NEX} )")
    c3.add("mpd", [EX2, f"( {EX2} -> {NEX} )"], NEX)
    e = c3.P.s("rexnal", [], f"|- ( {NEX} <-> -. {ALU} )")
    c3.add("sylib", [NEX, e], f"-. {ALU}")
    c.add("ex", [c3.get(f"-. {ALU}")], f"( -. {X} e. H -> -. {ALU} )")
    c.add("con4d", [f"( -. {X} e. H -> -. {ALU} )"], f"( {ALU} -> {X} e. H )")
    c.add("impbid", [f"( {X} e. H -> {ALU} )", f"( {ALU} -> {X} e. H )"],
          f"( {X} e. H <-> {ALU} )")
    return thm("tmdlal", "A universal sentence is in the set ` H ` with "
               "witnesses exactly when all its closed instances are, by "
               "negation with ~ fnegal and ~ sfnegopsubst and ~ tmdlex .",
               f"( {Hs} -> ( {X} e. H <-> {ALU} ) )", P.steps)


ALL_FUNS = [p_prv, p_neg, p_an, p_or, p_ex, p_al]
for _f in ALL_FUNS:
    _f()


# Statements of set.mm theorems not known to the helper modules.
_SRC = None


def stmt(label):
    """The conclusion of ` label ` in the snapshot, without ` |- ` ."""
    global _SRC
    if label in LEM:
        return LEM[label]
    if _SRC is None:
        here = os.path.dirname(os.path.abspath(__file__))
        path = os.environ.get("SRC", os.path.join(here, "..", "..", "mm",
                                                  "set.mm"))
        _SRC = open(path, encoding="utf-8").read()
    m = re.search(r"\s" + re.escape(label) + r" \$[pa] \|- (.*?) \$[=.]",
                  _SRC, re.S)
    LEM[label] = " ".join(m.group(1).split())
    return LEM[label]


def need_lem(*labels):
    for x in labels:
        stmt(x)


T0S = "( STerm ` 0 )"
BR = "( ( A e. ( STerm ` 0 ) /\\ B e. ( STerm ` 0 ) ) /\\ ( A =n B ) e. H )"


def rbr_bi(P, x, y):
    """The step ` ( x R y <-> ... ) ` of ~ tmdlrbr ."""
    body = BR.replace("A", "#").replace("B", "%").replace("#", x).replace(
        "%", y)
    return P.s("tmdlrbr", ["hr"], f"|- ( {x} R {y} <-> {body} )"), body


def p_rbr():
    P = Pf()
    h = "( xO = A /\\ yO = B )"
    e1 = P.s("simpl", [], f"|- ( {h} -> xO = A )")
    e2 = P.s("simpr", [], f"|- ( {h} -> yO = B )")
    e3 = P.s("oveq12d", [e1, e2], f"|- ( {h} -> ( xO =n yO ) = ( A =n B ) )")
    e4 = P.s("eleq1d", [e3], f"|- ( {h} -> ( ( xO =n yO ) e. H <-> ( A =n "
             "B ) e. H ) )")
    P.s("brab2a", [e4, "hr"], f"|- ( A R B <-> {BR} )")
    return thm("tmdlrbr", "Two closed terms are related by ` R ` exactly "
               "when their equation is in ` H ` .", f"( A R B <-> {BR} )",
               P.steps, hyps=[DEFR])


def p_rex():
    P = Pf()
    ab = ("{ <. xO , yO >. | ( ( xO e. ( STerm ` 0 ) /\\ yO e. ( STerm ` 0 "
          ") ) /\\ ( xO =n yO ) e. H ) }")
    a = P.s("opabssxp", [], f"|- {ab} C_ ( {T0S} X. {T0S} )")
    b = P.s("eqsstri", ["hr", a], f"|- R C_ ( {T0S} X. {T0S} )")
    c = P.s("fvex", [], f"|- {T0S} e. _V")
    d = P.s("xpex", [c, c], f"|- ( {T0S} X. {T0S} ) e. _V")
    P.s("ssexi", [d, b], "|- R e. _V")
    t1 = thm("tmdlrex", "The relation ` R ` of provable equality of closed "
             "terms is a set.", "R e. _V", P.steps, hyps=[DEFR])
    P = Pf()
    P.s("relopabi", ["hr"], "|- Rel R")
    t2 = thm("tmdlrrel", "The relation ` R ` of provable equality of "
             "closed terms is a relation.", "Rel R", P.steps, hyps=[DEFR])
    return t1, t2


def rget(c, x, y):
    """From ` x R y ` known in ` c ` , the terms and the equation in ` H ` ."""
    bi, body = rbr_bi(c.P, x, y)
    c.add("sylib", [f"{x} R {y}", bi], body)
    c.splitall(body)


def rput(c, x, y):
    """From ` ( x =n y ) e. H ` and the terms in ` c ` , ` x R y ` ."""
    bi, body = rbr_bi(c.P, x, y)
    c.need(f"( {x} e. {T0S} /\\ {y} e. {T0S} )")
    c.add("jca", [f"( {x} e. {T0S} /\\ {y} e. {T0S} )",
                  f"( {x} =n {y} ) e. H"], body)
    return c.add("sylibr", [body, bi], f"{x} R {y}")


HR = HYPS + [DEFR]


def p_er():
    P, Hs, c = start(["ph"])
    rel = P.s("tmdlrrel", ["hr"], "|- Rel R")
    c.add("a1i", [rel], "Rel R")
    # Symmetry.
    c1 = c.sub("x R y")
    rget(c1, "x", "y")
    prv(c1, "( x =n y )")
    c1.th("eqthnpsym", T="H", A="x", B="y")
    c1.add("mpd", ["H |-n ( x =n y )",
                   "( H |-n ( x =n y ) -> H |-n ( y =n x ) )"],
           "H |-n ( y =n x )")
    unprv(c1, "( y =n x )")
    s2 = rput(c1, "y", "x")
    # Transitivity.
    c2 = c.sub("( x R y /\\ y R z )")
    c2.splitall("( x R y /\\ y R z )")
    rget(c2, "x", "y")
    rget(c2, "y", "z")
    prv(c2, "( x =n y )")
    prv(c2, "( y =n z )")
    c2.th("eqthnptr", T="H", A="x", B="y", C="z")
    c2.add("jca", ["H |-n ( x =n y )", "H |-n ( y =n z )"],
           "( H |-n ( x =n y ) /\\ H |-n ( y =n z ) )")
    c2.add("mpd", ["( H |-n ( x =n y ) /\\ H |-n ( y =n z ) )",
                   "( ( H |-n ( x =n y ) /\\ H |-n ( y =n z ) ) -> H |-n "
                   "( x =n z ) )"], "H |-n ( x =n z )")
    unprv(c2, "( x =n z )")
    s3 = rput(c2, "x", "z")
    # Reflexivity on the closed terms.
    c3 = c.sub(f"x e. {T0S}")
    c3.th("eqthnprefl", T="H", A="x")
    unprv(c3, "( x =n x )")
    rput(c3, "x", "x")
    c.add("ex", [c3.get("x R x")], f"( x e. {T0S} -> x R x )")
    c4 = c.sub("x R x")
    rget(c4, "x", "x")
    c.add("ex", [c4.get(f"x e. {T0S}")], f"( x R x -> x e. {T0S} )")
    c.add("impbid", [f"( x e. {T0S} -> x R x )", f"( x R x -> x e. {T0S} )"],
          f"( x e. {T0S} <-> x R x )")
    c.add("iserd", ["Rel R", s2, s3, f"( x e. {T0S} <-> x R x )"],
          f"R Er {T0S}")
    return thm("tmdler", "Provable equality is an equivalence relation on "
               "the closed terms, by ~ eqthnprefl , ~ eqthnpsym and "
               "~ eqthnptr .", f"( ph -> R Er {T0S} )", P.steps, hyps=HR)


def p_cop(label, op, lab, word):
    P, Hs, c = start(["ph"])
    pre = "( A R C /\\ B R D )"
    c1 = c.sub(pre)
    c1.splitall(pre)
    rget(c1, "A", "C")
    rget(c1, "B", "D")
    prv(c1, "( A =n C )")
    prv(c1, "( B =n D )")
    c1.th(lab, T="H", A="A", B="C", C="B", D="D")
    both = "( H |-n ( A =n C ) /\\ H |-n ( B =n D ) )"
    c1.need(both)
    g = f"H |-n ( ( A {op} B ) =n ( C {op} D ) )"
    c1.add("mpd", [both, f"( {both} -> {g} )"], g)
    unprv(c1, f"( ( A {op} B ) =n ( C {op} D ) )")
    goal = f"( A {op} B ) R ( C {op} D )"
    rput(c1, f"( A {op} B )", f"( C {op} D )")
    c.add("ex", [c1.get(goal)], f"( {pre} -> {goal} )")
    return thm(label, f"Provable equality of closed terms is compatible "
               f"with {word}, by ~ {lab} .",
               f"( ph -> ( {pre} -> {goal} ) )", P.steps, hyps=HR)


def p_clt():
    P, Hs, c = start(["ph"])
    pre = "( A R C /\\ B R D )"
    c1 = c.sub(pre)
    c1.splitall(pre)
    rget(c1, "A", "C")
    rget(c1, "B", "D")
    prv(c1, "( A =n C )")
    prv(c1, "( B =n D )")
    c2 = c1.sub("( A <n B ) e. H")
    prv(c2, "( A <n B )")
    c2.th("eqthnplt", T="H", A="A", B="C", C="B", D="D")
    three = ("( H |-n ( A =n C ) /\\ H |-n ( B =n D ) /\\ H |-n ( A <n B ) "
             ")")
    c2.need(three)
    c2.add("mpd", [three, f"( {three} -> H |-n ( C <n D ) )"],
           "H |-n ( C <n D )")
    unprv(c2, "( C <n D )")
    c1.add("ex", [c2.get("( C <n D ) e. H")],
           "( ( A <n B ) e. H -> ( C <n D ) e. H )")
    goal = "( ( A <n B ) e. H -> ( C <n D ) e. H )"
    c.add("ex", [c1.get(goal)], f"( {pre} -> {goal} )")
    return thm("tmdlclt", "Membership of an order atom in ` H ` is "
               "compatible with provable equality, by ~ eqthnplt .",
               f"( ph -> ( {pre} -> {goal} ) )", P.steps, hyps=HR)


p_rbr()
p_rex()
p_er()
p_cop("tmdlcadd", "+n", "eqthnpadd", "addition")
p_cop("tmdlcmul", ".n", "eqthnpmul", "multiplication")
p_clt()


def _sterm(self, x, L):
    if x in ("0n", "1n"):
        self.th("stermzero" if x == "0n" else "stermone", N=L)
        return
    K.sterm(self, x, L)


KH.sterm = _sterm
HALL = HYPS + [DEFR, DEFL, DEFQ, DEFW]
TRI = ("{ <. ( Base ` ndx ) , ( STerm ` 0 ) >. , <. ( +g ` ndx ) , +n >. , "
       "<. ( .r ` ndx ) , .n >. }")
SNL = "{ <. ( le ` ndx ) , L >. }"
QQ = f"( {TRI} u. {SNL} )"
QS = f"( {T0S} /. R )"


def p_qstr():
    P = Pf()
    e = P.s("eqid", [], f"|- {TRI} = {TRI}")
    a = P.s("rngstr", [e], f"|- {TRI} Struct <. 1 , 3 >.")
    n = P.s("10nn", [], "|- ; 1 0 e. NN")
    p = P.s("plendx", [], "|- ( le ` ndx ) = ; 1 0")
    b = P.s("strle1", [n, p], f"|- {SNL} Struct <. ; 1 0 , ; 1 0 >.")
    lt = P.s("3lt10", [], "|- 3 < ; 1 0")
    u = P.s("strleun", [a, b, lt], f"|- {QQ} Struct <. 1 , ; 1 0 >.")
    P.s("eqbrtri", ["hq", u], "|- Q Struct <. 1 , ; 1 0 >.")
    thm("tmdlqstr", "The structure ` Q ` of closed terms with the term "
        "operations and the order slot is a structure.",
        "Q Struct <. 1 , ; 1 0 >.", P.steps, hyps=[DEFQ])
    P = Pf()
    a = P.s("tpex", [], f"|- {TRI} e. _V")
    b = P.s("snex", [], f"|- {SNL} e. _V")
    c = P.s("unex", [a, b], f"|- {QQ} e. _V")
    P.s("eqeltri", ["hq", c], "|- Q e. _V")
    thm("tmdlqex", "The structure ` Q ` of closed terms is a set.",
        "Q e. _V", P.steps, hyps=[DEFQ])


def p_lex():
    P = Pf()
    ab = DEFL[1].split(" = ", 1)[1]
    a = P.s("opabssxp", [], f"|- {ab} C_ ( {T0S} X. {T0S} )")
    b = P.s("eqsstri", ["hl", a], f"|- L C_ ( {T0S} X. {T0S} )")
    c = P.s("fvex", [], f"|- {T0S} e. _V")
    d = P.s("xpex", [c, c], f"|- ( {T0S} X. {T0S} ) e. _V")
    P.s("ssexi", [d, b], "|- L e. _V")
    thm("tmdllex", "The order ` L ` of closed terms is a set.", "L e. _V",
        P.steps, hyps=[DEFL])
    P = Pf()
    h = "( xO = A /\\ yO = B )"
    e1 = P.s("simpl", [], f"|- ( {h} -> xO = A )")
    e2 = P.s("simpr", [], f"|- ( {h} -> yO = B )")
    a1 = P.s("oveq12d", [e1, e2], f"|- ( {h} -> ( xO <n yO ) = ( A <n B ) )")
    a2 = P.s("eleq1d", [a1], f"|- ( {h} -> ( ( xO <n yO ) e. H <-> ( A <n "
             "B ) e. H ) )")
    b1 = P.s("oveq12d", [e1, e2], f"|- ( {h} -> ( xO =n yO ) = ( A =n B ) )")
    b2 = P.s("eleq1d", [b1], f"|- ( {h} -> ( ( xO =n yO ) e. H <-> ( A =n "
             "B ) e. H ) )")
    D = "( ( A <n B ) e. H \\/ ( A =n B ) e. H )"
    o = P.s("orbi12d", [a2, b2], f"|- ( {h} -> ( ( ( xO <n yO ) e. H \\/ "
            f"( xO =n yO ) e. H ) <-> {D} ) )")
    concl = (f"( A L B <-> ( ( A e. {T0S} /\\ B e. {T0S} ) /\\ {D} ) )")
    P.s("brab2a", [o, "hl"], "|- " + concl)
    thm("tmdllbr", "Two closed terms are related by ` L ` exactly when "
        "their order atom or their equation is in ` H ` .", concl, P.steps,
        hyps=[DEFL])


def p_slot(label, cls, slot, idl, sub, exsteps, word, hyps):
    P = Pf()
    if sub == "ssun2":
        s3 = P.s(sub, [], f"|- {{ <. ( {slot} ` ndx ) , {cls} >. }} C_ {QQ}")
    else:
        s1 = P.s(sub, [], f"|- {{ <. ( {slot} ` ndx ) , {cls} >. }} C_ "
                 f"{TRI}")
        s2 = P.s("ssun1", [], f"|- {TRI} C_ {QQ}")
        s3 = P.s("sstri", [s1, s2],
                 f"|- {{ <. ( {slot} ` ndx ) , {cls} >. }} C_ {QQ}")
    s4 = P.s("sseqtrri", [s3, "hq"],
             f"|- {{ <. ( {slot} ` ndx ) , {cls} >. }} C_ Q")
    st = P.s("tmdlqstr", ["hq"], "|- Q Struct <. 1 , ; 1 0 >.")
    i = P.s(idl, [], f"|- {slot} = Slot ( {slot} ` ndx )")
    f = P.s("strfv", [st, i, s4], f"|- ( {cls} e. _V -> {cls} = ( {slot} "
            "` Q ) )")
    ex = exsteps(P)
    P.s("ax-mp", [ex, f], f"|- {cls} = ( {slot} ` Q )")
    thm(label, f"The {word} of the structure ` Q ` of closed terms.",
        f"{cls} = ( {slot} ` Q )", P.steps, hyps=hyps)


def _fvex(P):
    return P.s("fvex", [], f"|- {T0S} e. _V")


def _opex(op, df):
    def f(P):
        d = stmt(df)
        rhs = d.split(" = ", 1)[1]
        a = P.s(df, [], "|- " + d)
        n = P.s("nn0ex", [], "|- NN0 e. _V")
        b = P.s("mpoex", [n, n], f"|- {rhs} e. _V")
        return P.s("eqeltri", [a, b], f"|- {op} e. _V")
    return f


def _lex(P):
    return P.s("tmdllex", ["hl"], "|- L e. _V")


p_qstr()
p_lex()
p_slot("tmdlqbas", T0S, "Base", "baseid", "snsstp1", _fvex, "base set",
       [DEFQ])
p_slot("tmdlqadd", "+n", "+g", "plusgid", "snsstp2", _opex("+n", "df-pln"),
       "addition", [DEFQ])
p_slot("tmdlqmul", ".n", ".r", "mulridx", "snsstp3", _opex(".n", "df-mun"),
       "multiplication", [DEFQ])
p_slot("tmdlqle", "L", "le", "pleid", "ssun2", _lex, "order",
       [DEFL, DEFQ])


_old_sform = KH.sform


def _sform2(self, x, L):
    if x == "T.n":
        self.th("sformtop", N=L)
        return
    n = gr.node(x)
    if n[0] == "ov" and txt(n[3]) in ("-.<n", "=/=n"):
        a, o, b = txt(n[2]), txt(n[3]), txt(n[4])
        lab = "sformnlt" if o == "-.<n" else "sformne"
        both = f"( {a} e. ( STerm ` {L} ) /\\ {b} e. ( STerm ` {L} ) )"
        self.need(both)
        bi = self.th(lab, N=L, A=a, B=b)
        self.add("mpbird", [both, bi], f"{x} e. ( SForm ` {L} )")
        return
    _old_sform(self, x, L)


KH.sform = _sform2
FF = f"( x e. {T0S} |-> [ x ] R )"
NAMES = [h for h, _ in HALL]


def qh(P, ant="ph"):
    """Steps for the hypotheses of the quotient structure theorems."""
    u = P.s("a1i", ["hw"], f"|- ( {ant} -> W = ( Q /s R ) )")
    b = P.s("tmdlqbas", ["hq"], f"|- {T0S} = ( Base ` Q )")
    v = P.s("a1i", [b], f"|- ( {ant} -> {T0S} = ( Base ` Q ) )")
    x = P.s("tmdlrex", ["hr"], "|- R e. _V")
    e = P.s("a1i", [x], f"|- ( {ant} -> R e. _V )")
    y = P.s("tmdlqex", ["hq"], "|- Q e. _V")
    z = P.s("a1i", [y], f"|- ( {ant} -> Q e. _V )")
    return u, v, e, z


def p_bas():
    P = Pf()
    u, v, e, z = qh(P)
    a = P.s("qusbas", [u, v, e, z], f"|- ( ph -> {QS} = ( Base ` W ) )")
    P.s("eqcomd", [a], f"|- ( ph -> ( Base ` W ) = {QS} )")
    thm("tmdlbas", "The base set of the Henkin term model ` W ` is the set "
        "of classes of closed terms modulo provable equality.",
        f"( ph -> ( Base ` W ) = {QS} )", P.steps, hyps=HALL)


def p_fv():
    P = Pf()
    e = P.s("eceq1", [], "|- ( x = A -> [ x ] R = [ A ] R )")
    f = P.s("eqid", [], f"|- {FF} = {FF}")
    x = P.s("tmdlrex", ["hr"], "|- R e. _V")
    g = P.s("ecexg", [], "|- ( R e. _V -> [ A ] R e. _V )")
    h = P.s("ax-mp", [x, g], "|- [ A ] R e. _V")
    P.s("fvmpt", [e, f, h], f"|- ( A e. {T0S} -> ( {FF} ` A ) = [ A ] R )")
    thm("tmdlfv", "The value of the quotient map of closed terms.",
        f"( A e. {T0S} -> ( {FF} ` A ) = [ A ] R )", P.steps, hyps=[DEFR])


def p_op(label, op, wop, cop, valref, fref, slot, word):
    P = Pf()
    u, v, e, z = qh(P)
    r = P.s("tmdler", NAMES[:7], f"|- ( ph -> R Er {T0S} )")
    cp = P.s(cop, NAMES[:7], "|- ( ph -> ( ( a R c /\\ b R d ) -> ( a "
             f"{op} b ) R ( c {op} d ) ) )")
    cl = P.s("stermplncl" if op == "+n" else "stermmuncl", [],
             f"|- ( ( c e. {T0S} /\\ d e. {T0S} ) -> ( c {op} d ) e. {T0S} )")
    c = P.s("adantl", [cl], f"|- ( ( ph /\\ ( c e. {T0S} /\\ d e. {T0S} ) ) "
            f"-> ( c {op} d ) e. {T0S} )")
    pq = P.s(slot, ["hq"], f"|- {op} = ( {wop[1:-1].split()[0]} ` Q )")
    a = P.s("eqid", [], f"|- {wop} = {wop}")
    concl = (f"( ( ph /\\ A e. {T0S} /\\ B e. {T0S} ) -> ( [ A ] R {wop} "
             f"[ B ] R ) = [ ( A {op} B ) ] R )")
    P.s(valref, [u, v, r, z, cp, c, pq, a], "|- " + concl)
    thm(label, f"The {word} of the Henkin term model on classes of closed "
        f"terms, by ~ {valref} .", concl, P.steps, hyps=HALL)
    # Closure.
    P = Pf()
    u, v, e, z = qh(P)
    r = P.s("tmdler", NAMES[:7], f"|- ( ph -> R Er {T0S} )")
    cp = P.s(cop, NAMES[:7], "|- ( ph -> ( ( a R c /\\ b R d ) -> ( a "
             f"{op} b ) R ( c {op} d ) ) )")
    cl = P.s("stermplncl" if op == "+n" else "stermmuncl", [],
             f"|- ( ( c e. {T0S} /\\ d e. {T0S} ) -> ( c {op} d ) e. {T0S} )")
    c = P.s("adantl", [cl], f"|- ( ( ph /\\ ( c e. {T0S} /\\ d e. {T0S} ) ) "
            f"-> ( c {op} d ) e. {T0S} )")
    pq = P.s(slot, ["hq"], f"|- {op} = ( {wop[1:-1].split()[0]} ` Q )")
    a = P.s("eqid", [], f"|- {wop} = {wop}")
    F = f"{wop} : ( {QS} X. {QS} ) --> {QS}"
    f = P.s(fref, [u, v, r, z, cp, c, pq, a], f"|- ( ph -> {F} )")
    BW = "( Base ` W )"
    parts = ["ph", f"X e. {BW}", f"Y e. {BW}"]
    Hs = gr.conj(parts)
    k = KH(P, Hs, parts=parts)
    k.add("syl", ["ph", f], F)
    bs = P.s("tmdlbas", NAMES, f"|- ( ph -> {BW} = {QS} )")
    k.add("syl", ["ph", bs], f"{BW} = {QS}")
    k.add("eleqtrd", [f"X e. {BW}", f"{BW} = {QS}"], f"X e. {QS}")
    k.add("eleqtrd", [f"Y e. {BW}", f"{BW} = {QS}"], f"Y e. {QS}")
    fo = P.s("fovcdm", [], f"|- ( ( {F} /\\ X e. {QS} /\\ Y e. {QS} ) -> "
             f"( X {wop} Y ) e. {QS} )")
    k.add("syl3anc", [F, f"X e. {QS}", f"Y e. {QS}", fo],
          f"( X {wop} Y ) e. {QS}")
    k.add("eleqtrrd", [f"( X {wop} Y ) e. {QS}", f"{BW} = {QS}"],
          f"( X {wop} Y ) e. {BW}")
    thm(label + "cl", f"The {word} of the Henkin term model is closed, by "
        f"~ {fref} .", f"( {Hs} -> ( X {wop} Y ) e. {BW} )", P.steps,
        hyps=HALL)


p_bas()
p_fv()
p_op("tmdladd", "+n", "( +g ` W )", "tmdlcadd", "qusaddval", "qusaddf",
     "tmdlqadd", "addition")
p_op("tmdlmul", ".n", "( .r ` W )", "tmdlcmul", "qusmulval", "qusmulf",
     "tmdlqmul", "multiplication")


ER = f"R Er {T0S}"


def p_ceq():
    P, Hs, c = start(["ph"])
    c.th("tmdler")
    pre = "( A R C /\\ B R D )"
    c1 = c.sub(pre)
    c1.splitall(pre)
    rget(c1, "A", "C")
    rget(c1, "B", "D")
    c2 = c1.sub("( A =n B ) e. H")
    rput(c2, "A", "B")
    c2.add("ersym", [ER, "A R C"], "C R A")
    c2.add("ertr", [ER], "( ( C R A /\\ A R B ) -> C R B )")
    c2.need("( C R A /\\ A R B )")
    c2.add("mpd", ["( C R A /\\ A R B )", "( ( C R A /\\ A R B ) -> C R B )"],
           "C R B")
    c2.add("ertr", [ER], "( ( C R B /\\ B R D ) -> C R D )")
    c2.need("( C R B /\\ B R D )")
    c2.add("mpd", ["( C R B /\\ B R D )", "( ( C R B /\\ B R D ) -> C R D )"],
           "C R D")
    rget(c2, "C", "D")
    goal = "( ( A =n B ) e. H -> ( C =n D ) e. H )"
    c1.add("ex", [c2.get("( C =n D ) e. H")], goal)
    c.add("ex", [c1.get(goal)], f"( {pre} -> {goal} )")
    return thm("tmdlceq", "Membership of an equation in ` H ` is compatible "
               "with provable equality, since ` R ` is an equivalence "
               "relation by ~ tmdler .", f"( ph -> ( {pre} -> {goal} ) )",
               P.steps, hyps=HR)


def DL(a, b):
    return f"( ( {a} <n {b} ) e. H \\/ ( {a} =n {b} ) e. H )"


def lbr(c, a, b):
    """In ` c ` with the terms known, ` ( a L b <-> DL(a,b) ) ` ."""
    M = f"( {a} e. {T0S} /\\ {b} e. {T0S} )"
    D = DL(a, b)
    s = c.P.s("tmdllbr", ["hl"], f"|- ( {a} L {b} <-> ( {M} /\\ {D} ) )")
    c.add("a1i", [s], f"( {a} L {b} <-> ( {M} /\\ {D} ) )")
    c.need(M)
    i = c.P.s("ibar", [], f"|- ( {M} -> ( {D} <-> ( {M} /\\ {D} ) ) )")
    c.add("syl", [M, i], f"( {D} <-> ( {M} /\\ {D} ) )")
    return c.add("bitr4d", [f"( {a} L {b} <-> ( {M} /\\ {D} ) )",
                            f"( {D} <-> ( {M} /\\ {D} ) )"],
                 f"( {a} L {b} <-> {D} )")


def p_lcomp():
    P, Hs, c = start(["ph"])
    c.th("tmdler")
    pre = "( A R C /\\ B R D )"
    c1 = c.sub(pre)
    c1.splitall(pre)
    rget(c1, "A", "C")
    rget(c1, "B", "D")
    c1.add("ersym", [ER, "A R C"], "C R A")
    c1.add("ersym", [ER, "B R D"], "D R B")
    c1.need("( C R A /\\ D R B )")
    bis = []
    for lab, op in (("tmdlclt", "<n"), ("tmdlceq", "=n")):
        f = f"( ( A {op} B ) e. H -> ( C {op} D ) e. H )"
        g = f"( ( C {op} D ) e. H -> ( A {op} B ) e. H )"
        c1.th(lab, A="A", B="B", C="C", D="D")
        c1.add("mpd", [pre, f"( {pre} -> {f} )"], f)
        c1.th(lab, A="C", B="D", C="A", D="B")
        c1.add("mpd", ["( C R A /\\ D R B )",
                       f"( ( C R A /\\ D R B ) -> {g} )"], g)
        b = f"( ( A {op} B ) e. H <-> ( C {op} D ) e. H )"
        c1.add("impbid", [f, g], b)
        bis.append(b)
    c1.add("orbi12d", bis, f"( {DL('A', 'B')} <-> {DL('C', 'D')} )")
    lbr(c1, "A", "B")
    lbr(c1, "C", "D")
    goal = "( A L B <-> C L D )"
    c1.add("3bitr4d", [f"( {DL('A', 'B')} <-> {DL('C', 'D')} )",
                       f"( A L B <-> {DL('A', 'B')} )",
                       f"( C L D <-> {DL('C', 'D')} )"], goal)
    c.add("ex", [c1.get(goal)], f"( {pre} -> {goal} )")
    return thm("tmdllcomp", "The order ` L ` of closed terms is compatible "
               "with provable equality.", f"( ph -> ( {pre} -> {goal} ) )",
               P.steps, hyps=HALL)


def p_le():
    P = Pf()
    u, v, e, z = qh(P)
    f = P.s("eqid", [], f"|- {FF} = {FF}")
    qv = P.s("qusval", [u, v, f, e, z], f"|- ( ph -> W = ( {FF} \"s Q ) )")
    on = P.s("quslem", [u, v, f, e, z], f"|- ( ph -> {FF} : {T0S} -onto-> "
             f"{QS} )")
    l = P.s("eqid", [], "|- ( le ` W ) = ( le ` W )")
    n = P.s("tmdlqle", ["hl", "hq"], "|- L = ( le ` Q )")
    # Compatibility of L with the quotient map.
    parts = ["ph", f"( a e. {T0S} /\\ b e. {T0S} )",
             f"( c e. {T0S} /\\ d e. {T0S} )"]
    Hs = gr.conj(parts)
    k = KH(P, Hs, parts=parts)
    for p in parts:
        k.splitall(p)
    k.th("tmdler")
    pre = f"( ( {FF} ` a ) = ( {FF} ` c ) /\\ ( {FF} ` b ) = ( {FF} ` d ) )"
    k1 = k.sub(pre)
    k1.splitall(pre)
    for x, y in (("a", "c"), ("b", "d")):
        for w in (x, y):
            s = P.s("tmdlfv", ["hr"], f"|- ( {w} e. {T0S} -> ( {FF} ` {w} ) "
                    f"= [ {w} ] R )")
            k1.add("syl", [f"{w} e. {T0S}", s], f"( {FF} ` {w} ) = [ {w} ] R")
        k1.add("3eqtr3d", [f"( {FF} ` {x} ) = ( {FF} ` {y} )",
                           f"( {FF} ` {x} ) = [ {x} ] R",
                           f"( {FF} ` {y} ) = [ {y} ] R"],
               f"[ {x} ] R = [ {y} ] R")
        k1.add("erth", [ER, f"{x} e. {T0S}"],
               f"( {x} R {y} <-> [ {x} ] R = [ {y} ] R )")
        k1.add("mpbird", [f"[ {x} ] R = [ {y} ] R",
                          f"( {x} R {y} <-> [ {x} ] R = [ {y} ] R )"],
               f"{x} R {y}")
    k1.th("tmdllcomp", A="a", B="b", C="c", D="d")
    k1.need("( a R c /\\ b R d )")
    g = "( a L b <-> c L d )"
    k1.add("mpd", ["( a R c /\\ b R d )", f"( ( a R c /\\ b R d ) -> {g} )"],
           g)
    ce = k.add("ex", [k1.get(g)], f"( {pre} -> {g} )")
    BX = f"( ( ph /\\ X e. {T0S} /\\ Y e. {T0S} ) -> ( ( {FF} ` X ) ( le ` "
    BX += f"W ) ( {FF} ` Y ) <-> X L Y ) )"
    # Rewrite at A and B.
    parts = ["ph", f"A e. {T0S}", f"B e. {T0S}"]
    Hs = gr.conj(parts)
    c = KH(P, Hs, parts=parts)
    i2 = P.s("imasleval", [qv, v, on, z, l, n, ce], "|- " + BX.replace(
        "X", "A").replace("Y", "B"))
    LB = f"( ( {FF} ` A ) ( le ` W ) ( {FF} ` B ) <-> A L B )"
    c.facts[LB] = i2
    for w in "AB":
        s = P.s("tmdlfv", ["hr"], f"|- ( {w} e. {T0S} -> ( {FF} ` {w} ) "
                f"= [ {w} ] R )")
        c.add("syl", [f"{w} e. {T0S}", s], f"( {FF} ` {w} ) = [ {w} ] R")
    E2 = f"( ( {FF} ` A ) ( le ` W ) ( {FF} ` B ) <-> [ A ] R ( le ` W ) " \
         "[ B ] R )"
    c.add("breq12d", [f"( {FF} ` A ) = [ A ] R", f"( {FF} ` B ) = [ B ] R"],
          E2)
    lbr(c, "A", "B")
    goal = f"( [ A ] R ( le ` W ) [ B ] R <-> {DL('A', 'B')} )"
    c.add("3bitr3d", [LB, E2, f"( A L B <-> {DL('A', 'B')} )"], goal)
    thm("tmdlle", "The order relation of the Henkin term model on classes "
        "of closed terms, by ~ imasleval .", f"( {Hs} -> {goal} )", P.steps,
        hyps=HALL)


p_ceq()
p_lcomp()
p_le()


import agent_gsnd as gsn  # noqa: E402

_CN = [0]


def cong_eqv(P, var, val, tree):
    """Proves ` ( var = val -> ( t <-> t' ) ) ` for a gsnd tree; returns the
    new tree and the step name in ` P ` ."""
    S = gsn.Steps()
    new, st = S.eqv(var, val, tree)
    _CN[0] += 1
    pre = f"c{_CN[0]}x"
    ren = {}
    for stp in S.steps:
        name = pre + stp[0]
        ren[stp[0]] = name
        hyps = " ".join(ren.get(h, h) for h in stp[2].split())
        P.steps.append((name, stp[1], hyps) + tuple(stp[3:]))
    return new, ren[st]


def p_ralqs():
    hy = [("rq1", "|- R e. _V"),
          ("rq2", "|- ( x = [ y ] R -> ( ps <-> ch ) )")]
    P = Pf()
    a1 = P.s("ecelqsi", ["rq1"], "|- ( y e. A -> [ y ] R e. ( A /. R ) )")
    a2 = P.s("rspcv", ["rq2"], "|- ( [ y ] R e. ( A /. R ) -> ( A. x e. ( "
             "A /. R ) ps -> ch ) )")
    a3 = P.s("syl", [a1, a2], "|- ( y e. A -> ( A. x e. ( A /. R ) ps -> "
             "ch ) )")
    a4 = P.s("com12", [a3], "|- ( A. x e. ( A /. R ) ps -> ( y e. A -> ch "
             ") )")
    a5 = P.s("ralrimiv", [a4], "|- ( A. x e. ( A /. R ) ps -> A. y e. A ch "
             ")")
    b6 = P.s("elqsi", [], "|- ( x e. ( A /. R ) -> E. y e. A x = [ y ] R )")
    b7 = P.s("biimparc", ["rq2"], "|- ( ( ch /\\ x = [ y ] R ) -> ps )")
    b8 = P.s("a1i", [b7], "|- ( y e. A -> ( ( ch /\\ x = [ y ] R ) -> ps ) "
             ")")
    b9 = P.s("rexlimiv", [b8], "|- ( E. y e. A ( ch /\\ x = [ y ] R ) -> "
             "ps )")
    b10 = P.s("r19.29", [], "|- ( ( A. y e. A ch /\\ E. y e. A x = [ y ] R "
              ") -> E. y e. A ( ch /\\ x = [ y ] R ) )")
    b11 = P.s("syl", [b10, b9], "|- ( ( A. y e. A ch /\\ E. y e. A x = [ y "
              "] R ) -> ps )")
    b12 = P.s("sylan2", [b6, b11], "|- ( ( A. y e. A ch /\\ x e. ( A /. R ) "
              ") -> ps )")
    b13 = P.s("ralrimiva", [b12], "|- ( A. y e. A ch -> A. x e. ( A /. R ) "
              "ps )")
    concl = "( A. x e. ( A /. R ) ps <-> A. y e. A ch )"
    P.s("impbii", [a5, b13], "|- " + concl)
    dv = ["$d x y $.", "$d x A $.", "$d y A $.", "$d x R $.", "$d y R $.",
          "$d x ch $.", "$d y ps $."]
    t = dict(label="tmdlralqs", lean=None, text="A universal quantifier "
             "over a quotient set is a universal quantifier over the "
             "representatives.  " + INFRA, hyps=hy, concl="|- " + concl,
             steps=P.steps, dvlines=dv)
    ALL.append(t)
    LEM["tmdlralqs"] = concl
    MINE["tmdlralqs"] = ["rq1", "rq2"]
    P = Pf()
    b1 = P.s("notbid", ["rq2"], "|- ( x = [ y ] R -> ( -. ps <-> -. ch ) )")
    b2 = P.s("tmdlralqs", ["rq1", b1], "|- ( A. x e. ( A /. R ) -. ps <-> "
             "A. y e. A -. ch )")
    b3 = P.s("notbii", [b2], "|- ( -. A. x e. ( A /. R ) -. ps <-> -. A. y "
             "e. A -. ch )")
    b4 = P.s("dfrex2", [], "|- ( E. x e. ( A /. R ) ps <-> -. A. x e. ( A "
             "/. R ) -. ps )")
    b5 = P.s("dfrex2", [], "|- ( E. y e. A ch <-> -. A. y e. A -. ch )")
    concl = "( E. x e. ( A /. R ) ps <-> E. y e. A ch )"
    P.s("3bitr4i", [b3, b4, b5], "|- " + concl)
    t = dict(label="tmdlrexqs", lean=None, text="An existential quantifier "
             "over a quotient set is an existential quantifier over the "
             "representatives, by ~ tmdlralqs .  " + INFRA, hyps=hy,
             concl="|- " + concl, steps=P.steps, dvlines=dv)
    ALL.append(t)
    LEM["tmdlrexqs"] = concl
    MINE["tmdlrexqs"] = ["rq1", "rq2"]


def pa_inst(c, ax, k, terms):
    """Instance of the PA minus axiom ` ax ` at the closed ` terms ` ,
    proved in ` c ` to be in ` H ` .  Returns the instance."""
    axs = stmt(ax).rsplit(" e. PAmn", 1)[0]
    c.cl(ax, f"{axs} e. PAmn")
    c.add("sseldd", ["PAmn C_ H", f"{axs} e. PAmn"], f"{axs} e. H")
    c.cl(ax + "sf", f"{axs} e. {S0}")
    prv(c, axs)
    body = axs
    for _ in range(k):
        body = " ".join(body.split()[3:-1])
    x = body
    for idx, u in enumerate(terms):
        kk = k - idx
        c.need(f"{x} e. ( SForm ` {kk} )")
        if kk >= 2:
            c.th(f"eqthnpai{kk}", A=x, U=u, T="H")
        else:
            c.th("prvnqai", A=x, U=u, T="H")
        x = f"( {kk - 1} ( FSubst ` {x} ) {u} )"
    prev, prevv, pe = body, body, None
    for idx, u in enumerate(terms):
        kd = str(k - 1 - idx)
        cur = f"( {kd} ( FSubst ` {prev} ) {u} )"
        facts = []
        if pe is not None:
            f1 = gr.eq(f"( FSubst ` {prev} )", f"( FSubst ` {prevv} )")
            c.add("fveq2d", [pe], f1)
            f2 = gr.eq(cur, f"( {kd} ( FSubst ` {prevv} ) {u} )")
            c.add("oveqd", [f1], f2)
            facts.append(f2)
        v, f3 = gr.fs(c, kd, u, prevv, str(k))
        facts.append(f3)
        pe = gr.chain(c, *facts)
        prev, prevv = cur, v
    c.add("breqtrd", [f"H |-n {prev}", pe], f"H |-n {prevv}")
    unprv(c, prevv)
    return prevv


def p_inst(label, ax, k, terms, want, word):
    parts = ["ph"] + [f"{t} e. {T0S}" for t in terms]
    if len(parts) == 3:
        parts = ["ph", f"( {terms[0]} e. {T0S} /\\ {terms[1]} e. {T0S} )"]
    P, Hs, c = start(parts)
    got = pa_inst(c, ax, k, terms)
    assert got == want, (got, want)
    thm(label, f"Instance of the PA minus axiom ~ {ax} ({word}) at closed "
        "terms, in ` H ` .", f"( {Hs} -> {want} e. H )", P.steps)


p_ralqs()
p_inst("tmdliadd0", "pamnadd0", 1, ["A"], "( ( A +n 0n ) =n A )",
       "zero is a right identity")
p_inst("tmdliaddcom", "pamnaddcom", 2, ["A", "B"],
       "( ( A +n B ) =n ( B +n A ) )", "commutativity of addition")
p_inst("tmdlimul1", "pamnmul1", 1, ["A"], "( ( A .n 1n ) =n A )",
       "one is a right identity")
p_inst("tmdlimulcom", "pamnmulcom", 2, ["A", "B"],
       "( ( A .n B ) =n ( B .n A ) )", "commutativity of multiplication")


def p_irr():
    P, Hs, c = start(["ph", f"A e. {T0S}"])
    axs = stmt("pamnltirr").rsplit(" e. PAmn", 1)[0]
    c.cl("pamnltirr", f"{axs} e. PAmn")
    c.add("sseldd", ["PAmn C_ H", f"{axs} e. PAmn"], f"{axs} e. H")
    X = "( ( BVar ` 0 ) -.<n ( BVar ` 0 ) )"
    Y = "( ( BVar ` 0 ) <n ( BVar ` 0 ) )"
    c.need(f"{X} e. ( SForm ` 1 )")
    bi = c.th("tmdlal", A=X)
    AL = f"A. u e. {T0S} ( 0 ( FSubst ` {X} ) u ) e. H"
    c.add("mpbid", [f"{axs} e. H", bi], AL)
    c.inst(AL, ["A"])
    SX = f"( 0 ( FSubst ` {X} ) A )"
    e1 = c.th("fneglt", A="( BVar ` 0 )", B="( BVar ` 0 )")
    c.add("fveq2d", [e1], f"( FSubst ` ( FNeg ` {Y} ) ) = ( FSubst ` {X} )")
    e2 = gr.eq(f"( 0 ( FSubst ` ( FNeg ` {Y} ) ) A )", SX)
    c.add("oveqd", [f"( FSubst ` ( FNeg ` {Y} ) ) = ( FSubst ` {X} )"], e2)
    c.need(f"{Y} e. ( SForm ` 1 )")
    c.th("eqthnpstm", A="A", N="1")
    e3 = c.th("sfnegopsubst", A=Y, U="A", K="0", N="1")
    v, e4 = gr.fs(c, "0", "A", Y, "1")
    assert v == "( A <n A )", v
    e5 = gr.eq(f"( FNeg ` ( 0 ( FSubst ` {Y} ) A ) )", f"( FNeg ` {v} )")
    c.add("fveq2d", [e4], e5)
    e6 = gr.eq(SX, f"( FNeg ` {v} )")
    e7 = gr.eq(f"( 0 ( FSubst ` ( FNeg ` {Y} ) ) A )", f"( FNeg ` {v} )")
    c.add("eqtrd", [e3, e5], e7)
    c.add("eqtr3d", [e2, e7], e6)
    c.add("eqeltrrd", [e6, f"{SX} e. H"], f"( FNeg ` {v} ) e. H")
    bi = c.th("tmdlneg", A=v)
    c.add("mpbid", [f"( FNeg ` {v} ) e. H", bi], f"-. {v} e. H")
    thm("tmdlirr", "No closed term is provably less than itself in ` H ` , "
        "by the PA minus axiom ~ pamnltirr .", f"( {Hs} -> -. ( A <n A ) "
        "e. H )", P.steps)


def split_eq_r(s):
    return gr.split_eq(s)[1]


def p_lt():
    parts = ["ph", f"A e. {T0S}", f"B e. {T0S}"]
    P, Hs, c = start(parts)
    c.th("tmdler")
    DLT = "( A <n B ) e. H"
    DEQ = "( A =n B ) e. H"
    # An order atom in H excludes the equation.
    c1 = c.sub(DLT)
    c2 = c1.sub(DEQ)
    rput(c2, "A", "B")
    c2.add("ersym", [ER, "A R B"], "B R A")
    c2.add("erref", [ER, f"A e. {T0S}"], "A R A")
    c2.th("tmdlclt", A="A", B="B", C="A", D="A")
    c2.need("( A R A /\\ B R A )")
    imp = f"( {DLT} -> ( A <n A ) e. H )"
    c2.add("mpd", ["( A R A /\\ B R A )", f"( ( A R A /\\ B R A ) -> {imp} )"],
           imp)
    c2.add("mpd", [DLT, imp], "( A <n A ) e. H")
    c1.add("ex", [c2.get("( A <n A ) e. H")], f"( {DEQ} -> ( A <n A ) e. H )")
    c1.th("tmdlirr", A="A")
    c1.add("mtod", ["-. ( A <n A ) e. H", f"( {DEQ} -> ( A <n A ) e. H )"],
           f"-. {DEQ}")
    c.add("ex", [c1.get(f"-. {DEQ}")], f"( {DLT} -> -. {DEQ} )")
    c.add("pm4.71d", [f"( {DLT} -> -. {DEQ} )"],
          f"( {DLT} <-> ( {DLT} /\\ -. {DEQ} ) )")
    # The order of the structure.
    wv = P.s("ovex", [], "|- ( Q /s R ) e. _V")
    we = P.s("eqeltri", ["hw", wv], "|- W e. _V")
    c.add("a1i", [we], "W e. _V")
    rx = P.s("tmdlrex", ["hr"], "|- R e. _V")
    for w in "AB":
        e = P.s("ecexg", [], f"|- ( R e. _V -> [ {w} ] R e. _V )")
        e2 = P.s("ax-mp", [rx, e], f"|- [ {w} ] R e. _V")
        c.add("a1i", [e2], f"[ {w} ] R e. _V")
    l1 = P.s("eqid", [], "|- ( le ` W ) = ( le ` W )")
    l2 = P.s("eqid", [], "|- ( lt ` W ) = ( lt ` W )")
    LE = "[ A ] R ( le ` W ) [ B ] R"
    NE = "[ A ] R =/= [ B ] R"
    LT = "[ A ] R ( lt ` W ) [ B ] R"
    pv = P.s("pltval", [l1, l2], f"|- ( ( W e. _V /\\ [ A ] R e. _V /\\ [ B "
             f"] R e. _V ) -> ( {LT} <-> ( {LE} /\\ {NE} ) ) )")
    c.add("syl3anc", ["W e. _V", "[ A ] R e. _V", "[ B ] R e. _V", pv],
          f"( {LT} <-> ( {LE} /\\ {NE} ) )")
    c.th("tmdlle", A="A", B="B")
    c.add("erth", [ER, f"A e. {T0S}"], "( A R B <-> [ A ] R = [ B ] R )")
    bi, body = rbr_bi(P, "A", "B")
    c.add("a1i", [bi], f"( A R B <-> {body} )")
    M = f"( A e. {T0S} /\\ B e. {T0S} )"
    c.need(M)
    i = P.s("ibar", [], f"|- ( {M} -> ( {DEQ} <-> {body} ) )")
    c.add("syl", [M, i], f"( {DEQ} <-> {body} )")
    c.add("bitr4d", [f"( A R B <-> {body} )", f"( {DEQ} <-> {body} )"],
          f"( A R B <-> {DEQ} )")
    c.add("bitr3d", [f"( A R B <-> {DEQ} )",
                     "( A R B <-> [ A ] R = [ B ] R )"],
          f"( {DEQ} <-> [ A ] R = [ B ] R )")
    c.add("necon3bbid", [f"( {DEQ} <-> [ A ] R = [ B ] R )"],
          f"( -. {DEQ} <-> {NE} )")
    c.add("bicomd", [f"( -. {DEQ} <-> {NE} )"], f"( {NE} <-> -. {DEQ} )")
    D = DL("A", "B")
    c.add("anbi12d", [f"( {LE} <-> {D} )", f"( {NE} <-> -. {DEQ} )"],
          f"( ( {LE} /\\ {NE} ) <-> ( {D} /\\ -. {DEQ} ) )")
    pm = P.s("pm5.61", [], f"|- ( ( {D} /\\ -. {DEQ} ) <-> ( {DLT} /\\ -. "
             f"{DEQ} ) )")
    c.add("a1i", [pm], f"( ( {D} /\\ -. {DEQ} ) <-> ( {DLT} /\\ -. {DEQ} ) )")
    goal = f"( {LT} <-> {DLT} )"
    x1 = c.add("bitrd", [f"( {LT} <-> ( {LE} /\\ {NE} ) )",
                         f"( ( {LE} /\\ {NE} ) <-> ( {D} /\\ -. {DEQ} ) )"],
               f"( {LT} <-> ( {D} /\\ -. {DEQ} ) )")
    c.add("bitrd", [x1, f"( ( {D} /\\ -. {DEQ} ) <-> ( {DLT} /\\ -. {DEQ} "
                    ") )"], f"( {LT} <-> ( {DLT} /\\ -. {DEQ} ) )")
    c.add("bitr4d", [f"( {LT} <-> ( {DLT} /\\ -. {DEQ} ) )",
                     f"( {DLT} <-> ( {DLT} /\\ -. {DEQ} ) )"], goal)
    thm("tmdllt", "The strict order of the Henkin term model on classes of "
        "closed terms:  ` ( lt `` W ) ` is the order ` ( le `` W ) ` minus "
        "the identity by ~ pltval , and an order atom in ` H ` excludes the "
        "equation by ~ tmdlirr .", f"( {Hs} -> {goal} )", P.steps, hyps=HALL)


p_irr()
p_lt()


def p_unit(label, op, unit, wop, idc, ins0, inscom, vlab, extra, word):
    """` idc ` equals the class of ` unit ` ; ` extra(P) ` gives the steps
    for the base, identity and operation hypotheses of ~ ismgmid ."""
    P, Hs, c = start(["ph"])
    BW = "( Base ` W )"
    c.th("tmdlbas")
    c.th("tmdler")
    c.need(f"{unit} e. {T0S}")
    rx = P.s("tmdlrex", ["hr"], "|- R e. _V")
    U = f"[ {unit} ] R"
    s = P.s("ecelqsi", [rx], f"|- ( {unit} e. {T0S} -> {U} e. {QS} )")
    c.add("syl", [f"{unit} e. {T0S}", s], f"{U} e. {QS}")
    c.add("eleqtrrd", [f"{U} e. {QS}", f"{BW} = {QS}"], f"{U} e. {BW}")

    def psi(e, x):
        return ("an", ("eq", ("ov", e, wop, x), x),
                ("eq", ("ov", x, wop, e), x))
    R_ = gsn.R
    cy = c.sub(f"y e. {T0S}")
    a = f"( y {op} {unit} )"
    b = f"( {unit} {op} y )"
    cy.th(ins0, A="y")
    cy.th(inscom, A=unit, B="y")
    rput(cy, a, "y")
    rput(cy, b, a)
    cy.add("ertr", [ER], f"( ( {b} R {a} /\\ {a} R y ) -> {b} R y )")
    cy.need(f"( {b} R {a} /\\ {a} R y )")
    cy.add("mpd", [f"( {b} R {a} /\\ {a} R y )",
                   f"( ( {b} R {a} /\\ {a} R y ) -> {b} R y )"], f"{b} R y")
    for t in (a, b):
        cy.add("erth", [ER, f"{t} e. {T0S}"],
               f"( {t} R y <-> [ {t} ] R = [ y ] R )")
        cy.add("mpbid", [f"{t} R y", f"( {t} R y <-> [ {t} ] R = [ y ] R )"],
               f"[ {t} ] R = [ y ] R")
    e1 = cy.th(vlab, A=unit, B="y")
    e2 = cy.th(vlab, A="y", B=unit)
    g1 = f"( {U} {wop} [ y ] R ) = [ y ] R"
    g2 = f"( [ y ] R {wop} {U} ) = [ y ] R"
    cy.add("eqtrd", [e1, f"[ {b} ] R = [ y ] R"], g1)
    cy.add("eqtrd", [e2, f"[ {a} ] R = [ y ] R"], g2)
    body = R_(psi(U, "[ y ] R"))
    cy.add("jca", [g1, g2], body)
    ally = f"A. y e. {T0S} {body}"
    n = P.s("ralrimiva", [cy.get(body)], f"|- ( {c.s} -> {ally} )")
    c.facts[ally] = n
    _, h = cong_eqv(P, "x", "[ y ] R", psi(U, "x"))
    allx = f"A. x e. {QS} {R_(psi(U, 'x'))}"
    q = P.s("tmdlralqs", [rx, h], f"|- ( {allx} <-> {ally} )")
    c.add("a1i", [q], f"( {allx} <-> {ally} )")
    c.add("mpbird", [ally, f"( {allx} <-> {ally} )"], allx)
    allb = f"A. x e. {BW} {R_(psi(U, 'x'))}"
    c.add("raleqdv", [f"{BW} = {QS}"], f"( {allb} <-> {allx} )")
    c.add("mpbird", [allx, f"( {allb} <-> {allx} )"], allb)
    both = f"( {U} e. {BW} /\\ {allb} )"
    c.add("jca", [f"{U} e. {BW}", allb], both)
    tree = ("ral", "x", BW, psi("e", "x"))
    _, h = cong_eqv(P, "e", U, tree)
    ex = f"E. e e. {BW} {R_(tree)}"
    r = P.s("rspcev", [h], f"|- ( {both} -> {ex} )")
    c.add("syl", [both, r], ex)
    hb, ho, hp = extra(P)
    m = P.s("ismgmid", [hb, ho, hp, c.get(ex)],
            f"|- ( ph -> ( {both} <-> {idc} = {U} ) )")
    c.add("mpbid", [both, m], f"{idc} = {U}")
    thm(label, f"The {word} of the Henkin term model is the class of "
        f"` {unit} ` , by ~ ismgmid and the PA minus axioms in ` H ` .",
        f"( ph -> {idc} = {U} )", P.steps, hyps=HALL)


def _x0g(P):
    return (P.s("eqid", [], "|- ( Base ` W ) = ( Base ` W )"),
            P.s("eqid", [], "|- ( 0g ` W ) = ( 0g ` W )"),
            P.s("eqid", [], "|- ( +g ` W ) = ( +g ` W )"))


def _x1r(P):
    G = "( mulGrp ` W )"
    g = P.s("eqid", [], f"|- {G} = {G}")
    b0 = P.s("eqid", [], "|- ( Base ` W ) = ( Base ` W )")
    b = P.s("mgpbas", [g, b0], f"|- ( Base ` W ) = ( Base ` {G} )")
    o0 = P.s("eqid", [], "|- ( 1r ` W ) = ( 1r ` W )")
    o = P.s("ringidval", [g, o0], f"|- ( 1r ` W ) = ( 0g ` {G} )")
    p0 = P.s("eqid", [], "|- ( .r ` W ) = ( .r ` W )")
    p = P.s("mgpplusg", [g, p0], f"|- ( .r ` W ) = ( +g ` {G} )")
    return b, o, p


p_unit("tmdl0g", "+n", "0n", "( +g ` W )", "( 0g ` W )", "tmdliadd0",
       "tmdliaddcom", "tmdladd", _x0g, "zero")
p_unit("tmdl1r", ".n", "1n", "( .r ` W )", "( 1r ` W )", "tmdlimul1",
       "tmdlimulcom", "tmdlmul", _x1r, "unity")


import agent_gtcl as G  # noqa: E402

_GR = G.R


def _gR(t):
    if isinstance(t, tuple) and t[0] == "ec":
        return f"[ {_gR(t[1])} ] {t[2]}"
    if isinstance(t, tuple) and t[0] in ("ov", "fv", "eq", "el", "imp"):
        return {"ov": lambda: f"( {_gR(t[1])} {_gR(t[2])} {_gR(t[3])} )",
                "fv": lambda: f"( {_gR(t[1])} ` {_gR(t[2])} )",
                "eq": lambda: f"{_gR(t[1])} = {_gR(t[2])}",
                "el": lambda: f"{_gR(t[1])} e. {_gR(t[2])}",
                "imp": lambda: f"( {_gR(t[1])} -> {_gR(t[2])} )"}[t[0]]()
    return _GR(t)


G.R = _gR


class GS(G.Steps):
    def cong(self, ctx, t, m):
        if isinstance(t, tuple) and t[0] == "ec":
            nt, s = self.cong(ctx, t[1], m)
            if s is None:
                return t, None
            new = ("ec", nt, t[2])
            return new, self.add("eceq1d", s, self.eqf(ctx, t, new))
        if isinstance(t, tuple) and t[0] == "ov":
            res = [self.cong(ctx, x, m) for x in t[1:]]
            if res[1][1] is not None:
                new = ("ov",) + tuple(x for x, _ in res)
                names = []
                for old, (nt, st) in zip((t[2], t[1], t[3]),
                                         (res[1], res[0], res[2])):
                    if st is None:
                        st = self.add("eqidd", "",
                                      f"( {ctx} -> {G.R(old)} = {G.R(old)} )")
                    names.append(st)
                return new, self.add("oveq123d", " ".join(names),
                                     self.eqf(ctx, t, new))
        return super().cong(ctx, t, m)


MW = "( ( Base ` W ) ^m NN0 )"


def BSof(S):
    return f"( k e. NN0 |-> [ ( {S} ` k ) ] R )"


BS = BSof("S")
F0 = BSof("FVar")


def p_asg():
    P, Hs, c = start(["ph", f"S : NN0 --> {T0S}"])
    c.th("tmdlbas")
    ck = c.sub("k e. NN0")
    ck.add("ffvelcdmd", [f"S : NN0 --> {T0S}", "k e. NN0"],
           f"( S ` k ) e. {T0S}")
    rx = P.s("tmdlrex", ["hr"], "|- R e. _V")
    s = P.s("ecelqsi", [rx], f"|- ( ( S ` k ) e. {T0S} -> [ ( S ` k ) ] R "
            f"e. {QS} )")
    ck.add("syl", [f"( S ` k ) e. {T0S}", s], f"[ ( S ` k ) ] R e. {QS}")
    ck.add("eleqtrrd", [f"[ ( S ` k ) ] R e. {QS}", f"( Base ` W ) = {QS}"],
           "[ ( S ` k ) ] R e. ( Base ` W )")
    f = P.s("fmpttd", [ck.get("[ ( S ` k ) ] R e. ( Base ` W )")],
            f"|- ( {Hs} -> {BS} : NN0 --> ( Base ` W ) )")
    c.facts[f"{BS} : NN0 --> ( Base ` W )"] = f
    c.cl("fvex", "( Base ` W ) e. _V")
    c.cl("nn0ex", "NN0 e. _V")
    c.add("elmapdd", ["( Base ` W ) e. _V", "NN0 e. _V",
                      f"{BS} : NN0 --> ( Base ` W )"], f"{BS} e. {MW}")
    thm("tmdlasg", "The assignment of the classes of a family of closed "
        "terms is an assignment in the Henkin term model.",
        f"( {Hs} -> {BS} e. {MW} )", P.steps, hyps=HALL)
    P = Pf()
    a = P.s("tcfvarf", [], "|- FVar : NN0 --> NN0")
    b0 = P.s("ffn", [], "|- ( FVar : NN0 --> NN0 -> FVar Fn NN0 )")
    b = P.s("ax-mp", [a, b0], "|- FVar Fn NN0")
    z = P.s("0nn0", [], "|- 0 e. NN0")
    d = P.s("stermfvar", [], f"|- ( ( 0 e. NN0 /\\ x e. NN0 ) -> ( FVar ` x "
            f") e. {T0S} )")
    e = P.s("mpan", [z, d], f"|- ( x e. NN0 -> ( FVar ` x ) e. {T0S} )")
    f = P.s("rgen", [e], f"|- A. x e. NN0 ( FVar ` x ) e. {T0S}")
    g = P.s("ffnfv", [], f"|- ( FVar : NN0 --> {T0S} <-> ( FVar Fn NN0 /\\ "
            f"A. x e. NN0 ( FVar ` x ) e. {T0S} ) )")
    P.s("mpbir2an", [b, f, g], f"|- FVar : NN0 --> {T0S}")
    thm("tmdlfvarf", "The free variables are closed terms.",
        f"FVar : NN0 --> {T0S}", P.steps, hyps=[])
    P = Pf()
    a = P.s("tmdlfvarf", [], f"|- FVar : NN0 --> {T0S}")
    b = P.s("tmdlasg", NAMES, f"|- ( ( ph /\\ FVar : NN0 --> {T0S} ) -> "
            f"{F0} e. {MW} )")
    P.s("mpan2", [a, b], f"|- ( ph -> {F0} e. {MW} )")
    thm("tmdlf0", "The canonical free assignment, sending each free "
        "variable to its class, is an assignment in the Henkin term "
        "model.", f"( ph -> {F0} e. {MW} )", P.steps, hyps=HALL)
    P = Pf()
    e1 = P.s("fveq2", [], "|- ( k = A -> ( S ` k ) = ( S ` A ) )")
    e2 = P.s("eceq1d", [e1], "|- ( k = A -> [ ( S ` k ) ] R = [ ( S ` A ) "
             "] R )")
    f = P.s("eqid", [], f"|- {BS} = {BS}")
    x = P.s("tmdlrex", ["hr"], "|- R e. _V")
    g = P.s("ecexg", [], "|- ( R e. _V -> [ ( S ` A ) ] R e. _V )")
    h = P.s("ax-mp", [x, g], "|- [ ( S ` A ) ] R e. _V")
    P.s("fvmpt", [e2, f, h], f"|- ( A e. NN0 -> ( {BS} ` A ) = [ ( S ` A ) "
        "] R )")
    thm("tmdlbsfv", "The value of the assignment of the classes of a "
        "family of terms.", f"( A e. NN0 -> ( {BS} ` A ) = [ ( S ` A ) ] R "
        ")", P.steps, hyps=[DEFR])


def TVW(t):
    return ("fv", ("fv", "TValn", "W"), t)


def p_tv():
    S = GS()
    Hs = f"( ph /\\ S : NN0 --> {T0S} /\\ A e. ( STerm ` N ) )"
    base = G.Ctx(S, Hs)
    base.add("ph", "simp1", "", "ph")
    base.add("sf", "simp2", "", f"S : NN0 --> {T0S}")
    base.add("as", "simp3", "", "A e. ( STerm ` N )")
    base.add("n", "syl", base.get("as") + " " + S.add(
        "stermdm", "", "|- ( A e. ( STerm ` N ) -> N e. NN0 )"), "N e. NN0")
    wv = S.add("ovex", "", "|- ( Q /s R ) e. _V")
    we = S.add("eqeltri", f"hw {wv}", "|- W e. _V")
    base.add("w", "a1i", we, "W e. _V")
    nm = " ".join(NAMES)
    base.add("bm", "syl2anc", base.get("ph") + " " + base.get("sf") + " " +
             S.add("tmdlasg", nm, f"|- ( ( ph /\\ S : NN0 --> {T0S} ) -> "
                   f"{BS} e. {MW} )"), f"{BS} e. {MW}")
    base.add("fm", "syl", base.get("ph") + " " + S.add(
        "tmdlf0", nm, f"|- ( ph -> {F0} e. {MW} )"), f"{F0} e. {MW}")
    BF = f"( {BS} e. {MW} /\\ {F0} e. {MW} )"
    base.add("bf", "jca", base.get("bm") + " " + base.get("fm"), BF)
    ne = S.add("nn0ex", "", "|- NN0 e. _V")
    base.add("nn", "a1i", ne, "NN0 e. _V")
    base.add("sv", "syl2anc", base.get("sf") + " " + base.get("nn") + " " +
             S.add("fex", "", f"|- ( ( S : NN0 --> {T0S} /\\ NN0 e. _V ) -> "
                   "S e. _V )"), "S e. _V")
    TRS = ("fv", "TRewn", "S")
    P = ("eq", ("ov", BS, TVW("t"), F0), ("ec", ("fv", TRS, "t"), "R"))

    def V(x):
        return f"( {BS} ( ( TValn ` W ) ` {x} ) {F0} )"

    def E(x):
        return f"[ ( ( TRewn ` S ) ` {x} ) ] R"

    def var(kind, Sx, trl):
        def f(c):
            X = f"( {kind} ` a )"
            v = "( B" if False else None
            tv = "tvalnbvar" if kind == "BVar" else "tvalnfvar"
            arg = BS if kind == "BVar" else F0
            s1 = S.via("syl3anc", f"{c.get('w')} {c.get('bf')} "
                       f"{c.get('a0')}", tv, f"( ( W e. _V /\\ {BF} /\\ a e. "
                       f"NN0 ) -> {V(X)} = ( {arg} ` a ) )")
            s2 = S.via("syl", c.get("a0"), "tmdlbsfv", f"( a e. NN0 -> ( "
                       f"{arg} ` a ) = [ ( {Sx} ` a ) ] R )")
            S.steps[-2] = S.steps[-2][:2] + ("hr",) + S.steps[-2][3:]
            s3 = S.via("syl2anc", f"{c.get('sv')} {c.get('a0')}", trl,
                       f"( ( S e. _V /\\ a e. NN0 ) -> ( ( TRewn ` S ) ` "
                       f"{X} ) = {'( S ` a )' if kind == 'BVar' else X} )")
            rr = '( S ` a )' if kind == 'BVar' else X
            s4 = S.add("eceq1d", s3, f"( {c.s} -> {E(X)} = [ {rr} ] R )")
            return S.add("eqtr4d", f"{S.add('eqtrd', f'{s1} {s2}')} {s4}",
                         f"( {c.s} -> {V(X)} = {E(X)} )")
        return f

    def const(X, tvl, idl, trl):
        def f(c):
            s1 = S.via("syl2anc", f"{c.get('w')} {c.get('bf')}", tvl,
                       f"( ( W e. _V /\\ {BF} ) -> {V(X)} = ( {idl} ` W ) )")
            lab = "tmdl0g" if X == "0n" else "tmdl1r"
            s2 = S.add("syl", c.get("ph") + " " + S.add(
                lab, nm, f"|- ( ph -> ( {idl} ` W ) = [ {X} ] R )"))
            s3 = S.via("syl", c.get("sv"), trl, f"( S e. _V -> ( ( TRewn ` "
                       f"S ) ` {X} ) = {X} )")
            s4 = S.add("eceq1d", s3, f"( {c.s} -> {E(X)} = [ {X} ] R )")
            return S.add("eqtr4d", f"{S.add('eqtrd', f'{s1} {s2}')} {s4}",
                         f"( {c.s} -> {V(X)} = {E(X)} )")
        return f

    def op(o, tvl, wop, vlab, trl):
        def f(c):
            X = f"( a {o} b )"
            ab = c.add("ab", "jca", c.get("a0") + " " + c.get("b0"),
                       "( a e. NN0 /\\ b e. NN0 )")
            s1 = S.via("syl3anc", f"{c.get('w')} {c.get('bf')} {ab}", tvl,
                       f"( ( W e. _V /\\ {BF} /\\ ( a e. NN0 /\\ b e. NN0 ) "
                       f") -> {V(X)} = ( {V('a')} {wop} {V('b')} ) )")
            s2 = S.add("oveq12d", f"{c.get('pa')} {c.get('pb')}",
                       f"( {c.s} -> ( {V('a')} {wop} {V('b')} ) = ( {E('a')} "
                       f"{wop} {E('b')} ) )")
            ta = "( ( TRewn ` S ) ` a )"
            tb = "( ( TRewn ` S ) ` b )"
            for y, t in (("a", ta), ("b", tb)):
                c.put("t" + y, f"{t} e. {T0S}", S.via(
                    "syl2anc", f"{c.get('s' + y)} {c.get('sf')}", "trewncl",
                    f"( ( {y} e. ( STerm ` N ) /\\ S : NN0 --> {T0S} ) -> "
                    f"{t} e. {T0S} )"))
            s3 = S.add("syl3anc", f"{c.get('ph')} {c.get('ta')} "
                       f"{c.get('tb')} " + S.add(
                           vlab, nm, f"|- ( ( ph /\\ {ta} e. {T0S} /\\ {tb} "
                           f"e. {T0S} ) -> ( [ {ta} ] R {wop} [ {tb} ] R ) = "
                           f"[ ( {ta} {o} {tb} ) ] R )"))
            s4 = S.via("syl3anc", f"{c.get('sv')} {c.get('a0')} "
                       f"{c.get('b0')}", trl, f"( ( S e. _V /\\ a e. NN0 /\\ "
                       f"b e. NN0 ) -> ( ( TRewn ` S ) ` {X} ) = ( {ta} {o} "
                       f"{tb} ) )")
            s5 = S.add("eceq1d", s4, f"( {c.s} -> {E(X)} = [ ( {ta} {o} "
                       f"{tb} ) ] R )")
            x = S.add("eqtrd", f"{S.add('eqtrd', f'{s1} {s2}')} {s3}")
            return S.add("eqtr4d", f"{x} {s5}",
                         f"( {c.s} -> {V(X)} = {E(X)} )")
        return f

    cases = dict(bv=var("BVar", "S", "trewnbvar"),
                 fv=var("FVar", "FVar", "trewnfvar"),
                 zero=const("0n", "tvalnzero", "0g", "trewnzero"),
                 one=const("1n", "tvalnone", "1r", "trewnone"),
                 pln=op("+n", "tvalnpln", "( +g ` W )", "tmdladd",
                        "trewnpln"),
                 mun=op(".n", "tvalnmun", "( .r ` W )", "tmdlmul",
                        "trewnmun"))
    G.induct(S, base, "N", P, cases, "A", base.get("as"))
    thm("tmdltv", "Term lemma for the Henkin term model:  the value of a "
        "semiterm at the assignment of the classes of closed terms ` S ` "
        "and the canonical free assignment is the class of the rewritten "
        "term.  Proved by induction with ~ stermind .",
        f"( {Hs} -> {V('A')} = {E('A')} )", S.steps, hyps=HALL)


p_asg()
p_tv()


_gsnR = gsn.R


def _gsnR2(t):
    if isinstance(t, tuple) and t[0] == "ec":
        return f"[ {_gsnR2(t[1])} ] {_gsnR2(t[2])}"
    return _gsnR(t)


gsn.R = _gsnR2


class GSN(gsn.Steps):
    def cong(self, ctx, t, m):
        if isinstance(t, tuple) and t[0] == "ec":
            nt, s = self.cong(ctx, t[1], m)
            if s is None:
                return t, None
            new = ("ec", nt, t[2])
            return new, self.add("eceq1d", s, self.eqf(ctx, t, new))
        return super().cong(ctx, t, m)


gsn.Steps = GSN
T0M = f"( {T0S} ^m NN0 )"


def BST(S):
    return ("mpt", "k", "NN0", ("ec", ("fv", S, "k"), "R"))


def p_snn():
    P = Pf()
    a = P.s("nn0ex", [], "|- NN0 e. _V")
    b = P.s("stermss", [], f"|- {T0S} C_ NN0")
    c = P.s("mapss", [], f"|- ( ( NN0 e. _V /\\ {T0S} C_ NN0 ) -> {T0M} C_ "
            "( NN0 ^m NN0 ) )")
    d = P.s("mp2an", [a, b, c], f"|- {T0M} C_ ( NN0 ^m NN0 )")
    P.s("sseli", [d], f"|- ( S e. {T0M} -> S e. ( NN0 ^m NN0 ) )")
    thm("tmdlsnn", "A family of closed terms is a family of codes.",
        f"( S e. {T0M} -> S e. ( NN0 ^m NN0 ) )", P.steps, hyps=[])


def p_cons():
    parts = ["ph", f"S : NN0 --> {T0S}", f"Y e. {T0S}"]
    P, Hs, c = start(parts)
    YS = "( Y Consn S )"
    FY = BSof(YS)
    rx = P.s("tmdlrex", ["hr"], "|- R e. _V")
    ex = P.s("ecexg", [], f"|- ( R e. _V -> [ ( {YS} ` k ) ] R e. _V )")
    ex2 = P.s("ax-mp", [rx, ex], f"|- [ ( {YS} ` k ) ] R e. _V")
    eq = P.s("eqid", [], f"|- {FY} = {FY}")
    fn = P.s("fnmpti", [ex2, eq], f"|- {FY} Fn NN0")
    c.add("a1i", [fn], f"{FY} Fn NN0")
    e = P.s("ecexg", [], "|- ( R e. _V -> [ Y ] R e. _V )")
    c.add("a1i", [P.s("ax-mp", [rx, e], "|- [ Y ] R e. _V")], "[ Y ] R e. _V")
    n = P.s("nn0ex", [], "|- NN0 e. _V")
    c.add("a1i", [P.s("mptex", [n], f"|- {BS} e. _V")], f"{BS} e. _V")
    c.need("0 e. NN0")
    f0 = P.s("tmdlbsfv", ["hr"], f"|- ( 0 e. NN0 -> ( {FY} ` 0 ) = [ ( {YS} "
             "` 0 ) ] R )")
    c.add("syl", ["0 e. NN0", f0], f"( {FY} ` 0 ) = [ ( {YS} ` 0 ) ] R")
    c.cl("nn0ex", "NN0 e. _V")
    c.add("elexd", [f"Y e. {T0S}"], "Y e. _V")
    fx = P.s("fex", [], f"|- ( ( S : NN0 --> {T0S} /\\ NN0 e. _V ) -> S e. "
             "_V )")
    c.add("syl2anc", [f"S : NN0 --> {T0S}", "NN0 e. _V", fx], "S e. _V")
    c0 = P.s("consn0", [], f"|- ( ( Y e. _V /\\ S e. _V ) -> ( {YS} ` 0 ) "
             "= Y )")
    c.add("syl2anc", ["Y e. _V", "S e. _V", c0], f"( {YS} ` 0 ) = Y")
    c.add("eceq1d", [f"( {YS} ` 0 ) = Y"], f"[ ( {YS} ` 0 ) ] R = [ Y ] R")
    c.add("eqtrd", [f"( {FY} ` 0 ) = [ ( {YS} ` 0 ) ] R",
                    f"[ ( {YS} ` 0 ) ] R = [ Y ] R"], f"( {FY} ` 0 ) = [ Y ] R")
    ci = c.sub("i e. NN0")
    ci.th("peano2nn0", N="i")
    I1 = "( i + 1 )"
    f1 = P.s("tmdlbsfv", ["hr"], f"|- ( {I1} e. NN0 -> ( {FY} ` {I1} ) = [ "
             f"( {YS} ` {I1} ) ] R )")
    ci.add("syl", [f"{I1} e. NN0", f1], f"( {FY} ` {I1} ) = [ ( {YS} ` {I1} "
           ") ] R")
    cp = P.s("consnp1", [], f"|- ( ( Y e. _V /\\ S e. _V /\\ i e. NN0 ) -> "
             f"( {YS} ` {I1} ) = ( S ` i ) )")
    ci.add("syl3anc", ["Y e. _V", "S e. _V", "i e. NN0", cp],
           f"( {YS} ` {I1} ) = ( S ` i )")
    ci.add("eceq1d", [f"( {YS} ` {I1} ) = ( S ` i )"],
           f"[ ( {YS} ` {I1} ) ] R = [ ( S ` i ) ] R")
    f2 = P.s("tmdlbsfv", ["hr"], f"|- ( i e. NN0 -> ( {BS} ` i ) = [ ( S "
             "` i ) ] R )")
    ci.add("syl", ["i e. NN0", f2], f"( {BS} ` i ) = [ ( S ` i ) ] R")
    g = f"( {FY} ` {I1} ) = ( {BS} ` i )"
    ci.add("3eqtr4d", [f"[ ( {YS} ` {I1} ) ] R = [ ( S ` i ) ] R",
                       f"( {FY} ` {I1} ) = [ ( {YS} ` {I1} ) ] R",
                       f"( {BS} ` i ) = [ ( S ` i ) ] R"], g)
    al = f"A. i e. NN0 {g}"
    c.facts[al] = P.s("ralrimiva", [ci.get(g)], f"|- ( {Hs} -> {al} )")
    pre = (f"( ( {FY} Fn NN0 /\\ [ Y ] R e. _V /\\ {BS} e. _V ) /\\ ( ( {FY} "
           f"` 0 ) = [ Y ] R /\\ {al} ) )")
    c.need(pre)
    ce = P.s("frewnxconsneq", [], f"|- ( {pre} -> {FY} = ( [ Y ] R Consn "
             f"{BS} ) )")
    c.add("syl", [pre, ce], f"{FY} = ( [ Y ] R Consn {BS} )")
    goal = f"( [ Y ] R Consn {BS} ) = {FY}"
    c.add("eqcomd", [f"{FY} = ( [ Y ] R Consn {BS} )"], goal)
    thm("tmdlcons", "Extending the assignment of the classes of a family "
        "of closed terms by the class of ` Y ` gives the assignment of the "
        "extended family, by ~ frewnxconsneq .", f"( {Hs} -> {goal} )",
        P.steps, hyps=HALL)


p_snn()
p_cons()


_old_th = KH.th


def _th(self, label, **m):
    if label not in LEM:
        stmt(label)
    return _old_th(self, label, **m)


KH.th = _th


def _find(self, prefix):
    for k in self.keys():
        if k.startswith(prefix):
            if prefix.endswith("` ") and k.split()[-3] != "`":
                continue
            return k
    return None


KH.find = _find


def _addf(self, ref, hyps, rhs):
    self.add(ref, hyps, rhs)
    return rhs


KH.addf = _addf
BSs = BSof("s")


def SATs(X, b=None, v="s"):
    return f"{b or BSof(v)} ( ( Satn ` W ) ` {X} ) {F0}"


def FRs(X, s="s"):
    return f"( ( FRewn ` {X} ) ` {s} )"


def Qs(X):
    return f"A. s e. {T0M} ( {SATs(X)} <-> {FRs(X)} e. H )"


def QTT(L, X, v="s"):
    return ("ral", v, T0M, ("bi", ("br", BST(v), gsn.SATT(X), F0),
                             ("el", ("fv", ("fv", "FRewn", X), v), "H")))


def BFv(v):
    return f"( {BSof(v)} e. {MW} /\\ {F0} e. {MW} )"


BF = BFv("s")


def kdrop(c, bi, M, Y):
    """From ` ( L <-> ( M /\\ Y ) ) ` and ` M ` in ` c ` , ` ( L <-> Y ) ` ."""
    L = gr.split_top(bi, "<->")[0]
    i = c.P.s("ibar", [], f"|- ( {M} -> ( {Y} <-> ( {M} /\\ {Y} ) ) )")
    c.add("syl", [M, i], f"( {Y} <-> ( {M} /\\ {Y} ) )")
    c.add("bitr4d", [bi, f"( {Y} <-> ( {M} /\\ {Y} ) )"],
          f"( {L} <-> {Y} )")
    return f"( {L} <-> {Y} )"


def bchain(c, *bis):
    """Chains biconditional facts; a fact given as ( '-', f ) is used
    reversed."""
    def parts(b):
        return gr.split_top(b, "<->")
    cur = bis[0]
    for b in bis[1:]:
        a0, a1 = parts(cur)
        if isinstance(b, tuple):
            b = b[1]
            b0, b1 = parts(b)
            assert b1 == a1, (b1, a1)
            new = f"( {a0} <-> {b0} )"
            c.add("bitr4d", [cur, b], new)
        else:
            b0, b1 = parts(b)
            assert b0 == a1, (b0, a1)
            new = f"( {a0} <-> {b1} )"
            c.add("bitrd", [cur, b], new)
        cur = new
    return cur


def sctx(c, v="s"):
    """The context for ` v ` in the families of closed terms."""
    cs = c.sub(f"{v} e. {T0M}")
    ei = cs.P.s("elmapi", [], f"|- ( {v} e. {T0M} -> {v} : NN0 --> {T0S} )")
    cs.add("syl", [f"{v} e. {T0M}", ei], f"{v} : NN0 --> {T0S}")
    sn = cs.P.s("tmdlsnn", [], f"|- ( {v} e. {T0M} -> {v} e. ( NN0 ^m NN0 "
                ") )")
    cs.add("syl", [f"{v} e. {T0M}", sn], f"{v} e. ( NN0 ^m NN0 )")
    cs.th("tmdlasg", S=v)
    cs.th("tmdlf0")
    cs.add("jca", [f"{BSof(v)} e. {MW}", f"{F0} e. {MW}"], BFv(v))
    return cs


def rrs(c1, cs, g, v, X):
    """From ` g ` in ` cs ` for the family ` v ` , the property of ` X `
    with the bound variable ` s ` in ` c1 ` ."""
    a = rr(cs, g, v, T0M)
    if v == "s":
        return a
    t = QTT("N", X, v)
    assert gsn.R(t) == a, (gsn.R(t), a)
    new, h = cong_eqv(c1.P, v, "s", t[3])
    b = gsn.R(("ral", "s", T0M, new))
    cv = c1.P.s("cbvralvw", [h], f"|- ( {a} <-> {b} )")
    c1.add("a1i", [cv], f"( {a} <-> {b} )")
    c1.add("mpbid", [a, f"( {a} <-> {b} )"], b)
    return b


def wex(c):
    P = c.P
    wv = P.s("ovex", [], "|- ( Q /s R ) e. _V")
    we = P.s("eqeltri", ["hw", wv], "|- W e. _V")
    c.add("a1i", [we], "W e. _V")


def rbi(c, x, y):
    """In ` c ` with the terms known, ` ( x R y <-> ( x =n y ) e. H ) ` ."""
    bi, body = rbr_bi(c.P, x, y)
    c.add("a1i", [bi], f"( {x} R {y} <-> {body} )")
    M = f"( {x} e. {T0S} /\\ {y} e. {T0S} )"
    c.need(M)
    return kdrop(c, f"( {x} R {y} <-> {body} )", M, f"( {x} =n {y} ) e. H")


def p_tratom():
    parts = ["ph", "A e. ( STerm ` N )", "C e. ( STerm ` N )"]
    P, Hs, c = start(parts)
    wex(c)
    c.th("tmdler")
    cs = sctx(c)
    TA, TC = "( ( TRewn ` s ) ` A )", "( ( TRewn ` s ) ` C )"
    V = {}
    for x, t in (("A", TA), ("C", TC)):
        cs.th("trewncl", A=x, N="N", S="s", M="0")
        V[x] = gr.split_eq(cs.th("tmdltv", S="s", A=x, N="N"))[0]
    VA, VC = V["A"], V["C"]
    EQ = f"( {TA} =n {TC} )"
    LT = f"( {TA} <n {TC} )"
    res = []
    # Equality.
    cs.add("eqeq12d", [f"{VA} = [ {TA} ] R", f"{VC} = [ {TC} ] R"],
           f"( {VA} = {VC} <-> [ {TA} ] R = [ {TC} ] R )")
    cs.add("erth", [ER, f"{TA} e. {T0S}"],
           f"( {TA} R {TC} <-> [ {TA} ] R = [ {TC} ] R )")
    r = rbi(cs, TA, TC)
    veq = bchain(cs, f"( {VA} = {VC} <-> [ {TA} ] R = [ {TC} ] R )",
                 ("-", f"( {TA} R {TC} <-> [ {TA} ] R = [ {TC} ] R )"), r)
    vlt = None
    for k, op in (("eq", "=n"), ("ne", "=/=n"), ("lt", "<n"),
                  ("nlt", "-.<n")):
        X = f"( A {op} C )"
        sb = cs.th(f"satn{k}b", W="W", V="_V", A="A", C="C", B=BSs, F=F0)
        Y = gr.split_top(gr.split_top(sb, "<->")[1], "/\\")[1]
        d = kdrop(cs, sb, BF, Y)
        fe = cs.th({"eq": "frewneq", "ne": "frewnne", "lt": "frewnlt",
                    "nlt": "frewnnlt"}[k], S="s", A="A", B="C")
        Z = gr.split_eq(fe)[1]
        fh = cs.addf("eleq1d", [fe], f"( {FRs(X)} e. H <-> {Z} e. H )")
        if k == "eq":
            g = bchain(cs, d, veq, ("-", fh))
        elif k == "lt":
            cs.add("breq12d", [f"{VA} = [ {TA} ] R", f"{VC} = [ {TC} ] R"],
                   f"( {Y} <-> [ {TA} ] R ( lt ` W ) [ {TC} ] R )")
            t = cs.th("tmdllt", A=TA, B=TC)
            vlt = bchain(cs, f"( {Y} <-> [ {TA} ] R ( lt ` W ) [ {TC} ] R )",
                         t)
            g = bchain(cs, d, vlt, ("-", fh))
        else:
            base = EQ if k == "ne" else LT
            ng = cs.th("fnegeq" if k == "ne" else "fneglt", A=TA, B=TC)
            cs.add("eqtr4d", [fe, ng], f"{FRs(X)} = ( FNeg ` {base} )")
            cs.add("eleq1d", [f"{FRs(X)} = ( FNeg ` {base} )"],
                   f"( {FRs(X)} e. H <-> ( FNeg ` {base} ) e. H )")
            tn = cs.th("tmdlneg", A=base)
            fh2 = bchain(cs, f"( {FRs(X)} e. H <-> ( FNeg ` {base} ) e. H )",
                         tn)
            if k == "ne":
                m = cs.addf("necon3abid", [veq],
                           f"( {VA} =/= {VC} <-> -. {base} e. H )")
            else:
                m = cs.addf("notbid", [vlt], f"( {Y} <-> -. {base} e. H )")
            g = bchain(cs, d, m, ("-", fh2))
        res.append(rr(cs, g, "s", T0M))
    c.add("jca", res[:2], f"( {res[0]} /\\ {res[1]} )")
    c.add("jca", res[2:], f"( {res[2]} /\\ {res[3]} )")
    goal = f"( ( {res[0]} /\\ {res[1]} ) /\\ ( {res[2]} /\\ {res[3]} ) )"
    c.add("jca", [f"( {res[0]} /\\ {res[1]} )",
                  f"( {res[2]} /\\ {res[3]} )"], goal)
    thm("tmdltratom", "Truth lemma for the Henkin term model, atomic "
        "formulas, by ~ tmdltv , ~ tmdllt and ~ tmdlneg .  Lemma for "
        "~ tmdltrind .", f"( {Hs} -> {goal} )", P.steps, hyps=HALL)


def p_trconst():
    P, Hs, c = start(["ph"])
    wex(c)
    cs = sctx(c)
    res = []
    for C in ("T.n", "F.n"):
        fe = cs.th("frewntop" if C == "T.n" else "frewnbot", S="s")
        fh = cs.addf("eleq1d", [fe], f"( {FRs(C)} e. H <-> {C} e. H )")
        if C == "T.n":
            cs.th("satntopb", W="W", V="_V", B=BSs, F=F0)
            cs.add("mpbird", [BF, f"( {SATs(C)} <-> {BF} )"], SATs(C))
            cs.th("prvntop", T="H", V="_V")
            unprv(cs, "T.n")
            cs.add("mpbird", ["T.n e. H", fh], f"{FRs(C)} e. H")
            g = cs.addf("2thd", [SATs(C), f"{FRs(C)} e. H"],
                       f"( {SATs(C)} <-> {FRs(C)} e. H )")
        else:
            cs.th("satnbotb", W="W", V="_V", B=BSs, F=F0)
            cs.add("mtbird", ["-. F.n e. H", fh], f"-. {FRs(C)} e. H")
            g = cs.addf("2falsed", [f"-. {SATs(C)}", f"-. {FRs(C)} e. H"],
                       f"( {SATs(C)} <-> {FRs(C)} e. H )")
        res.append(rr(cs, f"( {SATs(C)} <-> {FRs(C)} e. H )", "s", T0M))
    goal = f"( {res[0]} /\\ {res[1]} )"
    c.add("jca", res, goal)
    thm("tmdltrconst", "Truth lemma for the Henkin term model, true and "
        "false.  Lemma for ~ tmdltrind .", f"( ph -> {goal} )", P.steps,
        hyps=HALL)


def ihat(cs, QA, X, sval="s"):
    """Instantiates the property ` QA ` of ` X ` at the family ` s ` ."""
    body = f"( {SATs(X)} <-> {FRs(X)} e. H )"
    if sval == "s":
        st = cs.P.s("rsp", [], f"|- ( {QA} -> ( s e. {T0M} -> {body} ) )")
        return cs.addf("sylc", [QA, f"s e. {T0M}", st], body)
    tree = QTT("N", X)[3]
    new, h = cong_eqv(cs.P, "s", sval, tree)
    st = cs.P.s("rspcv", [h], f"|- ( {sval} e. {T0M} -> ( {QA} -> "
                f"{gsn.R(new)} ) )")
    return cs.addf("sylc", [f"{sval} e. {T0M}", QA, st], gsn.R(new))


def p_trbin():
    parts = ["ph", "A e. ( SForm ` N )", "C e. ( SForm ` N )"]
    P, Hs, c = start(parts)
    wex(c)
    IH = f"( {Qs('A')} /\\ {Qs('C')} )"
    c1 = c.sub(IH)
    c1.splitall(IH)
    cs = sctx(c1, "v")
    for x in "AC":
        ihat(cs, Qs(x), x, "v")
        cs.th("frewncl", A=x, N="N", S="v", M="0")
    FA, FC = FRs("A", "v"), FRs("C", "v")
    res = []
    for k, op, ref, lab in (("an", "/\\n", "anbi12d", "tmdlan"),
                            ("or", "\\/n", "orbi12d", "tmdlor")):
        X = f"( A {op} C )"
        sb = cs.th(f"satn{k}b", W="W", V="_V", A="A", C="C", B=BSof("v"), F=F0)
        con = "/\\" if k == "an" else "\\/"
        m = cs.addf(ref, [f"( {SATs('A', v='v')} <-> {FA} e. H )",
                         f"( {SATs('C', v='v')} <-> {FC} e. H )"],
                   f"( ( {SATs('A', v='v')} {con} {SATs('C', v='v')} ) <-> ( {FA} e. H "
                   f"{con} {FC} e. H ) )")
        t = cs.th(lab, A=FA, B=FC)
        fe = cs.th(f"frewn{k}", S="v", A="A", B="C")
        fh = cs.addf("eleq1d", [fe], f"( {FRs(X, "v")} e. H <-> ( {FA} {op} {FC} "
                    ") e. H )")
        g = bchain(cs, sb, m, ("-", t), ("-", fh))
        res.append(rrs(c1, cs, g, "v", X))
    goal = f"( {res[0]} /\\ {res[1]} )"
    c1.add("jca", res, goal)
    c.add("ex", [c1.get(goal)], f"( {IH} -> {goal} )")
    thm("tmdltrbin", "Truth lemma for the Henkin term model, conjunction "
        "and disjunction, by ~ tmdlan and ~ tmdlor .  Lemma for "
        "~ tmdltrind .", f"( {Hs} -> ( {IH} -> {goal} ) )", P.steps,
        hyps=HALL)


def p_trquant():
    N1 = "( N + 1 )"
    parts = ["ph", "N e. NN0", f"A e. ( SForm ` {N1} )"]
    P, Hs, c = start(parts)
    wex(c)
    c.th("tmdlbas")
    c.cl("sformss", f"( SForm ` {N1} ) C_ NN0")
    c.add("sseldd", [f"( SForm ` {N1} ) C_ NN0", f"A e. ( SForm ` {N1} )"],
          "A e. NN0")
    rx = P.s("tmdlrex", ["hr"], "|- R e. _V")
    QA = Qs("A")
    c1 = c.sub(QA)
    cs = sctx(c1, "v")
    SP = "( ( BVar ` 0 ) Consn ( TBSh o. v ) )"
    X = FRs("A", SP)
    cs.th("frewnliftf", S="v", M="0")
    cs.th("frewncl", A="A", N=N1, S=SP, M="( 0 + 1 )")
    cs.cl("0p1e1", "( 0 + 1 ) = 1")
    cs.add("fveq2d", ["( 0 + 1 ) = 1"],
           "( SForm ` ( 0 + 1 ) ) = ( SForm ` 1 )")
    cs.add("eleqtrd", [f"{X} e. ( SForm ` ( 0 + 1 ) )",
                       "( SForm ` ( 0 + 1 ) ) = ( SForm ` 1 )"],
           f"{X} e. ( SForm ` 1 )")
    res = []
    for k, q, rq, rb, cb, lab, eqd in (
            ("al", "A.n", "tmdlralqs", "ralbidva", "cbvralvw", "tmdlal",
             "raleqdv"),
            ("ex", "E.n", "tmdlrexqs", "rexbidva", "cbvrexvw", "tmdlex",
             "rexeqdv")):
        qq = "A." if k == "al" else "E."
        QX = f"( {q} ` A )"
        sb = cs.th(f"satn{k}b", W="W", V="_V", A="A", B=BSof("v"), F=F0, a="z")
        Y = gr.split_top(gr.split_top(sb, "<->")[1], "/\\")[1]
        d = kdrop(cs, sb, BFv("v"), Y)
        body = " ".join(Y.split()[8:])
        e1 = cs.addf(eqd, ["( Base ` W ) = " + QS],
                    f"( {Y} <-> {qq} z e. {QS} {body} )")
        ytree = ("br", ("ov", "z", "Consn", BSof("v")), gsn.SATT("A"), F0)
        new, h = cong_eqv(P, "z", "[ y ] R", ytree)
        Yy = gsn.R(new)
        qs = P.s(rq, [rx, h], f"|- ( {qq} z e. {QS} {body} <-> {qq} y e. "
                 f"{T0S} {Yy} )")
        e2 = cs.addf("a1i", [qs], f"( {qq} z e. {QS} {body} <-> {qq} y e. "
                    f"{T0S} {Yy} )")
        cy = cs.sub(f"y e. {T0S}")
        YS = "( y Consn v )"
        ce = cy.th("tmdlcons", S="v", Y="y")
        b1 = cy.addf("breq1d", [ce], f"( {Yy} <-> {SATs('A', BSof(YS))} )")
        cy.th("consncl", A="y", B="v", X=T0S)
        ih = ihat(cy, QA, "A", YS)
        xi = cy.th("frewnxinst", A="A", N=N1, S="v", W="y")
        SX = f"( 0 ( FSubst ` {X} ) y )"
        xh = cy.addf("eleq1d", [xi], f"( {SX} e. H <-> {FRs('A', YS)} e. H )")
        g = bchain(cy, b1, ih, ("-", xh))
        e3 = cs.addf(rb, [cy.get(g)], f"( {qq} y e. {T0S} {Yy} <-> {qq} y e. "
                    f"{T0S} {SX} e. H )")
        etree = ("el", ("ov", "0", ("fv", "FSubst", X), "y"), "H")
        new, h = cong_eqv(P, "y", "u", etree)
        cv = P.s(cb, [h], f"|- ( {qq} y e. {T0S} {SX} e. H <-> {qq} u e. "
                 f"{T0S} {gsn.R(new)} )")
        e4 = cs.addf("a1i", [cv], f"( {qq} y e. {T0S} {SX} e. H <-> {qq} u "
                    f"e. {T0S} {gsn.R(new)} )")
        t = cs.th(lab, A=X)
        fe = cs.th(f"frewn{k}", S="v", A="A")
        fh = cs.addf("eleq1d", [fe], f"( {FRs(QX, "v")} e. H <-> ( {q} ` {X} ) e. "
                    "H )")
        g = bchain(cs, d, e1, e2, e3, e4, ("-", t), ("-", fh))
        res.append(rrs(c1, cs, g, "v", QX))
    goal = f"( {res[0]} /\\ {res[1]} )"
    c1.add("jca", res, goal)
    c.add("ex", [c1.get(goal)], f"( {QA} -> {goal} )")
    thm("tmdltrquant", "Truth lemma for the Henkin term model, quantifiers: "
        " the classes of closed terms are all elements of the model by "
        "~ tmdlralqs , and an instance is a rewriting by ~ frewnxinst .  "
        "Lemma for ~ tmdltrind .", f"( {Hs} -> ( {QA} -> {goal} ) )",
        P.steps, hyps=HALL)


p_tratom()
p_trconst()
p_trbin()
p_trquant()


def fixup(t, hyps, text):
    """Adapts a theorem made by the agent_gsnd engine to this module."""
    steps = []
    for st in t["steps"]:
        if st[1] in MINE and not st[2].strip():
            st = (st[0], st[1], " ".join(MINE[st[1]])) + tuple(st[3:])
        steps.append(st)
    t["steps"] = steps
    t["hyps"] = list(hyps)
    t["text"] = f"{text}  {INFRA}"
    t["dvlines"] = dvs(t)
    ALL.append(t)
    LEM[t["label"]] = t["concl"][3:]
    MINE[t["label"]] = [h for h, _ in hyps]
    return t


fixup(gsn.mklem("tmdltrlem", QTT, "tmdltrind"), [],
      "Membership in the class of pairs of a level and a code with the "
      "property of the truth lemma ~ tmdltrind .")
fixup(gsn.assemble("tmdltrind", "", "ph", QTT, "tmdltrlem", "tmdltratom",
                   "tmdltrconst", "tmdltrbin", "tmdltrquant"), HALL,
      "Truth lemma for the Henkin term model:  a semiformula is satisfied "
      "at the assignment of the classes of a family of closed terms and "
      "the canonical free assignment exactly when its rewriting by the "
      "family is in ` H ` .  The proof is by induction with ~ sformind .")


def p_truth():
    parts = ["ph", "A e. ( SForm ` N )", f"S : NN0 --> {T0S}"]
    P, Hs, c = start(parts)
    ind = c.th("tmdltrind", A="A", N="N")
    c.cl("fvex", f"{T0S} e. _V")
    c.cl("nn0ex", "NN0 e. _V")
    e = P.s("elmapg", [], f"|- ( ( {T0S} e. _V /\\ NN0 e. _V ) -> ( S e. "
            f"{T0M} <-> S : NN0 --> {T0S} ) )")
    c.add("syl2anc", [f"{T0S} e. _V", "NN0 e. _V", e],
          f"( S e. {T0M} <-> S : NN0 --> {T0S} )")
    c.add("mpbird", [f"S : NN0 --> {T0S}",
                     f"( S e. {T0M} <-> S : NN0 --> {T0S} )"], f"S e. {T0M}")
    tree = QTT("N", "A")[3]
    new, h = cong_eqv(P, "s", "S", tree)
    g = gsn.R(new)
    r = P.s("rspcv", [h], f"|- ( S e. {T0M} -> ( {ind} -> {g} ) )")
    c.add("sylc", [f"S e. {T0M}", ind, r], g)
    thm("tmdltruth", "Truth lemma for the Henkin term model:  a semiformula "
        "is satisfied at the assignment of the classes of the closed terms "
        "` S ` and the canonical free assignment exactly when its rewriting "
        "by ` S ` is in ` H ` , by ~ tmdltrind .", f"( {Hs} -> {g} )",
        P.steps, hyps=HALL)


def p_sat0():
    P, Hs, c = start(["ph", f"A e. {S0}"])
    fv = P.s("tmdlfvarf", [], f"|- FVar : NN0 --> {T0S}")
    c.add("a1i", [fv], f"FVar : NN0 --> {T0S}")
    t = c.th("tmdltruth", A="A", N="0", S="FVar")
    # The rewriting by the free variables fixes a formula of level 0.
    z = P.s("fzo0", [], "|- ( 0 ..^ 0 ) = (/)")
    r1 = P.s("reseq2i", [z], "|- ( FVar |` ( 0 ..^ 0 ) ) = ( FVar |` (/) )")
    r2 = P.s("res0", [], "|- ( FVar |` (/) ) = (/)")
    r3 = P.s("eqtri", [r1, r2], "|- ( FVar |` ( 0 ..^ 0 ) ) = (/)")
    b1 = P.s("reseq2i", [z], "|- ( BVar |` ( 0 ..^ 0 ) ) = ( BVar |` (/) )")
    b2 = P.s("res0", [], "|- ( BVar |` (/) ) = (/)")
    b3 = P.s("eqtri", [b1, b2], "|- ( BVar |` ( 0 ..^ 0 ) ) = (/)")
    rb = P.s("eqtr4i", [r3, b3], "|- ( FVar |` ( 0 ..^ 0 ) ) = ( BVar |` ( "
             "0 ..^ 0 ) )")
    c.add("a1i", [rb], "( FVar |` ( 0 ..^ 0 ) ) = ( BVar |` ( 0 ..^ 0 ) )")
    fid = c.th("prvnleidr", A="A", N="0", S="FVar", M="0")
    c.add("eleq1d", [fid], f"( {FRs('A', 'FVar')} e. H <-> A e. H )")
    g1 = bchain(c, t, f"( {FRs('A', 'FVar')} e. H <-> A e. H )")
    thm("tmdlsatf0", "A formula of level 0 is satisfied in the Henkin term "
        "model at the canonical assignments exactly when it is in ` H ` , by "
        "~ tmdltruth and ~ prvnleidr .", f"( {Hs} -> {g1} )", P.steps,
        hyps=HALL)
    MB = f"B e. {MW}"
    parts = ["ph", f"A e. {S0}", MB]
    P, Hs, c = start(parts)
    wex(c)
    g1 = c.th("tmdlsatf0", A="A")
    c.th("tmdlf0")
    c.need(f"( {MB} /\\ {F0} e. {MW} /\\ {F0} e. {MW} )")
    si = c.th("satnisform0", W="W", V="_V", A="A", B="B", C=F0, F=F0)
    goal = bchain(c, si, g1)
    thm("tmdlsat0", "A formula of level 0 is satisfied in the Henkin term "
        "model at any bound assignment and the canonical free assignment "
        "exactly when it is in ` H ` , by ~ tmdlsatf0 and ~ satnisform0 .",
        f"( {Hs} -> {goal} )", P.steps, hyps=HALL)


p_truth()
p_sat0()


MG = MW


def TVg(b, x, f):
    return f"( {b} ( ( TValn ` W ) ` {x} ) {f} )"


def p_frtv():
    S = GS()
    M3 = f"( B e. {MG} /\\ F e. {MG} /\\ G e. {MG} )"
    AT = "( A e. ( STerm ` N ) /\\ ( TSh ` A ) = A )"
    Hs = f"( {M3} /\\ {AT} )"
    base = G.Ctx(S, Hs)
    base.add("m", "simpl", "", M3)
    base.add("bm", "simp1d", base.get("m"), f"B e. {MG}")
    base.add("fm", "simp2d", base.get("m"), f"F e. {MG}")
    base.add("gm", "simp3d", base.get("m"), f"G e. {MG}")
    base.add("at", "simpr", "", AT)
    base.add("as", "simpld", base.get("at"), "A e. ( STerm ` N )")
    base.add("ts", "simprd", base.get("at"), "( TSh ` A ) = A")
    base.add("n", "syl", base.get("as") + " " + S.add(
        "stermdm", "", "|- ( A e. ( STerm ` N ) -> N e. NN0 )"), "N e. NN0")
    # The structure is a set, since the assignment has a value in its base.
    bf = S.via("syl", base.get("bm"), "elmapi", f"( B e. {MG} -> B : NN0 --> "
               "( Base ` W ) )")
    z0 = S.add("0nn0", "", "|- 0 e. NN0")
    z1 = S.add("a1i", z0, f"|- ( {Hs} -> 0 e. NN0 )")
    b0 = S.add("ffvelcdmd", f"{bf} {z1}", f"|- ( {Hs} -> ( B ` 0 ) e. ( "
               "Base ` W ) )")
    base.add("w", "syl", b0 + " " + S.add(
        "elfvex", "", "|- ( ( B ` 0 ) e. ( Base ` W ) -> W e. _V )"),
        "W e. _V")
    BF = f"( B e. {MG} /\\ F e. {MG} )"
    BG = f"( B e. {MG} /\\ G e. {MG} )"
    base.add("bf", "jca", base.get("bm") + " " + base.get("fm"), BF)
    base.add("bg", "jca", base.get("bm") + " " + base.get("gm"), BG)
    P = ("imp", ("eq", ("fv", "TSh", "t"), "t"),
         ("eq", ("ov", "B", TVW("t"), "F"), ("ov", "B", TVW("t"), "G")))

    def both(c, X, lab, keys, form):
        """The values at ` F ` and ` G ` by ` lab ` , and their equality."""
        sides = []
        for f, k in (("F", "bf"), ("G", "bg")):
            stv = form(f)
            hk = " ".join([c.get("w"), c.get(k)] + [c.get(x) for x in keys])
            syl = {2: "syl2anc", 3: "syl3anc"}[2 + len(keys)]
            sides.append(S.via(syl, hk, lab, stv))
        return S.add("eqtr4d", " ".join(sides),
                     f"( {c.s} -> {TVg('B', X, 'F')} = {TVg('B', X, 'G')} )")

    def bv(c):
        X = "( BVar ` a )"
        e = both(c, X, "tvalnbvar", ["a0"], lambda f: (
            f"( ( W e. _V /\\ ( B e. {MG} /\\ {f} e. {MG} ) /\\ a e. NN0 ) "
            f"-> {TVg('B', X, f)} = ( B ` a ) )"))
        return S.add("a1d", e, f"( {c.s} -> ( ( TSh ` {X} ) = {X} -> "
                     f"{TVg('B', X, 'F')} = {TVg('B', X, 'G')} ) )")

    def fv(c):
        X = "( FVar ` a )"
        a1 = "( a + 1 )"
        e1 = S.via("syl", c.get("a0"), "tshfvar", f"( a e. NN0 -> ( TSh ` {X} "
                   f") = ( FVar ` {a1} ) )")
        e2 = S.add("eqeq1d", e1, f"( {c.s} -> ( ( TSh ` {X} ) = {X} <-> ( "
                   f"FVar ` {a1} ) = {X} ) )")
        p1 = S.via("syl", c.get("a0"), "peano2nn0", f"( a e. NN0 -> {a1} e. "
                   "NN0 )")
        e3 = S.via("syl2anc", f"{p1} {c.get('a0')}", "tcfvareq",
                   f"( ( {a1} e. NN0 /\\ a e. NN0 ) -> ( ( FVar ` {a1} ) = "
                   f"{X} <-> {a1} = a ) )")
        r = S.via("syl", c.get("a0"), "nn0re", "( a e. NN0 -> a e. RR )")
        lt = S.via("syl", r, "ltp1", f"( a e. RR -> a < {a1} )")
        ne = S.add("gtned", f"{r} {lt}", f"( {c.s} -> {a1} =/= a )")
        nn = S.add("neneqd", ne, f"( {c.s} -> -. {a1} = a )")
        n1 = S.add("mtbird", f"{nn} {e3}", f"( {c.s} -> -. ( FVar ` {a1} ) "
                   f"= {X} )")
        n2 = S.add("mtbird", f"{n1} {e2}", f"( {c.s} -> -. ( TSh ` {X} ) = "
                   f"{X} )")
        return S.add("pm2.21d", n2, f"( {c.s} -> ( ( TSh ` {X} ) = {X} -> "
                     f"{TVg('B', X, 'F')} = {TVg('B', X, 'G')} ) )")

    def const(X, lab, idl):
        def f(c):
            e = both(c, X, lab, [], lambda g: (
                f"( ( W e. _V /\\ ( B e. {MG} /\\ {g} e. {MG} ) ) -> "
                f"{TVg('B', X, g)} = ( {idl} ` W ) )"))
            return S.add("a1d", e, f"( {c.s} -> ( ( TSh ` {X} ) = {X} -> "
                         f"{TVg('B', X, 'F')} = {TVg('B', X, 'G')} ) )")
        return f

    def op(o, tsl, eql, tvl, wop):
        def f(c):
            X = f"( a {o} b )"
            Y = f"( ( TSh ` a ) {o} ( TSh ` b ) )"
            c.add("ab", "jca", c.get("a0") + " " + c.get("b0"),
                  "( a e. NN0 /\\ b e. NN0 )")
            for y in "ab":
                t = S.via("syl", c.get("s" + y), "stermoptshcl",
                          f"( {y} e. ( STerm ` N ) -> ( TSh ` {y} ) e. ( "
                          "STerm ` N ) )")
                c.put("h" + y, f"( TSh ` {y} ) e. NN0", S.via(
                    "syl", t, "stermelnn0", f"( ( TSh ` {y} ) e. ( STerm ` N "
                    f") -> ( TSh ` {y} ) e. NN0 )"))
            c.add("hab", "jca", c.get("ha") + " " + c.get("hb"),
                  "( ( TSh ` a ) e. NN0 /\\ ( TSh ` b ) e. NN0 )")
            d = c.ext(f"( TSh ` {X} ) = {X}")
            e1 = S.via("syl", d.get("ab"), tsl, f"( ( a e. NN0 /\\ b e. NN0 "
                       f") -> ( TSh ` {X} ) = {Y} )")
            e2 = S.add("eqtr3d", f"{e1} {d.get('cond')}",
                       f"( {d.s} -> {Y} = {X} )")
            TS = "( ( TSh ` a ) = a /\\ ( TSh ` b ) = b )"
            inj = S.via("syl2anc", f"{d.get('hab')} {d.get('ab')}", eql,
                        f"( ( ( ( TSh ` a ) e. NN0 /\\ ( TSh ` b ) e. NN0 ) "
                        f"/\\ ( a e. NN0 /\\ b e. NN0 ) ) -> ( {Y} = {X} <-> "
                        f"{TS} ) )")
            ts = S.add("mpbid", f"{e2} {inj}", f"( {d.s} -> {TS} )")
            ea = S.add("mpd", f"{S.add('simpld', ts)} {d.get('pa')}",
                       f"( {d.s} -> {TVg('B', 'a', 'F')} = "
                       f"{TVg('B', 'a', 'G')} )")
            eb = S.add("mpd", f"{S.add('simprd', ts)} {d.get('pb')}",
                       f"( {d.s} -> {TVg('B', 'b', 'F')} = "
                       f"{TVg('B', 'b', 'G')} )")
            sides = []
            for g, k in (("F", "bf"), ("G", "bg")):
                sides.append(S.via(
                    "syl3anc", f"{d.get('w')} {d.get(k)} {d.get('ab')}", tvl,
                    f"( ( W e. _V /\\ ( B e. {MG} /\\ {g} e. {MG} ) /\\ ( a "
                    f"e. NN0 /\\ b e. NN0 ) ) -> {TVg('B', X, g)} = ( "
                    f"{TVg('B', 'a', g)} {wop} {TVg('B', 'b', g)} ) )"))
            m = S.add("oveq12d", f"{ea} {eb}", f"( {d.s} -> ( "
                      f"{TVg('B', 'a', 'F')} {wop} {TVg('B', 'b', 'F')} ) = "
                      f"( {TVg('B', 'a', 'G')} {wop} {TVg('B', 'b', 'G')} ) )")
            x = S.add("eqtrd", f"{sides[0]} {m}")
            y = S.add("eqtr4d", f"{x} {sides[1]}",
                      f"( {d.s} -> {TVg('B', X, 'F')} = {TVg('B', X, 'G')} )")
            return S.add("ex", y, f"( {c.s} -> ( ( TSh ` {X} ) = {X} -> "
                         f"{TVg('B', X, 'F')} = {TVg('B', X, 'G')} ) )")
        return f

    cases = dict(bv=bv, fv=fv, zero=const("0n", "tvalnzero", "0g"),
                 one=const("1n", "tvalnone", "1r"),
                 pln=op("+n", "tshpln", "tcplneq", "tvalnpln", "( +g ` W )"),
                 mun=op(".n", "tshmun", "tcmuneq", "tvalnmun", "( .r ` W )"))
    r = G.induct(S, base, "N", P, cases, "A", base.get("as"))
    S.add("mpd", f"{base.get('ts')} {r}")
    thm("tmdlfrtv", "In any structure, the value of a semiterm fixed by the "
        "free shift ` TSh ` does not depend on the free assignment.  Proved "
        "by induction with ~ stermind .", f"( {Hs} -> {TVg('B', 'A', 'F')} "
        f"= {TVg('B', 'A', 'G')} )", S.steps, hyps=[])


p_frtv()


import agent_gtar as gt  # noqa: E402

gt.W0 = "W"
gt.H = "W e. _V"
gt.BW = "( Base ` W )"
gt.M = MG
REN = {"godel1tv": "tmdlfrtv", "godel1atom": "tmdlfratom",
       "godel1const": "tmdlfrconst", "godel1bin": "tmdlfrbin",
       "godel1quant": "tmdlfrquant", "godel1lem": "tmdlfrlem",
       "godel1ind": "tmdlfrind"}


def fixup2(t, label, text):
    """Adapts a theorem of the agent_gtar engine:  new label and text, the
    references renamed, its own distinct variable conditions kept."""
    t["label"] = label
    t["steps"] = [(st[0], REN.get(st[1], st[1])) + tuple(st[2:])
                  for st in t["steps"]]
    t["text"] = f"{text}  {INFRA}"
    t["dvlines"] = list(gt.DV)
    t["hyps"] = []
    ALL.append(t)
    LEM[label] = t["concl"][3:]
    MINE[label] = []
    DFULL[label] = set(v for v in BOUND if v in t["concl"].split())
    return t


WHY = ("in any structure, satisfaction of a semiformula fixed by the free "
       "shift ` FSh ` does not depend on the free assignment")
fixup2(gt.ind_atom(), "tmdlfratom", f"Atoms:  {WHY}, by ~ tmdlfrtv .  "
       "Lemma for ~ tmdlfrind .")
fixup2(gt.ind_const(), "tmdlfrconst", "True and false:  satisfaction does "
       "not depend on the free assignment.  Lemma for ~ tmdlfrind .")
fixup2(gt.ind_bin(), "tmdlfrbin", f"Conjunction and disjunction:  {WHY}, "
       "if this holds for the parts.  Lemma for ~ tmdlfrind .")
fixup2(gt.ind_quant(), "tmdlfrquant", f"Quantifiers:  {WHY}, if this holds "
       "for the body.  Lemma for ~ tmdlfrind .")
fixup2(gsn.mklem("tmdlfrlem", gt.QT, "tmdlfrind"), "tmdlfrlem",
       "Membership in the class of pairs of a level and a code with the "
       "property proved by induction in ~ tmdlfrind .")
fixup2(gsn.assemble("tmdlfrind", "", gt.H, gt.QT, "tmdlfrlem", "tmdlfratom",
                    "tmdlfrconst", "tmdlfrbin", "tmdlfrquant"), "tmdlfrind",
       "In any structure, satisfaction of a semiformula fixed by the free "
       "shift ` FSh ` does not depend on the free assignment.  The proof is "
       "the induction with ~ sformind that proves godel1ind for the "
       "standard model, for a general structure.")


def p_fr():
    P = Pf()
    A0 = "( A e. ( SForm ` N ) /\\ ( FSh ` A ) = A )"
    MS = f"( B e. {MG} /\\ F e. {MG} /\\ G e. {MG} )"
    parts = ["W e. _V", A0, MS]
    Hs = gr.conj(parts)
    c = K(P, Hs, parts=parts)
    for p in parts:
        c.splitall(p)
    Q = gsn.R(gt.QT("N", "A"))
    body = gsn.R(gt.QT("N", "A")[2])
    ind = P.s("tmdlfrind", [], f"|- ( ( W e. _V /\\ A e. ( SForm ` N ) ) -> "
              f"{Q} )")
    c.add("syl2anc", ["W e. _V", "A e. ( SForm ` N )", ind], Q)
    c.add("mpd", ["( FSh ` A ) = A", Q], body)
    S = gsn.Steps()
    t = gt.QT("N", "A")[2]
    st = c.get(body)
    names = {}
    for val, key in (("B", f"B e. {MG}"), ("F", f"F e. {MG}"),
                     ("G", f"G e. {MG}")):
        k_, x, D, B_ = t
        new, h = cong_eqv(P, x, val, B_)
        r = P.s("rspcv", [h], f"|- ( {val} e. {gsn.R(D)} -> ( {gsn.R(t)} -> "
                f"{gsn.R(new)} ) )")
        st = P.s("sylc", [c.get(key), st, r], f"|- ( {Hs} -> {gsn.R(new)} )")
        t = new
    del S, names
    goal = gsn.R(t)
    thm("tmdlfr", "In any structure, satisfaction of a semiformula fixed "
        "by the free shift ` FSh ` does not depend on the free assignment, "
        "by ~ tmdlfrind .  This generalizes godel1fr from the standard "
        "model.", f"( {Hs} -> {goal} )", P.steps, hyps=[])


p_fr()


def inst2(c, fact, t, vals):
    """Instantiates the leading restricted universal quantifiers of the
    tree ` t ` (proved as ` fact ` in ` c ` ) at ` vals ` , pairs of a value
    and its membership fact.  Returns the instance."""
    cur = fact
    for val, mem in vals:
        k_, x, D, B_ = t
        new, h = cong_eqv(c.P, x, val, B_)
        r = c.P.s("rspcv", [h], f"|- ( {val} e. {gsn.R(D)} -> ( {gsn.R(t)} "
                  f"-> {gsn.R(new)} ) )")
        cur = c.addf("sylc", [mem, cur, r], gsn.R(new))
        t = new
    return cur


def p_sent():
    P, Hs, c = start(["ph", "A e. Sentn"])
    wex(c)
    se = stmt("rznsentel")
    A0 = f"( A e. {S0} /\\ ( FSh ` A ) = A )"
    c.add("a1i", [P.s("rznsentel", [], "|- " + se)], se)
    c.add("mpbid", ["A e. Sentn", se], A0)
    c.splitall(A0)
    mo = c.th("modnsform", W="W", V="_V", A="A", N="0")
    ALLT = ("ral", "b", MW, ("ral", "f", MW, ("br", "b", gsn.SATT("A"), "f")))
    ALLS = gsn.R(ALLT)
    assert mo == f"( W |=n A <-> {ALLS} )", mo
    c.th("tmdlf0")
    # A true sentence is in H.
    c1 = c.sub("W |=n A")
    c1.add("mpbid", ["W |=n A", mo], ALLS)
    g = inst2(c1, ALLS, ALLT, [(F0, f"{F0} e. {MW}"), (F0, f"{F0} e. {MW}")])
    t = c1.th("tmdlsatf0", A="A")
    c1.add("mpbid", [g, t], "A e. H")
    c.add("ex", [c1.get("A e. H")], "( W |=n A -> A e. H )")
    # A sentence in H is true.
    c2 = c.sub("A e. H")
    cb = c2.sub(f"b e. {MW}")
    cf = cb.sub(f"f e. {MW}")
    t = cf.th("tmdlsat0", A="A", B="b")
    SB = f"b ( ( Satn ` W ) ` A ) {F0}"
    cf.add("mpbird", ["A e. H", t], SB)
    cf.need(f"( b e. {MW} /\\ {F0} e. {MW} /\\ f e. {MW} )")
    f = cf.th("tmdlfr", A="A", N="0", B="b", F=F0, G="f")
    SF = "b ( ( Satn ` W ) ` A ) f"
    cf.add("mpbid", [SB, f], SF)
    a1 = rr(cf, SF, "f", MW)
    a2 = rr(cb, a1, "b", MW)
    assert a2 == ALLS
    c2.add("mpbird", [ALLS, mo], "W |=n A")
    c.add("ex", [c2.get("W |=n A")], "( A e. H -> W |=n A )")
    goal = "( W |=n A <-> A e. H )"
    c.add("impbid", ["( W |=n A -> A e. H )", "( A e. H -> W |=n A )"], goal)
    thm("tmdlsent", "A sentence is true in the Henkin term model exactly "
        "when it is in ` H ` , by ~ tmdlsat0 and the independence of the "
        "free assignment ~ tmdlfr .", f"( {Hs} -> {goal} )", P.steps,
        hyps=HALL)


def p_srg():
    P, Hs, c = start(["ph"])
    BW = "( Base ` W )"
    hb = P.s("eqid", [], f"|- {BW} = {BW}")
    hp = P.s("eqid", [], "|- ( +g ` W ) = ( +g ` W )")
    ht = P.s("eqid", [], "|- ( .r ` W ) = ( .r ` W )")
    hz = P.s("eqid", [], "|- ( 0g ` W ) = ( 0g ` W )")
    ho = P.s("eqid", [], "|- ( 1r ` W ) = ( 1r ` W )")
    cl = {}
    for lab, op in (("tmdladdcl", "( +g ` W )"), ("tmdlmulcl", "( .r ` W )")):
        cl[lab] = P.s(lab, NAMES, f"|- ( ( ph /\\ x e. {BW} /\\ y e. {BW} ) "
                      f"-> ( x {op} y ) e. {BW} )")
    c.th("tmdlbas")
    rx = P.s("tmdlrex", ["hr"], "|- R e. _V")
    hs = []
    for lab, unit, idc in (("tmdl0g", "0n", "( 0g ` W )"),
                           ("tmdl1r", "1n", "( 1r ` W )")):
        c.th(lab)
        c.need(f"{unit} e. {T0S}")
        s = P.s("ecelqsi", [rx], f"|- ( {unit} e. {T0S} -> [ {unit} ] R e. "
                f"{QS} )")
        c.add("syl", [f"{unit} e. {T0S}", s], f"[ {unit} ] R e. {QS}")
        c.add("eqeltrd", [f"{idc} = [ {unit} ] R", f"[ {unit} ] R e. {QS}"],
              f"{idc} e. {QS}")
        hs.append(c.add("eleqtrrd", [f"{idc} e. {QS}", f"{BW} = {QS}"],
                        f"{idc} e. {BW}"))
    cq = c.sub("q e. PAmn")
    cq.cl("pamnsent", "PAmn C_ Sentn")
    cq.add("sseldd", ["PAmn C_ Sentn", "q e. PAmn"], "q e. Sentn")
    cq.add("sseldd", ["PAmn C_ H", "q e. PAmn"], "q e. H")
    t = cq.th("tmdlsent", A="q")
    cq.add("mpbird", ["q e. H", t], "W |=n q")
    hm = rr(cq, "W |=n q", "q", "PAmn")
    c.add("pamnsrg", [hb, hp, ht, hz, ho, cl["tmdladdcl"], cl["tmdlmulcl"],
                      hs[0], hs[1], hm], "W e. SRing")
    thm("tmdlsrg", "The Henkin term model is a commutative semiring:  the "
        "axioms of PA minus are in ` H ` , hence true in it by ~ tmdlsent , "
        "and ~ pamnsrg applies.", "( ph -> W e. SRing )", P.steps,
        hyps=HALL)


p_sent()
p_srg()


def p_model():
    P = Pf()
    R0 = DEFR[1].split(" = ", 1)[1]
    L0 = DEFL[1].split(" = ", 1)[1]
    Q0 = DEFQ[1].split(" = ", 1)[1].replace(" L >. }", f" {L0} >. }}")
    W0 = f"( {Q0} /s {R0} )"
    eqs = [P.s("eqid", [], f"|- {x} = {x}") for x in (R0, L0, Q0, W0)]
    hy = [h for h, _ in HYPS] + eqs

    def sub(st):
        out = []
        for w in st.split():
            out.append({"R": R0, "L": L0, "Q": Q0, "W": W0}.get(w, w))
        return " ".join(out)
    c = K(P, "ph", parts=["ph"])
    srg = P.s("tmdlsrg", hy, "|- " + sub(LEM["tmdlsrg"]))
    c.facts[f"{W0} e. SRing"] = srg
    X = "( H i^i Sentn )"
    cq = c.sub(f"q e. {X}")
    cq.add("syl", [f"q e. {X}", P.s("elinel1", [], f"|- ( q e. {X} -> q e. "
                                     "H )")], "q e. H")
    cq.add("syl", [f"q e. {X}", P.s("elinel2", [], f"|- ( q e. {X} -> q e. "
                                     "Sentn )")], "q e. Sentn")
    st = sub(gr.inst("tmdlsent", {"A": "q"}))
    t = P.s("tmdlsent", hy, "|- " + st)
    bi = gr.split_top(st, "->")[1]
    cq.add("syl2anc", ["ph", "q e. Sentn", t], bi)
    cq.add("mpbird", ["q e. H", bi], f"{W0} |=n q")
    a = rr(cq, f"{W0} |=n q", "q", X)
    tree = ("br", W0, "|=n", "q")
    new, h = cong_eqv(P, "q", "p", tree)
    b = f"A. p e. {X} {gsn.R(new)}"
    cv = P.s("cbvralvw", [h], f"|- ( {a} <-> {b} )")
    c.add("sylib", [a, cv], b)
    tree = ("ral", "p", X, ("br", "w", "|=n", "p"))
    new, h = cong_eqv(P, "w", W0, tree)
    assert gsn.R(new) == b
    goal = f"E. w e. SRing {gsn.R(tree)}"
    r = P.s("rspcev", [h], f"|- ( ( {W0} e. SRing /\\ {b} ) -> {goal} )")
    c.add("syl2anc", [f"{W0} e. SRing", b, r], goal)
    thm("tmdlmodel", "Model existence from a Henkin set:  a deductively "
        "closed, consistent and complete set ` H ` of sentences with "
        "witnesses that contains PA minus has a model, the Henkin term "
        "model of closed terms modulo provable equality, by ~ tmdlsrg and "
        "~ tmdlsent .  This is the model-building half of the completeness "
        "theorem; the Foundation library for Lean proves completeness by "
        "proof search instead.", f"( ph -> {goal} )", P.steps)


p_model()

# The worker was stopped before the last theorem, tmdlmodel, was finished.
# It is left out here and proved in a later module.
ALL = [t for t in ALL if t["label"] != "tmdlmodel"]
