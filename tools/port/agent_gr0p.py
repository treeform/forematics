"""Equality reasoning for closed terms in theories containing the equality
axioms ` EQn ` , and facts about numerals in Cobham's theory ` R0n ` :
the sums and products of numerals, and the order of numerals.  The
equality axioms are instantiated at closed terms with ~ prvnqai , and the
substitutions are computed by a small evaluator over formula trees."""
import re

import agent_gtcl as G
from agent_glk import Pf, Ctx, parse, txt, weq, pclass, REQ, rr
from agent_glkd import prvbi, relex, rexat, negfin, mp
from agent_glkd import dvs as glkdvs

AUTHOR = "opus"

REQ.setdefault("<", "breq12d")
REQ.setdefault("|-n", "breq12d")

S0 = "( SForm ` 0 )"
F = f"( ~P {S0} i^i Fin )"
H0 = "( EQn C_ T /\\ T C_ ( SForm ` 0 ) )"

LEM = {
    "tsubstbvar": "( ( K e. NN0 /\\ U e. NN0 ) -> ( ( K TSubst U ) ` ( BVar ` K ) ) = U )",
    "tsubstbvarne": "( ( K e. NN0 /\\ U e. NN0 /\\ A e. NN0 ) -> ( A =/= K -> ( ( K TSubst U ) ` ( BVar ` A ) ) = ( BVar ` A ) ) )",
    "numntsubst": "( ( K e. NN0 /\\ U e. NN0 /\\ N e. NN0 ) -> ( ( K TSubst U ) ` ( Numn ` N ) ) = ( Numn ` N ) )",
    "tsubstpln": "( ( ( K e. NN0 /\\ U e. NN0 ) /\\ ( A e. NN0 /\\ B e. NN0 ) ) -> ( ( K TSubst U ) ` ( A +n B ) ) = ( ( ( K TSubst U ) ` A ) +n ( ( K TSubst U ) ` B ) ) )",
    "tsubstmun": "( ( ( K e. NN0 /\\ U e. NN0 ) /\\ ( A e. NN0 /\\ B e. NN0 ) ) -> ( ( K TSubst U ) ` ( A .n B ) ) = ( ( ( K TSubst U ) ` A ) .n ( ( K TSubst U ) ` B ) ) )",
    "stermoptsubstidg": "( ( A e. ( STerm ` N ) /\\ U e. NN0 /\\ K e. ( ZZ>= ` N ) ) -> ( ( K TSubst U ) ` A ) = A )",
    "stermoptsubstcl": "( ( A e. ( STerm ` N ) /\\ U e. ( STerm ` N ) /\\ K e. NN0 ) -> ( ( K TSubst U ) ` A ) e. ( STerm ` N ) )",
    "sformopsubstcl": "( ( A e. ( SForm ` N ) /\\ U e. ( STerm ` N ) /\\ K e. NN0 ) -> ( K ( FSubst ` A ) U ) e. ( SForm ` N ) )",
    "sformopsubstlw": "( ( A e. ( SForm ` ( K + 1 ) ) /\\ U e. ( STerm ` K ) ) -> ( K ( FSubst ` A ) U ) e. ( SForm ` K ) )",
    "sfnegopsubst": "( ( A e. ( SForm ` N ) /\\ U e. ( STerm ` N ) /\\ K e. NN0 ) -> ( K ( FSubst ` ( FNeg ` A ) ) U ) = ( FNeg ` ( K ( FSubst ` A ) U ) ) )",
    "fsubsteq": "( ( ( K e. NN0 /\\ U e. NN0 ) /\\ ( A e. NN0 /\\ B e. NN0 ) /\\ ( ( ( K TSubst U ) ` A ) e. NN0 /\\ ( ( K TSubst U ) ` B ) e. NN0 ) ) -> ( K ( FSubst ` ( A =n B ) ) U ) = ( ( ( K TSubst U ) ` A ) =n ( ( K TSubst U ) ` B ) ) )",
    "fsubstlt": "( ( ( K e. NN0 /\\ U e. NN0 ) /\\ ( A e. NN0 /\\ B e. NN0 ) /\\ ( ( ( K TSubst U ) ` A ) e. NN0 /\\ ( ( K TSubst U ) ` B ) e. NN0 ) ) -> ( K ( FSubst ` ( A <n B ) ) U ) = ( ( ( K TSubst U ) ` A ) <n ( ( K TSubst U ) ` B ) ) )",
    "fsubstor": "( ( ( K e. NN0 /\\ U e. NN0 ) /\\ ( A e. NN0 /\\ B e. NN0 ) /\\ ( ( K ( FSubst ` A ) U ) e. NN0 /\\ ( K ( FSubst ` B ) U ) e. NN0 ) ) -> ( K ( FSubst ` ( A \\/n B ) ) U ) = ( ( K ( FSubst ` A ) U ) \\/n ( K ( FSubst ` B ) U ) ) )",
    "fsubstan": "( ( ( K e. NN0 /\\ U e. NN0 ) /\\ ( A e. NN0 /\\ B e. NN0 ) /\\ ( ( K ( FSubst ` A ) U ) e. NN0 /\\ ( K ( FSubst ` B ) U ) e. NN0 ) ) -> ( K ( FSubst ` ( A /\\n B ) ) U ) = ( ( K ( FSubst ` A ) U ) /\\n ( K ( FSubst ` B ) U ) ) )",
    "fsubstal": "( ( ( K e. NN0 /\\ U e. NN0 ) /\\ A e. NN0 /\\ ( ( K + 1 ) ( FSubst ` A ) ( TBSh ` U ) ) e. NN0 ) -> ( K ( FSubst ` ( A.n ` A ) ) U ) = ( A.n ` ( ( K + 1 ) ( FSubst ` A ) ( TBSh ` U ) ) ) )",
    "lkndimval": "( ( A e. NN0 /\\ B e. NN0 ) -> ( A ->n B ) = ( ( FNeg ` A ) \\/n B ) )",
    "lkndimcln": "( ( A e. ( SForm ` N ) /\\ B e. ( SForm ` N ) ) -> ( A ->n B ) e. ( SForm ` N ) )",
    "lkndimcl": "( ( A e. ( SForm ` 0 ) /\\ B e. ( SForm ` 0 ) ) -> ( A ->n B ) e. ( SForm ` 0 ) )",
    "sfnegcl": "( A e. ( SForm ` N ) -> ( FNeg ` A ) e. ( SForm ` N ) )",
    "sfnegnn0": "( A e. ( SForm ` N ) -> ( FNeg ` A ) e. NN0 )",
    "sfnegneg": "( A e. ( SForm ` N ) -> ( FNeg ` ( FNeg ` A ) ) = A )",
    "sfnegdm": "( A e. ( SForm ` N ) -> N e. NN0 )",
    "stermdm": "( A e. ( STerm ` N ) -> N e. NN0 )",
    "stermelnn0": "( A e. ( STerm ` N ) -> A e. NN0 )",
    "sformss": "( SForm ` N ) C_ NN0",
    "stermmono": "( ( N e. NN0 /\\ M e. ( ZZ>= ` N ) ) -> ( STerm ` N ) C_ ( STerm ` M ) )",
    "elnn0uz": "( N e. NN0 <-> N e. ( ZZ>= ` 0 ) )",
    "stermbvar": "( ( N e. NN0 /\\ A e. NN0 ) -> ( ( BVar ` A ) e. ( STerm ` N ) <-> A < N ) )",
    "stermplncl": "( ( A e. ( STerm ` N ) /\\ B e. ( STerm ` N ) ) -> ( A +n B ) e. ( STerm ` N ) )",
    "stermmuncl": "( ( A e. ( STerm ` N ) /\\ B e. ( STerm ` N ) ) -> ( A .n B ) e. ( STerm ` N ) )",
    "sformeq": "( ( N e. NN0 /\\ A e. NN0 /\\ B e. NN0 ) -> ( ( A =n B ) e. ( SForm ` N ) <-> ( A e. ( STerm ` N ) /\\ B e. ( STerm ` N ) ) ) )",
    "sformlt": "( ( N e. NN0 /\\ A e. NN0 /\\ B e. NN0 ) -> ( ( A <n B ) e. ( SForm ` N ) <-> ( A e. ( STerm ` N ) /\\ B e. ( STerm ` N ) ) ) )",
    "sformnlt": "( ( N e. NN0 /\\ A e. NN0 /\\ B e. NN0 ) -> ( ( A -.<n B ) e. ( SForm ` N ) <-> ( A e. ( STerm ` N ) /\\ B e. ( STerm ` N ) ) ) )",
    "sformne": "( ( N e. NN0 /\\ A e. NN0 /\\ B e. NN0 ) -> ( ( A =/=n B ) e. ( SForm ` N ) <-> ( A e. ( STerm ` N ) /\\ B e. ( STerm ` N ) ) ) )",
    "sforman": "( ( N e. NN0 /\\ A e. NN0 /\\ B e. NN0 ) -> ( ( A /\\n B ) e. ( SForm ` N ) <-> ( A e. ( SForm ` N ) /\\ B e. ( SForm ` N ) ) ) )",
    "sformor": "( ( N e. NN0 /\\ A e. NN0 /\\ B e. NN0 ) -> ( ( A \\/n B ) e. ( SForm ` N ) <-> ( A e. ( SForm ` N ) /\\ B e. ( SForm ` N ) ) ) )",
    "sformaln": "( ( N e. NN0 /\\ A e. NN0 ) -> ( ( A.n ` A ) e. ( SForm ` N ) <-> A e. ( SForm ` ( N + 1 ) ) ) )",
    "numnsterm": "( ( N e. NN0 /\\ M e. NN0 ) -> ( Numn ` N ) e. ( STerm ` M ) )",
    "numnnn0": "( N e. NN0 -> ( Numn ` N ) e. NN0 )",
    "tcbvarcl": "( A e. NN0 -> ( BVar ` A ) e. NN0 )",
    "tcplncl": "( ( A e. NN0 /\\ B e. NN0 ) -> ( A +n B ) e. NN0 )",
    "tcmuncl": "( ( A e. NN0 /\\ B e. NN0 ) -> ( A .n B ) e. NN0 )",
    "fcalnn0": "( A e. NN0 -> ( A.n ` A ) e. NN0 )",
    "fceqnn0": "( ( A e. NN0 /\\ B e. NN0 ) -> ( A =n B ) e. NN0 )",
    "fcltnn0": "( ( A e. NN0 /\\ B e. NN0 ) -> ( A <n B ) e. NN0 )",
    "fcannn0": "( ( A e. NN0 /\\ B e. NN0 ) -> ( A /\\n B ) e. NN0 )",
    "fcornn0": "( ( A e. NN0 /\\ B e. NN0 ) -> ( A \\/n B ) e. NN0 )",
    "fcnltnn0": "( ( A e. NN0 /\\ B e. NN0 ) -> ( A -.<n B ) e. NN0 )",
    "fcnenn0": "( ( A e. NN0 /\\ B e. NN0 ) -> ( A =/=n B ) e. NN0 )",
    "prvnqai": "( ( A e. ( SForm ` 1 ) /\\ U e. ( STerm ` 0 ) /\\ T |-n ( A.n ` A ) ) -> T |-n ( 0 ( FSubst ` A ) U ) )",
    "prvnax": "( ( T C_ ( SForm ` 0 ) /\\ T e. V /\\ A e. T ) -> T |-n A )",
    "prvndmp": "( ( B e. ( SForm ` 0 ) /\\ T |-n A /\\ T |-n ( A ->n B ) ) -> T |-n B )",
    "prvndcon": "( ( B e. ( SForm ` 0 ) /\\ T |-n A /\\ T |-n ( FNeg ` A ) ) -> T |-n B )",
    "prvndax1": "( ( T e. V /\\ A e. ( SForm ` 0 ) /\\ B e. ( SForm ` 0 ) ) -> T |-n ( A ->n ( B ->n A ) ) )",
    "prvnddedr": "( A e. ( SForm ` 0 ) -> ( ( T u. { A } ) |-n B -> T |-n ( A ->n B ) ) )",
    "prvnss": "( ( T C_ U /\\ U e. V /\\ T |-n A ) -> U |-n A )",
    "prvnsf": "( T |-n A -> A e. ( SForm ` 0 ) )",
    "bornsform": "( N e. NN0 -> ( BOrn ` N ) e. ( SForm ` 1 ) )",
    "bornp1": "( N e. NN0 -> ( BOrn ` ( N + 1 ) ) = ( ( BOrn ` N ) \\/n ( ( BVar ` 0 ) =n ( Numn ` N ) ) ) )",
    "rznbor": "( N e. NN0 -> ( A.n ` ( ( ( ( BVar ` 0 ) <n ( Numn ` N ) ) ->n ( BOrn ` N ) ) /\\n ( ( BOrn ` N ) ->n ( ( BVar ` 0 ) <n ( Numn ` N ) ) ) ) ) e. R0n )",
    "rznadd": "( ( M e. NN0 /\\ N e. NN0 ) -> ( ( ( Numn ` M ) +n ( Numn ` N ) ) =n ( Numn ` ( M + N ) ) ) e. R0n )",
    "rznmul": "( ( M e. NN0 /\\ N e. NN0 ) -> ( ( ( Numn ` M ) .n ( Numn ` N ) ) =n ( Numn ` ( M x. N ) ) ) e. R0n )",
    "rznss": "R0n C_ ( SForm ` 0 )",
    "rznex": "R0n e. _V",
    "eqthnssrzn": "EQn C_ R0n",
    "eqthnrefl": "( A.n ` ( ( BVar ` 0 ) =n ( BVar ` 0 ) ) ) e. EQn",
    "eqthnsym": "( A.n ` ( A.n ` ( ( ( BVar ` 1 ) =n ( BVar ` 0 ) ) ->n ( ( BVar ` 0 ) =n ( BVar ` 1 ) ) ) ) ) e. EQn",
    "eqthntr": "( A.n ` ( A.n ` ( A.n ` ( ( ( BVar ` 2 ) =n ( BVar ` 1 ) ) ->n ( ( ( BVar ` 1 ) =n ( BVar ` 0 ) ) ->n ( ( BVar ` 2 ) =n ( BVar ` 0 ) ) ) ) ) ) ) e. EQn",
    "eqthnadd": "( A.n ` ( A.n ` ( A.n ` ( A.n ` ( ( ( BVar ` 3 ) =n ( BVar ` 2 ) ) ->n ( ( ( BVar ` 1 ) =n ( BVar ` 0 ) ) ->n ( ( ( BVar ` 3 ) +n ( BVar ` 1 ) ) =n ( ( BVar ` 2 ) +n ( BVar ` 0 ) ) ) ) ) ) ) ) ) e. EQn",
    "eqthnmul": "( A.n ` ( A.n ` ( A.n ` ( A.n ` ( ( ( BVar ` 3 ) =n ( BVar ` 2 ) ) ->n ( ( ( BVar ` 1 ) =n ( BVar ` 0 ) ) ->n ( ( ( BVar ` 3 ) .n ( BVar ` 1 ) ) =n ( ( BVar ` 2 ) .n ( BVar ` 0 ) ) ) ) ) ) ) ) ) e. EQn",
    "eqthnlt": "( A.n ` ( A.n ` ( A.n ` ( A.n ` ( ( ( BVar ` 3 ) =n ( BVar ` 2 ) ) ->n ( ( ( BVar ` 1 ) =n ( BVar ` 0 ) ) ->n ( ( ( BVar ` 3 ) <n ( BVar ` 1 ) ) ->n ( ( BVar ` 2 ) <n ( BVar ` 0 ) ) ) ) ) ) ) ) ) e. EQn",
    "nn0leltp1": "( ( M e. NN0 /\\ N e. NN0 ) -> ( M <_ N <-> M < ( N + 1 ) ) )",
    "leloe": "( ( A e. RR /\\ B e. RR ) -> ( A <_ B <-> ( A < B \\/ A = B ) ) )",
    "nn0re": "( A e. NN0 -> A e. RR )",
    "nn0nlt0": "( A e. NN0 -> -. A < 0 )",
    "ssexg": "( ( A C_ B /\\ B e. C ) -> A e. _V )",
    "unexg": "( ( A e. V /\\ B e. W ) -> ( A u. B ) e. _V )",
    "fvex": "( F ` A ) e. _V",
    "snex": "{ A } e. _V",
    "elun2": "( A e. B -> A e. ( C u. B ) )",
    "ssun1": "A C_ ( A u. B )",
    "peano2nn0": "( N e. NN0 -> ( N + 1 ) e. NN0 )",
    "lkndaninv2": "( ( S e. ( ~P ( SForm ` 0 ) i^i Fin ) /\\ A e. ( SForm ` 0 ) /\\ B e. ( SForm ` 0 ) ) -> ( ( S u. { ( A /\\n B ) } ) e. LKn -> ( S u. { B } ) e. LKn ) )",
}

LEM.update({
    "sformbot": "( N e. NN0 -> F.n e. ( SForm ` N ) )",
    "lkndorinv": "( ( S e. ( ~P ( SForm ` 0 ) i^i Fin ) /\\ A e. ( SForm ` 0 ) /\\ B e. ( SForm ` 0 ) ) -> ( ( S u. { ( A \\/n B ) } ) e. LKn -> ( S u. { A , B } ) e. LKn ) )",
    "lkndbot": "( S e. ( ~P ( SForm ` 0 ) i^i Fin ) -> ( ( S u. { F.n } ) e. LKn -> S e. LKn ) )",
    "lkndaninv1": "( ( S e. ( ~P ( SForm ` 0 ) i^i Fin ) /\\ A e. ( SForm ` 0 ) /\\ B e. ( SForm ` 0 ) ) -> ( ( S u. { ( A /\\n B ) } ) e. LKn -> ( S u. { A } ) e. LKn ) )",
    "snidg": "( A e. V -> A e. { A } )",
    "fsubstbot": "( ( K e. NN0 /\\ U e. NN0 ) -> ( K ( FSubst ` F.n ) U ) = F.n )",
    "prvntop": "( T e. V -> T |-n T.n )",
    "ltp1": "( A e. RR -> A < ( A + 1 ) )",
    "ltle": "( ( A e. RR /\\ B e. RR ) -> ( A < B -> A <_ B ) )",
    "lttri2": "( ( A e. RR /\\ B e. RR ) -> ( A =/= B <-> ( A < B \\/ B < A ) ) )",
    "lenlt": "( ( A e. RR /\\ B e. RR ) -> ( A <_ B <-> -. B < A ) )",
    "fnegeq": "( ( A e. NN0 /\\ B e. NN0 ) -> ( FNeg ` ( A =n B ) ) = ( A =/=n B ) )",
    "fneglt": "( ( A e. NN0 /\\ B e. NN0 ) -> ( FNeg ` ( A <n B ) ) = ( A -.<n B ) )",
})

# Closed facts proved by a single closed theorem.
CLOSED = {
    "R0n C_ ( SForm ` 0 )": "rznss",
    "R0n e. _V": "rznex",
    "EQn C_ R0n": "eqthnssrzn",
    "EQn C_ ( SForm ` 0 )": "eqthnss",
    "F.n e. NN0": "fcbotnn0",
}

ALL = []


def register(t):
    """Adds a theorem and its statement for later instantiation."""
    ALL.append(t)
    LEM[t["label"]] = t["concl"][3:]
    return t


def inst(label, m):
    """The statement of ` label ` with variables replaced by ` m ` ."""
    return " ".join(m.get(x, x) for x in LEM[label].split())


def split_top(s, op):
    """The parts of ` ( X op Y ... ) ` split at the top level, or None."""
    t = s.split()
    if not t or t[0] != "(" or t[-1] != ")":
        return None
    depth = 0
    cuts = []
    for i, x in enumerate(t):
        if x in ("(", "{"):
            depth += 1
        elif x in (")", "}"):
            depth -= 1
            if depth == 0 and i != len(t) - 1:
                return None
        elif x == op and depth == 1:
            cuts.append(i)
    if not cuts:
        return None
    parts = []
    prev = 1
    for c in cuts:
        parts.append(" ".join(t[prev:c]))
        prev = c + 1
    parts.append(" ".join(t[prev:-1]))
    return parts


def node(x):
    t = x.split()
    j, n = pclass(t, 0)
    assert j == len(t), x
    return n


def conj(parts):
    return parts[0] if len(parts) == 1 else \
        "( " + " /\\ ".join(parts) + " )"


def numlt(i, k):
    """The label of the closed fact ` i < k ` for digits."""
    if i == 0:
        return "0lt1" if k == 1 else f"{k}pos"
    return f"{i}lt{k}"


class K(Ctx):
    """A context with automatic proofs of membership side conditions."""

    def sub(self, extra):
        c = K(self.P, f"( {self.s} /\\ {extra} )", self)
        c.facts[extra] = self.P.s("simpr", [], f"|- ( {c.s} -> {extra} )")
        return c

    def has(self, rhs):
        try:
            self.get(rhs)
            return True
        except KeyError:
            return False

    def keys(self):
        c = self
        while c is not None:
            yield from c.facts
            c = c.parent

    def find(self, prefix):
        for k in self.keys():
            if k.startswith(prefix):
                return k
        return None

    def splitall(self, rhs):
        """Records every conjunct of a known nested conjunction."""
        for op, refs in (("/\\", None),):
            ps = split_top(rhs, op)
            if not ps:
                return
            if len(ps) == 2:
                refs = ["simpld", "simprd"]
            else:
                refs = ["simp1d", "simp2d", "simp3d"]
            for r, p in zip(refs, ps):
                if not self.has(p):
                    self.add(r, [rhs], p)
                self.splitall(p)

    def need(self, rhs):
        """Proves ` rhs ` in this context, if it is not known yet."""
        if self.has(rhs):
            return rhs
        ps = split_top(rhs, "/\\")
        if ps and len(ps) in (2, 3):
            for p in ps:
                self.need(p)
            self.add("jca" if len(ps) == 2 else "3jca", ps, rhs)
            return rhs
        self.auto(rhs)
        return rhs

    def th(self, label, **m):
        """Applies ` label ` instantiated by ` m ` ; returns the result."""
        st = inst(label, m)
        ps = split_top(st, "->")
        if ps and len(ps) == 2:
            ant, con = ps
            self.need(ant)
            s = self.P.s(label, [], "|- " + st)
            self.add("syl", [ant, s], con)
            return con
        self.cl(label, st)
        return st

    def auto(self, rhs):
        t = rhs.split()
        m = re.fullmatch(r"(\d+) e\. NN0", rhs)
        if m:
            self.cl(f"{m.group(1)}nn0", rhs)
            return
        if rhs in CLOSED:
            self.cl(CLOSED[rhs], rhs)
            return
        m = re.fullmatch(r"(\d+) < (\d+)", rhs)
        if m:
            self.cl(numlt(int(m.group(1)), int(m.group(2))), rhs)
            return
        m = re.fullmatch(r"(\d+) =/= (\d+)", rhs)
        if m:
            a, b = int(m.group(1)), int(m.group(2))
            lo, hi = min(a, b), max(a, b)
            l = self.P.s(numlt(lo, hi), [], f"|- {lo} < {hi}")
            r = self.P.s(f"{lo}re", [], f"|- {lo} e. RR")
            n = self.P.s("ltneii", [r, l], f"|- {lo} =/= {hi}")
            if a > b:
                n = self.P.s("necomi", [n], f"|- {rhs}")
            self.add("a1i", [n], rhs)
            return
        if t[-2:] == ["e.", "_V"]:
            x = " ".join(t[:-2])
            if t[0] == "{":
                self.cl("snex", rhs)
                return
            n = node(x)
            if n[0] == "bin" and n[2] == "`":
                self.cl("fvex", rhs)
                return
        if t[-2:] == ["e.", "RR"]:
            x = " ".join(t[:-2])
            self.th("nn0re", A=x)
            return
        if t[-2:] == ["e.", "NN0"]:
            self.nn0(" ".join(t[:-2]))
            return
        if t[-6:-3] == ["e.", "(", "STerm"] and t[-1] == ")":
            self.sterm(" ".join(t[:-6]), t[-2])
            return
        if t[-6:-3] == ["e.", "(", "SForm"] and t[-1] == ")":
            self.sform(" ".join(t[:-6]), t[-2])
            return
        raise KeyError(f"{self.s} -> {rhs}")

    def nn0(self, x):
        rhs = f"{x} e. NN0"
        k = self.find(f"{x} e. ( STerm ` ")
        if k:
            lvl = k.split()[-2]
            self.th("stermelnn0", A=x, N=lvl)
            return
        k = self.find(f"{x} e. ( SForm ` ")
        if k:
            lvl = k.split()[-2]
            if not self.has(f"( SForm ` {lvl} ) C_ NN0"):
                self.cl("sformss", f"( SForm ` {lvl} ) C_ NN0")
            self.add("sseldd", [f"( SForm ` {lvl} ) C_ NN0", k], rhs)
            return
        n = node(x)
        if n[0] == "bin" and n[2] == "`":
            f, a = txt(n[3]), txt(n[4])
            lab = {"BVar": ("tcbvarcl", "A"), "Numn": ("numnnn0", "N"),
                   "A.n": ("fcalnn0", "A")}.get(f)
            if lab:
                self.th(lab[0], **{lab[1]: a})
                return
        if n[0] == "ov":
            a, o, b = txt(n[2]), txt(n[3]), txt(n[4])
            if o == "->n":
                self.sform(x, self.find(f"{a} e. ( SForm ` ").split()[-2])
                self.nn0(x)
                return
            lab = {"+n": "tcplncl", ".n": "tcmuncl", "=n": "fceqnn0",
                   "<n": "fcltnn0", "/\\n": "fcannn0", "\\/n": "fcornn0",
                   "-.<n": "fcnltnn0", "=/=n": "fcnenn0"}.get(o)
            if lab:
                self.th(lab, A=a, B=b)
                return
            if o.startswith("( FSubst `") and re.fullmatch(r"\d+", a):
                self.sform(x, a)
                self.nn0(x)
                return
        raise KeyError(f"{self.s} -> {rhs}")

    def sterm(self, x, L):
        rhs = f"{x} e. ( STerm ` {L} )"
        n = node(x)
        if n[0] == "bin" and n[2] == "`":
            f, a = txt(n[3]), txt(n[4])
            if f == "BVar":
                bi = self.th("stermbvar", N=L, A=a)
                self.need(f"{a} < {L}")
                self.add("mpbird", [f"{a} < {L}", bi], rhs)
                return
            if f == "Numn":
                self.th("numnsterm", N=a, M=L)
                return
        if n[0] == "ov":
            a, o, b = txt(n[2]), txt(n[3]), txt(n[4])
            lab = {"+n": "stermplncl", ".n": "stermmuncl"}.get(o)
            if lab:
                self.th(lab, A=a, B=b, N=L)
                return
        if L != "0" and self.has(f"{x} e. ( STerm ` 0 )"):
            self.th("eqthnpstm", A=x, N=L)
            return
        raise KeyError(f"{self.s} -> {rhs}")

    def sform(self, x, L):
        rhs = f"{x} e. ( SForm ` {L} )"
        if x == "F.n":
            self.th("sformbot", N=L)
            return
        n = node(x)
        if n[0] == "ov":
            a, o, b = txt(n[2]), txt(n[3]), txt(n[4])
            lab = {"=n": "eqthnpsfeq", "<n": "eqthnpsflt",
                   "->n": "lkndimcln"}.get(o)
            if lab:
                self.th(lab, A=a, B=b, N=L)
                return
            lab = {"/\\n": "sforman", "\\/n": "sformor"}.get(o)
            if lab:
                both = f"( {a} e. ( SForm ` {L} ) /\\ {b} e. ( SForm ` {L} ) )"
                self.need(both)
                bi = self.th(lab, N=L, A=a, B=b)
                self.add("mpbird", [both, bi], rhs)
                return
            if o.startswith("( FSubst `") and a == L:
                y = o.split(" ", 3)[3][:-2]
                up(self, y, int(L))
                self.th("sformopsubstlw", A=y, U=b, K=L)
                return
        if n[0] == "bin" and n[2] == "`" and txt(n[3]) == "BOrn" \
                and L == "1":
            self.th("bornsform", N=txt(n[4]))
            return
        raise KeyError(f"{self.s} -> {rhs}")


def up(c, x, lev):
    """Proves ` x e. ( SForm ` ( lev + 1 ) ) ` from the numeral level."""
    rhs = f"{x} e. ( SForm ` ( {lev} + 1 ) )"
    if c.has(rhs):
        return rhs
    c.need(f"{x} e. ( SForm ` {lev + 1} )")
    e = f"( {lev} + 1 ) = {lev + 1}"
    if not c.has(e):
        c.cl(f"{lev}p1e{lev + 1}", e)
    f = f"( SForm ` ( {lev} + 1 ) ) = ( SForm ` {lev + 1} )"
    c.add("fveq2d", [e], f)
    c.add("eleqtrrd", [f"{x} e. ( SForm ` {lev + 1} )", f], rhs)
    return rhs


def eq(a, b):
    return f"{a} = {b}"


def chain(c, *facts):
    """Chains equality facts ` a = b ` , ` b = c ` ... with ~ eqtrd ."""
    cur = facts[0]
    for f in facts[1:]:
        a = split_eq(cur)[0]
        b = split_eq(f)[1]
        new = eq(a, b)
        c.add("eqtrd", [cur, f], new)
        cur = new
    return cur


def split_eq(s):
    """Splits ` A = B ` at the top level."""
    t = s.split()
    depth = 0
    for i, x in enumerate(t):
        if x in ("(", "{"):
            depth += 1
        elif x in (")", "}"):
            depth -= 1
        elif x == "=" and depth == 0:
            return " ".join(t[:i]), " ".join(t[i + 1:])
    raise ValueError(s)


def ts(c, k, u, x):
    """Proves ` ( ( k TSubst u ) ` x ) = x' ` ; returns ( x' , fact )."""
    lhs = f"( ( {k} TSubst {u} ) ` {x} )"
    n = node(x)
    if n[0] == "bin" and n[2] == "`":
        f, a = txt(n[3]), txt(n[4])
        if f == "BVar":
            if a == k:
                return u, c.th("tsubstbvar", K=k, U=u)
            imp = c.th("tsubstbvarne", K=k, U=u, A=a)
            c.need(f"{a} =/= {k}")
            r = eq(lhs, x)
            c.add("mpd", [f"{a} =/= {k}", imp], r)
            return x, r
        if f == "Numn":
            return x, c.th("numntsubst", K=k, U=u, N=a)
    if n[0] == "ov":
        a, o, b = txt(n[2]), txt(n[3]), txt(n[4])
        lab = {"+n": "tsubstpln", ".n": "tsubstmun"}[o]
        r = c.th(lab, K=k, U=u, A=a, B=b)
        a2, ea = ts(c, k, u, a)
        b2, eb = ts(c, k, u, b)
        new = f"( {a2} {o} {b2} )"
        mid = split_eq(r)[1]
        e2 = eq(mid, new)
        c.add("oveq12d", [ea, eb], e2)
        return new, chain(c, r, e2)
    return x, c.th("eqthnptsb", A=x, U=u, K=k)


def fs(c, k, u, x, L):
    """Proves ` ( k ( FSubst ` x ) u ) = x' ` using formulas of level ` L ` ;
    returns ( x' , fact )."""
    lhs = f"( {k} ( FSubst ` {x} ) {u} )"
    n = node(x)
    if n[0] == "ov" and txt(n[3]) in ("=n", "<n", "->n"):
        a, o, b = txt(n[2]), txt(n[3]), txt(n[4])
        lab = {"=n": "eqthnpsbeq", "<n": "eqthnpsblt",
               "->n": "eqthnpsbim"}[o]
        r = c.th(lab, A=a, B=b, U=u, K=k, N=L)
        if o == "->n":
            a2, ea = fs(c, k, u, a, L)
            b2, eb = fs(c, k, u, b, L)
        else:
            a2, ea = ts(c, k, u, a)
            b2, eb = ts(c, k, u, b)
        new = f"( {a2} {o} {b2} )"
        mid = split_eq(r)[1]
        e2 = eq(mid, new)
        c.add("oveq12d", [ea, eb], e2)
        return new, chain(c, r, e2)
    r = eq(lhs, lhs)
    c.add("eqidd", [], r)
    return lhs, r


def thm(label, text, concl, steps, dv=()):
    return register(dict(label=label, lean=None, module=None, text=text,
                         hyps=[], concl=concl, steps=steps,
                         dvlines=list(dv)))


def start(parts, P=None):
    """A proof with the antecedent made of ` parts ` , split fully."""
    P = P or Pf()
    H = conj(parts)
    c = K(P, H, parts=parts)
    for p in parts:
        c.splitall(p)
    return P, H, c


def finish(P, H, goal):
    """The conclusion ` ( H -> goal ) ` as a statement."""
    return f"|- ( {H} -> {goal} )"


# Closed terms.


def tbsh0():
    """` TBSh ` fixes closed terms, by induction with ~ stermind ."""
    for k in ("nn0nlt0",):
        G.LEM[k] = LEM[k]
    S = G.Steps()
    ph = "A e. ( STerm ` 0 )"
    base = G.Ctx(S, ph)
    base.add("as", "id", "", ph)
    base.put("n", "0 e. NN0", S.a1(ph, "0nn0", "0 e. NN0"))
    P = ("eq", ("fv", "TBSh", "t"), "t")

    def bv(c):
        n = G.ap(c, "nn0nlt0", ["a0"], A="a")
        return S.add("pm2.21dd", f"{c.get('lt')} {n}",
                     f"( {c.s} -> ( TBSh ` ( BVar ` a ) ) = ( BVar ` a ) )")

    def fv(c):
        return G.ap(c, "tbshfvar", ["a0"], A="a")

    def const(k):
        def f(c):
            return G.ap(c, f"tbsh{k}", [])
        return f

    def op(k, o):
        def f(c):
            e = G.ap(c, f"tbsh{k}", ["a0", "b0"], A="a", B="b")
            e2 = S.add("oveq12d", f"{c.get('pa')} {c.get('pb')}",
                       f"( {c.s} -> ( ( TBSh ` a ) {o} ( TBSh ` b ) ) = "
                       f"( a {o} b ) )")
            return S.add("eqtrd", f"{e} {e2}")
        return f

    cases = dict(bv=bv, fv=fv, zero=const("zero"), one=const("one"),
                 pln=op("pln", "+n"), mun=op("mun", ".n"))
    G.induct(S, base, "0", P, cases, "A", base.get("as"))
    bound = G.BV
    dv = [f"$d {' '.join(bound)} $.", f"$d {' '.join(bound)} A $."]
    return thm(
        "eqthnptbsh",
        "The shift ` TBSh ` of bound variables fixes a closed term, that "
        "is a semiterm without bound variables.  Proved by structural "
        "induction with ~ stermind .",
        f"|- ( {ph} -> ( TBSh ` A ) = A )", S.steps, dv)


def stm():
    P, H, c = start(["A e. ( STerm ` 0 )", "N e. NN0"])
    bi = c.th("elnn0uz", N="N")
    c.add("mpbid", ["N e. NN0", bi], "N e. ( ZZ>= ` 0 )")
    ss = c.th("stermmono", N="0", M="N")
    goal = "A e. ( STerm ` N )"
    c.add("sseldd", [ss, "A e. ( STerm ` 0 )"], goal)
    return thm(
        "eqthnpstm",
        "A closed term is a semiterm of every level, by ~ stermmono .",
        finish(P, H, goal), P.steps)


def tsb():
    P, H, c = start(["A e. ( STerm ` 0 )", "U e. NN0", "K e. NN0"])
    bi = c.th("elnn0uz", N="K")
    c.add("mpbid", ["K e. NN0", bi], "K e. ( ZZ>= ` 0 )")
    goal = c.th("stermoptsubstidg", A="A", U="U", K="K", N="0")
    return thm(
        "eqthnptsb",
        "A substitution for a bound variable leaves a closed term "
        "unchanged, by ~ stermoptsubstidg .",
        finish(P, H, goal), P.steps)


def sfat(label, op, lab):
    P, H, c = start(["A e. ( STerm ` N )", "B e. ( STerm ` N )"])
    c.th("stermdm", A="A", N="N")
    bi = c.th(lab, N="N", A="A", B="B")
    both = "( A e. ( STerm ` N ) /\\ B e. ( STerm ` N ) )"
    c.need(both)
    goal = f"( A {op} B ) e. ( SForm ` N )"
    c.add("mpbird", [both, bi], goal)
    return thm(
        label,
        f"The atomic formula ` ( A {op} B ) ` of two semiterms of level "
        f"` N ` is a semiformula of level ` N ` , by ~ {lab} .",
        finish(P, H, goal), P.steps)


def sbat(label, op, lab):
    parts = ["( A e. ( STerm ` N ) /\\ B e. ( STerm ` N ) )",
             "( U e. ( STerm ` N ) /\\ K e. NN0 )"]
    P, H, c = start(parts)
    for x in ("A", "B"):
        c.th("stermoptsubstcl", A=x, U="U", K="K", N="N")
    goal = c.th(lab, K="K", U="U", A="A", B="B")
    return thm(
        label,
        f"Substitution in the atomic formula ` ( A {op} B ) ` of two "
        "semiterms substitutes in both terms, by ~ " + lab + " .",
        finish(P, H, goal), P.steps)


def sbim():
    parts = ["( A e. ( SForm ` N ) /\\ B e. ( SForm ` N ) )",
             "( U e. ( STerm ` N ) /\\ K e. NN0 )"]
    P, H, c = start(parts)
    fa = "( K ( FSubst ` A ) U )"
    fb = "( K ( FSubst ` B ) U )"
    na = "( FNeg ` A )"
    c.th("sformopsubstcl", A="A", U="U", K="K", N="N")
    c.th("sformopsubstcl", A="B", U="U", K="K", N="N")
    c.th("sfnegnn0", A="A", N="N")
    n1 = c.th("sfnegnn0", A=fa, N="N")
    e3 = c.th("sfnegopsubst", A="A", U="U", K="K", N="N")
    c.add("eqeltrd", [e3, n1], f"( K ( FSubst ` {na} ) U ) e. NN0")
    e1 = c.th("lkndimval", A="A", B="B")
    f1 = eq("( FSubst ` ( A ->n B ) )", f"( FSubst ` ( {na} \\/n B ) )")
    c.add("fveq2d", [e1], f1)
    f2 = eq("( K ( FSubst ` ( A ->n B ) ) U )",
            f"( K ( FSubst ` ( {na} \\/n B ) ) U )")
    c.add("oveqd", [f1], f2)
    e2 = c.th("fsubstor", K="K", U="U", A=na, B="B")
    f3 = eq(f"( ( K ( FSubst ` {na} ) U ) \\/n {fb} )",
            f"( ( FNeg ` {fa} ) \\/n {fb} )")
    c.add("oveq1d", [e3], f3)
    e5 = c.th("lkndimval", A=fa, B=fb)
    f5 = eq(split_eq(e5)[1], split_eq(e5)[0])
    c.add("eqcomd", [e5], f5)
    goal = chain(c, f2, e2, f3, f5)
    return thm(
        "eqthnpsbim",
        "Substitution in an implication ` ( A ->n B ) ` of semiformulas "
        "substitutes in both formulas, by ~ sfnegopsubst and ~ fsubstor .",
        finish(P, H, goal), P.steps)


def sbal():
    parts = ["A e. ( SForm ` N )", "U e. ( STerm ` 0 )", "K e. NN0"]
    P, H, c = start(parts)
    c.th("sfnegdm", A="A", N="N")
    c.th("eqthnpstm", A="U", N="N")
    c.th("peano2nn0", N="K")
    f = "( ( K + 1 ) ( FSubst ` A ) U )"
    fb = "( ( K + 1 ) ( FSubst ` A ) ( TBSh ` U ) )"
    c.th("sformopsubstcl", A="A", U="U", K="( K + 1 )", N="N")
    c.need(f"{f} e. NN0")
    tb = c.th("eqthnptbsh", A="U")
    e1 = eq(fb, f)
    c.add("oveq2d", [tb], e1)
    c.add("eqeltrd", [e1, f"{f} e. NN0"], f"{fb} e. NN0")
    e2 = c.th("fsubstal", K="K", U="U", A="A")
    e3 = eq(f"( A.n ` {fb} )", f"( A.n ` {f} )")
    c.add("fveq2d", [e1], e3)
    goal = chain(c, e2, e3)
    return thm(
        "eqthnpsbal",
        "Substitution of a closed term under a universal quantifier: the "
        "index is raised by one and the term stays the same, since "
        "` TBSh ` fixes it by ~ eqthnptbsh .",
        finish(P, H, goal), P.steps)


def al(x, j):
    for _ in range(j):
        x = f"( A.n ` {x} )"
    return x


def ai(k):
    """Instantiation of the outermost of ` k ` universal quantifiers."""
    parts = [f"A e. ( SForm ` {k} )", "U e. ( STerm ` 0 )",
             f"T |-n {al('A', k)}"]
    P, H, c = start(parts)
    for j in range(1, k):
        x = al("A", j - 1)
        lev = k - j
        up(c, x, lev)
        bi = c.th("sformaln", N=str(lev), A=x)
        c.add("mpbird", [f"{x} e. ( SForm ` ( {lev} + 1 ) )", bi],
              f"( A.n ` {x} ) e. ( SForm ` {lev} )")
    prv = c.th("prvnqai", A=al("A", k - 1), U="U", T="T")
    # Push the substitution through the inner quantifiers.
    eqs = {}
    for j in range(k - 2, -1, -1):
        y = al("A", k - 2 - j)
        r = c.th("eqthnpsbal", A=y, U="U", K=str(j), N=str(j + 2))
        e = f"( {j} + 1 ) = {j + 1}"
        if not c.has(e):
            c.cl(f"{j}p1e{j + 1}", e)
        a1 = f"( ( {j} + 1 ) ( FSubst ` {y} ) U )"
        b1 = f"( {j + 1} ( FSubst ` {y} ) U )"
        c.add("oveq1d", [e], eq(a1, b1))
        e2 = eq(f"( A.n ` {a1} )", f"( A.n ` {b1} )")
        c.add("fveq2d", [eq(a1, b1)], e2)
        ej = chain(c, r, e2)
        if j + 1 <= k - 2:
            inner = eqs[j + 1]
            lhs, rhs = split_eq(inner)
            e3 = eq(f"( A.n ` {lhs} )", f"( A.n ` {rhs} )")
            c.add("fveq2d", [inner], e3)
            ej = chain(c, ej, e3)
        eqs[j] = ej
    final = split_eq(eqs[0])[1]
    goal = f"T |-n {final}"
    c.add("breqtrd", [prv, eqs[0]], goal)
    return thm(
        f"eqthnpai{k}",
        f"Instantiation of the outermost of {k} universal quantifiers at "
        "a closed term ` U ` , with the substitution pushed through the "
        "remaining quantifiers by ~ eqthnpsbal .",
        finish(P, H, goal), P.steps)


def theory(c):
    """Facts ` T e. _V ` from ` T C_ ( SForm `` 0 ) ` ."""
    c.th("ssexg", A="T", B=S0, C="_V")


def instance(label, ax, k, terms, parts, text):
    """Instantiates the equality axiom ` ax ` at the closed ` terms ` ."""
    P, H, c = start(parts)
    theory(c)
    axs = LEM[ax].split(" e. EQn")[0]
    c.cl(ax, f"{axs} e. EQn")
    c.add("sseldd", ["EQn C_ T", f"{axs} e. EQn"], f"{axs} e. T")
    c.th("prvnax", T="T", V="_V", A=axs)
    body = axs
    for _ in range(k):
        body = " ".join(body.split()[3:-1])
    x = body
    for idx, u in enumerate(terms):
        kk = k - idx
        if idx > 0:
            c.need(f"{x} e. ( SForm ` {kk} )")
        if kk >= 2:
            c.th(f"eqthnpai{kk}", A=x, U=u, T="T")
        else:
            c.th("prvnqai", A=x, U=u, T="T")
        x = f"( {kk - 1} ( FSubst ` {x} ) {u} )"
    # Evaluate the nested substitutions from the inside.
    prev, prevv, pe = body, body, None
    for idx, u in enumerate(terms):
        kd = str(k - 1 - idx)
        cur = f"( {kd} ( FSubst ` {prev} ) {u} )"
        facts = []
        if pe is not None:
            f1 = eq(f"( FSubst ` {prev} )", f"( FSubst ` {prevv} )")
            c.add("fveq2d", [pe], f1)
            f2 = eq(cur, f"( {kd} ( FSubst ` {prevv} ) {u} )")
            c.add("oveqd", [f1], f2)
            facts.append(f2)
        v, f3 = fs(c, kd, u, prevv, str(k))
        facts.append(f3)
        pe = chain(c, *facts)
        prev, prevv = cur, v
    goal = f"T |-n {prevv}"
    c.add("breqtrd", [f"T |-n {prev}", pe], goal)
    return thm(label, text, finish(P, H, goal), P.steps)


def st0(x):
    return f"{x} e. ( STerm ` 0 )"


def ornim():
    P, H, c = start([f"A e. {S0}", f"B e. {S0}"])
    na = "( FNeg ` A )"
    c.th("sfnegnn0", A="A", N="0")
    e1 = c.th("lkndimval", A=na, B="B")
    e2 = c.th("sfnegneg", A="A", N="0")
    f = eq(f"( ( FNeg ` {na} ) \\/n B )", "( A \\/n B )")
    c.add("oveq1d", [e2], f)
    goal = chain(c, e1, f)
    return thm(
        "eqthnpornim",
        "A disjunction of sentences is the implication from the negation "
        "of its first part, by ~ lkndimval and ~ sfnegneg .",
        finish(P, H, goal), P.steps)


def or1():
    P, H, c = start(["T C_ ( SForm ` 0 )", f"B e. {S0}", "T |-n A"])
    na = "( FNeg ` A )"
    tp = f"( T u. {{ {na} }} )"
    c.th("prvnsf", T="T", A="A")
    c.th("sfnegcl", A="A", N="0")
    theory(c)
    c.th("unexg", A="T", B=f"{{ {na} }}", V="_V", W="_V")
    c.add("snssd", [f"{na} e. {S0}"], f"{{ {na} }} C_ {S0}")
    c.add("unssd", ["T C_ ( SForm ` 0 )", f"{{ {na} }} C_ {S0}"],
          f"{tp} C_ {S0}")
    c.cl("ssun1", f"T C_ {tp}")
    c.th("prvnss", T="T", U=tp, V="_V", A="A")
    fv = P.s("fvex", [], f"|- {na} e. _V")
    c.cl("snid", f"{na} e. {{ {na} }}", hyps=[fv])
    c.th("elun2", A=na, B=f"{{ {na} }}", C="T")
    c.th("prvnax", T=tp, V="_V", A=na)
    c.th("prvndcon", B="B", T=tp, A="A")
    imp = c.th("prvnddedr", A=na, T="T", B="B")
    g1 = f"T |-n ( {na} ->n B )"
    c.add("mpd", [f"{tp} |-n B", imp], g1)
    e = c.th("eqthnpornim", A="A", B="B")
    goal = "T |-n ( A \\/n B )"
    c.add("breqtrd", [g1, e], goal)
    return thm(
        "eqthnpor1",
        "Introduction of a disjunction on the left:  if ` A ` is provable, "
        "so is ` ( A \\/n B ) ` .  The negation of ` A ` added to ` T ` "
        "gives a contradiction, by ~ prvndcon , and the deduction theorem "
        "~ prvnddedr gives the disjunction.",
        finish(P, H, goal), P.steps)


def or2():
    P, H, c = start(["T e. V", f"A e. {S0}", "T |-n B"])
    na = "( FNeg ` A )"
    c.th("prvnsf", T="T", A="B")
    c.th("sfnegcl", A="A", N="0")
    c.th("prvndax1", T="T", V="V", A="B", B=na)
    x = f"( {na} ->n B )"
    c.th("lkndimcl", A=na, B="B")
    c.th("prvndmp", B=x, T="T", A="B")
    e = c.th("eqthnpornim", A="A", B="B")
    goal = "T |-n ( A \\/n B )"
    c.add("breqtrd", [f"T |-n {x}", e], goal)
    return thm(
        "eqthnpor2",
        "Introduction of a disjunction on the right:  if ` B ` is "
        "provable, so is ` ( A \\/n B ) ` , by the axiom ~ prvndax1 and "
        "modus ponens ~ prvndmp .",
        finish(P, H, goal), P.steps)


def lkone(label, text, parts, prem, goal, inner):
    """From ` T |-n prem ` , ` T |-n goal ` , where ` inner ` proves the
    sequent ` ( ( FNeg " q ) u. { goal } ) e. LKn ` from the one for
    ` prem ` ."""
    P, H, c = start(parts)
    relex(P, c, "T", prem)
    bi1, b0 = prvbi(c, "T", prem)
    c.add("mpbid", [f"T |-n {prem}", bi1], b0)
    b1 = " ".join("q" if w == "s" else w for w in b0.split())
    _, e = weq(P, "s = q", parse(b0)[4], "s", "q")
    cb = P.s("cbvrexvw", [e], f"|- ( {b0} <-> {b1} )")
    c.add("sylib", [b0, cb], b1)
    dom = "( ~P T i^i Fin )"
    q1 = txt(parse(b1)[4])
    c1 = c.sub(f"q e. {dom}").sub(q1)
    c1.unfpw("q", "T")
    ns = negfin(c1, "q", prem)
    inner(c1, ns, q1)
    body = rexat(c1, "T", goal, "q")
    c1.add("elexd", [f"{goal} e. {S0}"], f"{goal} e. _V")
    bi, _ = prvbi(c1, "T", goal)
    g = f"T |-n {goal}"
    c1.add("mpbird", [body, bi], g)
    P.s("r19.29a", [c1.get(g), c.get(b1)], f"|- ( {H} -> {g} )")
    t = dict(label=label, lean=None, module=None, text=text, hyps=[],
             concl=finish(P, H, g), steps=P.steps)
    t["dvlines"] = glkdvs(t)
    return register(t)


def anx(label, lem, keep, text):
    ab = "( A /\\n B )"

    def inner(c1, ns, q1):
        mp(c1, lem, [f"{ns} e. {F}", f"A e. {S0}", f"B e. {S0}"],
           [q1], f"( {ns} u. {{ {keep} }} ) e. LKn")
    return lkone(label, text, [f"A e. {S0}", f"B e. {S0}", f"T |-n {ab}"],
                 ab, keep, inner)


def an2():
    return anx("eqthnpan2", "lkndaninv2", "B",
               "Elimination of a conjunction:  if ` ( A /\\n B ) ` is "
               "provable, so is ` B ` .  The derivable sequent of the proof "
               "is inverted by ~ lkndaninv2 .")


def an1():
    return anx("eqthnpan1", "lkndaninv1", "A",
               "Elimination of a conjunction:  if ` ( A /\\n B ) ` is "
               "provable, so is ` A ` .  The derivable sequent of the proof "
               "is inverted by ~ lkndaninv1 .")


def orbot():
    ab = "( A \\/n F.n )"

    def inner(c1, ns, q1):
        c1.need(f"F.n e. {S0}")
        pr = f"( {ns} u. {{ A , F.n }} ) e. LKn"
        mp(c1, "lkndorinv", [f"{ns} e. {F}", f"A e. {S0}", f"F.n e. {S0}"],
           [q1], pr)
        s1 = f"( {ns} u. {{ A }} )"
        big = f"( {ns} u. ( {{ A }} u. {{ F.n }} ) )"
        e1 = eq(f"( {s1} u. {{ F.n }} )", big)
        c1.cl("unass", e1)
        e2 = "{ A , F.n } = ( { A } u. { F.n } )"
        c1.cl("df-pr", e2)
        e3 = eq(f"( {ns} u. {{ A , F.n }} )", big)
        c1.add("uneq2d", [e2], e3)
        e4 = eq(f"( {s1} u. {{ F.n }} )", f"( {ns} u. {{ A , F.n }} )")
        c1.add("eqtr4d", [e1, e3], e4)
        c1.add("eqeltrd", [e4, pr], f"( {s1} u. {{ F.n }} ) e. LKn")
        c1.add("snssd", [f"A e. {S0}"], f"{{ A }} C_ {S0}")
        c1.add("unssd", [f"{ns} C_ {S0}", f"{{ A }} C_ {S0}"], f"{s1} C_ {S0}")
        c1.cl("snfi", "{ A } e. Fin")
        c1.app("unfi", [f"{ns} e. Fin", "{ A } e. Fin"], f"{s1} e. Fin")
        c1.fpw(s1, S0)
        mp(c1, "lkndbot", [f"{s1} e. {F}"], [f"( {s1} u. {{ F.n }} ) e. LKn"],
           f"{s1} e. LKn")
    return lkone("eqthnporbot",
                 "A false disjunct can be dropped:  if ` ( A \\/n F.n ) ` "
                 "is provable, so is ` A ` , by ~ lkndorinv and ~ lkndbot .",
                 [f"A e. {S0}", f"T |-n {ab}"], ab, "A", inner)


def ext(c, T, X):
    """The theory ` ( T u. { X } ) ` with its basic facts."""
    tp = f"( {T} u. {{ {X} }} )"
    c.need(f"{X} e. {S0}")
    c.need(f"{T} e. _V")
    c.th("unexg", A=T, B=f"{{ {X} }}", V="_V", W="_V")
    c.add("snssd", [f"{X} e. {S0}"], f"{{ {X} }} C_ {S0}")
    c.need(f"{T} C_ {S0}")
    c.add("unssd", [f"{T} C_ {S0}", f"{{ {X} }} C_ {S0}"], f"{tp} C_ {S0}")
    c.cl("ssun1", f"{T} C_ {tp}")
    c.th("snidg", A=X, V=S0)
    c.th("elun2", A=X, B=f"{{ {X} }}", C=T)
    c.th("prvnax", T=tp, V="_V", A=X)
    return tp


def lift(c, T, tp, A):
    return c.th("prvnss", T=T, U=tp, V="_V", A=A)


def raa():
    P, H, c = start([f"A e. {S0}", "( T u. { A } ) |-n F.n"])
    imp = c.th("prvnddedr", A="A", T="T", B="F.n")
    g = "T |-n ( A ->n F.n )"
    c.add("mpd", ["( T u. { A } ) |-n F.n", imp], g)
    e = c.th("lkndimval", A="A", B="F.n")
    g2 = "T |-n ( ( FNeg ` A ) \\/n F.n )"
    c.add("breqtrd", [g, e], g2)
    c.th("sfnegcl", A="A", N="0")
    goal = c.th("eqthnporbot", A="( FNeg ` A )", T="T")
    return thm(
        "eqthnpraa",
        "Proof by contradiction:  if ` T ` with ` A ` added proves the "
        "false formula, then ` T ` proves the negation of ` A ` , by the "
        "deduction theorem ~ prvnddedr and ~ eqthnporbot .",
        finish(P, H, goal), P.steps)


def mt():
    parts = ["T C_ ( SForm ` 0 )", f"( A e. {S0} /\\ B e. {S0} )",
             "( T |-n ( A ->n B ) /\\ T |-n ( FNeg ` B ) )"]
    P, H, c = start(parts)
    theory(c)
    tp = ext(c, "T", "A")
    lift(c, "T", tp, "( A ->n B )")
    lift(c, "T", tp, "( FNeg ` B )")
    c.th("prvndmp", B="B", T=tp, A="A")
    c.th("prvndcon", B="F.n", T=tp, A="B")
    goal = c.th("eqthnpraa", A="A", T="T")
    return thm(
        "eqthnpmt",
        "Modus tollens:  if ` ( A ->n B ) ` and the negation of ` B ` are "
        "provable, so is the negation of ` A ` , by ~ eqthnpraa .",
        finish(P, H, goal), P.steps)


def nor():
    parts = ["T C_ ( SForm ` 0 )", f"( A e. {S0} /\\ B e. {S0} )",
             "( T |-n ( FNeg ` A ) /\\ T |-n ( FNeg ` B ) )"]
    P, H, c = start(parts)
    theory(c)
    ab = "( A \\/n B )"
    tp = ext(c, "T", ab)
    e = c.th("eqthnpornim", A="A", B="B")
    c.add("breqtrrd", [f"{tp} |-n {ab}", e], f"{tp} |-n ( ( FNeg ` A ) ->n B )")
    lift(c, "T", tp, "( FNeg ` A )")
    lift(c, "T", tp, "( FNeg ` B )")
    c.th("prvndmp", B="B", T=tp, A="( FNeg ` A )")
    c.th("prvndcon", B="F.n", T=tp, A="B")
    goal = c.th("eqthnpraa", A=ab, T="T")
    return thm(
        "eqthnpnor",
        "If the negations of ` A ` and of ` B ` are provable, so is the "
        "negation of ` ( A \\/n B ) ` , by ~ eqthnpraa .",
        finish(P, H, goal), P.steps)


def nesym():
    P, H, c = start([H0, conj([st0("A"), st0("B")])])
    pr = "T |-n ( FNeg ` ( A =n B ) )"
    d = c.sub(pr)
    d.th("eqthnpsymi", A="B", B="A")
    goal = d.th("eqthnpmt", T="T", A="( B =n A )", B="( A =n B )")
    concl = f"|- ( {H} -> ( {pr} -> {goal} ) )"
    P.s("ex", [d.get(goal)], concl)
    return thm(
        "eqthnpnesym",
        "Symmetry of provable inequality of closed terms in a theory "
        "containing the equality axioms, by ~ eqthnpsymi and ~ eqthnpmt .",
        concl, P.steps)


def target(label, inst_label, parts, prems, concl, mps, text):
    """From the instance ` inst_label ` and the premises, by modus
    ponens ~ prvndmp ` mps ` times."""
    P, H, c = start(parts)
    imp = c.th(inst_label)
    pr = conj(prems)
    d = c.sub(pr)
    d.splitall(pr)
    cur = imp[len("T |-n "):]
    for p in prems:
        a, b = split_top(cur, "->n")
        d.th("prvndmp", B=b, T="T", A=a)
        cur = b
    goal = f"T |-n {cur}"
    assert cur == concl, (cur, concl)
    P.s("ex", [d.get(goal)], f"|- ( {H} -> ( {pr} -> {goal} ) )")
    return thm(label, text, f"|- ( {H} -> ( {pr} -> {goal} ) )", P.steps)


def borsb():
    parts = ["N e. NN0", "U e. ( STerm ` 0 )"]
    P, H, c = start(parts)
    e1 = c.th("bornp1", N="N")
    bn = "( BOrn ` N )"
    eqb = "( ( BVar ` 0 ) =n ( Numn ` N ) )"
    rhs1 = f"( {bn} \\/n {eqb} )"
    f1 = eq("( FSubst ` ( BOrn ` ( N + 1 ) ) )", f"( FSubst ` {rhs1} )")
    c.add("fveq2d", [e1], f1)
    f2 = eq("( 0 ( FSubst ` ( BOrn ` ( N + 1 ) ) ) U )",
            f"( 0 ( FSubst ` {rhs1} ) U )")
    c.add("oveqd", [f1], f2)
    c.th("eqthnpstm", A="U", N="1")
    for x in (bn, eqb):
        c.need(f"{x} e. ( SForm ` 1 )")
        c.th("sformopsubstcl", A=x, U="U", K="0", N="1")
    e2 = c.th("fsubstor", K="0", U="U", A=bn, B=eqb)
    v, e3 = fs(c, "0", "U", eqb, "1")
    f3 = eq(f"( ( 0 ( FSubst ` {bn} ) U ) \\/n ( 0 ( FSubst ` {eqb} ) U ) )",
            f"( ( 0 ( FSubst ` {bn} ) U ) \\/n {v} )")
    c.add("oveq2d", [e3], f3)
    goal = chain(c, f2, e2, f3)
    return thm(
        "rznpborsb",
        "Substitution of a closed term ` U ` in the formula ` ( BOrn `` ( "
        "N + 1 ) ) ` of ~ df-born :  the new disjunct says that ` U ` "
        "equals the numeral of ` N ` .",
        finish(P, H, goal), P.steps)


def borprv():
    P = Pf()
    X = "( 0 ( FSubst ` ( BOrn ` x ) ) ( Numn ` M ) )"
    ps = f"( M < x -> R0n |-n {X} )"

    def sb(v):
        return " ".join(v if w == "x" else w for w in ps.split())
    hs = []
    for v in ("0", "y", "( y + 1 )", "N"):
        new, e = weq(P, f"x = {v}", parse(ps), "x", v)
        assert new == sb(v)
        hs.append(e)
    c0 = K(P, "M e. NN0", parts=["M e. NN0"])
    n = c0.th("nn0nlt0", A="M")
    c0.add("pm2.21d", [n], sb("0"))
    hb = c0.get(sb("0"))
    psy = sb("y")
    cs = K(P, f"( ( M e. NN0 /\\ y e. NN0 ) /\\ {psy} )",
           parts=["( M e. NN0 /\\ y e. NN0 )", psy])
    cs.splitall("( M e. NN0 /\\ y e. NN0 )")
    goal = sb("( y + 1 )").split(" -> ", 1)[1][:-2]
    c1 = cs.sub("M < ( y + 1 )")
    bi = c1.th("nn0leltp1", M="M", N="y")
    c1.add("mpbird", ["M < ( y + 1 )", bi], "M <_ y")
    bi2 = c1.th("leloe", A="M", B="y")
    dj = "( M < y \\/ M = y )"
    c1.add("mpbid", ["M <_ y", bi2], dj)
    xy = X.replace(" x ", " y ")
    nm = "( Numn ` M )"
    eqm = f"( {nm} =n ( Numn ` y ) )"
    e = c1.th("rznpborsb", N="y", U=nm)
    dis = f"R0n |-n ( {xy} \\/n {eqm} )"
    ca = c1.sub("M < y")
    ca.add("mpd", ["M < y", psy], f"R0n |-n {xy}")
    ca.th("eqthnpor1", T="R0n", A=xy, B=eqm)
    ca.add("breqtrrd", [dis, e], goal)
    c1.facts[f"( M < y -> {goal} )"] = P.s(
        "ex", [ca.get(goal)], f"|- ( {c1.s} -> ( M < y -> {goal} ) )")
    cb = c1.sub("M = y")
    rf = cb.th("eqthnprefl", T="R0n", A=nm)
    cb.add("fveq2d", ["M = y"], f"{nm} = ( Numn ` y )")
    f2 = eq(f"( {nm} =n {nm} )", eqm)
    cb.add("oveq2d", [f"{nm} = ( Numn ` y )"], f2)
    cb.add("breqtrd", [rf, f2], f"R0n |-n {eqm}")
    cb.need(f"{xy} e. {S0}")
    cb.th("eqthnpor2", T="R0n", V="_V", A=xy, B=eqm)
    cb.add("breqtrrd", [dis, e], goal)
    c1.facts[f"( M = y -> {goal} )"] = P.s(
        "ex", [cb.get(goal)], f"|- ( {c1.s} -> ( M = y -> {goal} ) )")
    c1.add("jaod", [f"( M < y -> {goal} )", f"( M = y -> {goal} )"],
           f"( {dj} -> {goal} )")
    c1.add("mpd", [dj, f"( {dj} -> {goal} )"], goal)
    st = P.s("ex", [c1.get(goal)],
             f"|- ( {cs.s} -> ( M < ( y + 1 ) -> {goal} ) )")
    ind = P.s("nn0indd", hs + [hb, st],
              f"|- ( ( M e. NN0 /\\ N e. NN0 ) -> {sb('N')} )")
    XN = X.replace(" x ", " N ")
    i2 = P.s("imp", [ind],
             f"|- ( ( ( M e. NN0 /\\ N e. NN0 ) /\\ M < N ) -> R0n |-n {XN} )")
    concl = f"|- ( ( M e. NN0 /\\ N e. NN0 /\\ M < N ) -> R0n |-n {XN} )"
    P.s("3impa", [i2], concl)
    return thm(
        "rznpborprv",
        "If ` M ` is less than ` N ` , then ` R0n ` proves the formula "
        "` ( BOrn `` N ) ` with the numeral of ` M ` substituted:  one of "
        "its disjuncts is an instance of reflexivity.  Proved by induction "
        "on ` N ` with ~ rznpborsb , ~ eqthnpor1 and ~ eqthnpor2 .",
        concl, P.steps, ["$d x y $.", "$d x y M $.", "$d x y N $."])


def r0inst(c, n, u, which):
    """Instantiates the axiom ~ rznbor for ` n ` at the closed term ` u `
    and keeps conjunct ` which ` ; returns the provable formula."""
    T = "R0n"
    ax = c.th("rznbor", N=n)
    axs = ax.split(" e. R0n")[0]
    c.th("prvnax", T=T, V="_V", A=axs)
    body = " ".join(axs.split()[3:-1])
    c.need(f"{body} e. ( SForm ` 1 )")
    c.need(st0(u))
    c.th("prvnqai", A=body, U=u, T=T)
    a, b = split_top(body, "/\\n")
    c.th("eqthnpstm", A=u, N="1")
    for x in (a, b):
        c.th("sformopsubstcl", A=x, U=u, K="0", N="1")
        c.need(f"( 0 ( FSubst ` {x} ) {u} ) e. NN0")
    e = c.th("fsubstan", K="0", U=u, A=a, B=b)
    fa = f"( 0 ( FSubst ` {a} ) {u} )"
    fb = f"( 0 ( FSubst ` {b} ) {u} )"
    g1 = f"{T} |-n ( {fa} /\\n {fb} )"
    c.add("breqtrd", [f"{T} |-n ( 0 ( FSubst ` {body} ) {u} )", e], g1)
    for x in (a, b):
        c.need(f"( 0 ( FSubst ` {x} ) {u} ) e. {S0}")
    lab, sel, part = (("eqthnpan2", fb, b) if which == 2
                      else ("eqthnpan1", fa, a))
    c.th(lab, A=fa, B=fb, T=T)
    v, e2 = fs(c, "0", u, part, "1")
    c.add("breqtrd", [f"{T} |-n {sel}", e2], f"{T} |-n {v}")
    return v


def rzlt():
    parts = ["M e. NN0", "N e. NN0", "M < N"]
    P, H, c = start(parts)
    T = "R0n"
    nm = "( Numn ` M )"
    v = r0inst(c, "N", nm, 2)
    x0, y0 = split_top(v, "->n")
    c.th("rznpborprv", M="M", N="N")
    c.need(f"{y0} e. {S0}")
    goal = c.th("prvndmp", B=y0, T=T, A=x0)
    return thm(
        "rznplt",
        "If ` M ` is less than ` N ` , then ` R0n ` proves that the "
        "numeral of ` M ` is less than the numeral of ` N ` :  instantiate "
        "the axiom ~ rznbor at the numeral of ` M ` , keep its second "
        "conjunct with ~ eqthnpan2 , and apply it to ~ rznpborprv .",
        finish(P, H, goal), P.steps)


def borl():
    P, H, c = start(["N e. NN0", "U e. ( STerm ` 0 )"])
    v = r0inst(c, "N", "U", 1)
    goal = f"R0n |-n {v}"
    return thm(
        "rznpborl",
        "The first half of the axiom ~ rznbor instantiated at a closed "
        "term ` U ` :  if ` U ` is less than the numeral of ` N ` , then "
        "` U ` equals one of the smaller numerals.",
        finish(P, H, goal), P.steps)


def bornot():
    P = Pf()
    X = "( 0 ( FSubst ` ( BOrn ` x ) ) U )"
    hyp = "A. i e. NN0 ( i < x -> R0n |-n ( FNeg ` ( U =n ( Numn ` i ) ) ) )"
    ps = f"( {hyp} -> R0n |-n ( FNeg ` {X} ) )"

    def sb(t, v):
        return " ".join(v if w == "x" else w for w in t.split())
    hs = []
    for v in ("0", "y", "( y + 1 )", "N"):
        new, e = weq(P, f"x = {v}", parse(ps), "x", v)
        assert new == sb(ps, v)
        hs.append(e)
    ph = "U e. ( STerm ` 0 )"
    c0 = K(P, ph, parts=[ph])
    x0 = sb(X, "0")
    c0.cl("born0", "( BOrn ` 0 ) = F.n")
    f1 = "( FSubst ` ( BOrn ` 0 ) ) = ( FSubst ` F.n )"
    c0.add("fveq2d", ["( BOrn ` 0 ) = F.n"], f1)
    f2 = eq(x0, "( 0 ( FSubst ` F.n ) U )")
    c0.add("oveqd", [f1], f2)
    e3 = c0.th("fsubstbot", K="0", U="U")
    ch = chain(c0, f2, e3)
    f4 = eq(f"( FNeg ` {x0} )", "( FNeg ` F.n )")
    c0.add("fveq2d", [ch], f4)
    c0.cl("fnegbot", "( FNeg ` F.n ) = T.n")
    ch2 = chain(c0, f4, "( FNeg ` F.n ) = T.n")
    top = c0.th("prvntop", T="R0n", V="_V")
    g0 = f"R0n |-n ( FNeg ` {x0} )"
    c0.add("breqtrrd", [top, ch2], g0)
    c0.add("a1d", [g0], sb(ps, "0"))
    psy = sb(ps, "y")
    hy1 = sb(hyp, "( y + 1 )")
    hy = sb(hyp, "y")
    xy = sb(X, "y")
    xy1 = sb(X, "( y + 1 )")
    cs = K(P, f"( ( {ph} /\\ y e. NN0 ) /\\ {psy} )",
           parts=[f"( {ph} /\\ y e. NN0 )", psy])
    cs.splitall(f"( {ph} /\\ y e. NN0 )")
    goal = f"R0n |-n ( FNeg ` {xy1} )"
    c1 = cs.sub(hy1)
    c2 = c1.sub("j e. NN0")
    c3 = c2.sub("j < y")
    cj = "R0n |-n ( FNeg ` ( U =n ( Numn ` j ) ) )"
    ci = "R0n |-n ( FNeg ` ( U =n ( Numn ` i ) ) )"
    body1 = c3.inst(hy1, ["j"])
    imp = c3.th("ltle", A="j", B="y")
    c3.add("mpd", ["j < y", imp], "j <_ y")
    bi = c3.th("nn0leltp1", M="j", N="y")
    c3.add("mpbid", ["j <_ y", bi], "j < ( y + 1 )")
    c3.add("mpd", ["j < ( y + 1 )", body1], cj)
    c2.facts[f"( j < y -> {cj} )"] = P.s(
        "ex", [c3.get(cj)], f"|- ( {c2.s} -> ( j < y -> {cj} ) )")
    hj = rr(c2, f"( j < y -> {cj} )", "j", "NN0")
    new, e = weq(P, "j = i", parse(f"( j < y -> {cj} )"), "j", "i")
    assert "A. i e. NN0 " + new == hy
    cbs = P.s("cbvralvw", [e], f"|- ( {hj} <-> {hy} )")
    c1.add("sylib", [hj, cbs], hy)
    c1.add("mpd", [hy, psy], f"R0n |-n ( FNeg ` {xy} )")
    a = c1.inst(hy1, ["y"])
    c1.th("ltp1", A="y")
    cy = "R0n |-n ( FNeg ` ( U =n ( Numn ` y ) ) )"
    c1.add("mpd", ["y < ( y + 1 )", a], cy)
    eqy = "( U =n ( Numn ` y ) )"
    n = c1.th("eqthnpnor", T="R0n", A=xy, B=eqy)
    e = c1.th("rznpborsb", N="y", U="U")
    f = eq(f"( FNeg ` {xy1} )", f"( FNeg ` ( {xy} \\/n {eqy} ) )")
    c1.add("fveq2d", [e], f)
    c1.add("breqtrrd", [n, f], goal)
    st = P.s("ex", [c1.get(goal)], f"|- ( {cs.s} -> ( {hy1} -> {goal} ) )")
    ind = P.s("nn0indd", hs + [c0.get(sb(ps, "0")), st],
              f"|- ( ( {ph} /\\ N e. NN0 ) -> {sb(ps, 'N')} )")
    hn = sb(hyp, "N")
    gn = f"R0n |-n ( FNeg ` {sb(X, 'N')} )"
    i2 = P.s("imp", [ind], f"|- ( ( ( {ph} /\\ N e. NN0 ) /\\ {hn} ) -> {gn} )")
    concl = f"|- ( ( {ph} /\\ N e. NN0 /\\ {hn} ) -> {gn} )"
    P.s("3impa", [i2], concl)
    return thm(
        "rznpbornot",
        "If ` R0n ` refutes that the closed term ` U ` equals the numeral "
        "of ` i ` for every ` i ` less than ` N ` , it refutes the formula "
        "` ( BOrn `` N ) ` with ` U ` substituted.  Proved by induction on "
        "` N ` with ~ eqthnpnor .",
        concl, P.steps,
        ["$d i j x y $.", "$d i j U $.", "$d i j N $.", "$d x y U $.",
         "$d x y N $."])


QB = ("A. m e. NN0 ( m < M -> A. n e. NN0 ( m < n -> R0n |-n ( FNeg ` ( "
      "( Numn ` m ) =n ( Numn ` n ) ) ) ) )")


def nestep():
    P, H, c = start(["M e. NN0", QB])
    nm = "( Numn ` M )"
    c2 = c.sub("i e. NN0")
    c3 = c2.sub("i < M")
    a1 = c3.inst(QB, ["i"])
    inner = split_top(a1, "->")[1]
    c3.add("mpd", ["i < M", a1], inner)
    a2 = c3.inst(inner, ["M"])
    f1 = split_top(a2, "->")[1]
    c3.add("mpd", ["i < M", a2], f1)
    imp = c3.th("eqthnpnesym", T="R0n", A="( Numn ` i )", B=nm)
    f2 = split_top(imp, "->")[1]
    c3.add("mpd", [f1, imp], f2)
    c2.facts[f"( i < M -> {f2} )"] = P.s(
        "ex", [c3.get(f2)], f"|- ( {c2.s} -> ( i < M -> {f2} ) )")
    rr(c2, f"( i < M -> {f2} )", "i", "NN0")
    d1 = c.sub("k e. NN0")
    d = d1.sub("M < k")
    nk = "( Numn ` k )"
    X = f"( 0 ( FSubst ` ( BOrn ` M ) ) {nm} )"
    d.th("rznpbornot", U=nm, N="M")
    d.th("rznpborl", N="M", U=nm)
    lt = f"( {nm} <n {nm} )"
    d.th("eqthnpmt", T="R0n", A=lt, B=X)
    E = f"( {nm} =n {nk} )"
    tp = ext(d, "R0n", E)
    d.need("EQn C_ R0n")
    d.add("sstrd", ["EQn C_ R0n", f"R0n C_ {tp}"], f"EQn C_ {tp}")
    d.th("rznplt", M="M", N="k")
    lift(d, "R0n", tp, f"( {nm} <n {nk} )")
    d.th("eqthnprefl", T=tp, A=nm)
    s1 = d.th("eqthnpsym", T=tp, A=nm, B=nk)
    d.add("mpd", [f"{tp} |-n {E}", s1], split_top(s1, "->")[1])
    l = d.th("eqthnplt", T=tp, A=nm, B=nm, C=nk, D=nm)
    a, b = split_top(l, "->")
    d.need(a)
    d.add("mpd", [a, l], b)
    lift(d, "R0n", tp, f"( FNeg ` {lt} )")
    d.th("prvndcon", B="F.n", T=tp, A=lt)
    g = d.th("eqthnpraa", A=E, T="R0n")
    d1.facts[f"( M < k -> {g} )"] = P.s(
        "ex", [d.get(g)], f"|- ( {d1.s} -> ( M < k -> {g} ) )")
    goal = rr(d1, f"( M < k -> {g} )", "k", "NN0")
    bv = ["i", "k", "m", "n"]
    return thm(
        "rznpnestep",
        "The step of the strong induction for ~ rznpne0 :  if the numeral "
        "of every ` m ` less than ` M ` is provably different from the "
        "numerals of all larger numbers, so is the numeral of ` M ` .  "
        "Otherwise the numeral of ` M ` would be less than itself, which "
        "~ rznpborl and ~ rznpbornot refute.",
        finish(P, H, goal), P.steps,
        ["$d i k m n $.", "$d i k m n M $."])


def ne0():
    P = Pf()
    Q = QB.replace(" M ", " x ")
    assert Q != QB

    def sb(t, v):
        return " ".join(v if w == "x" else w for w in t.split())
    hs = []
    for v in ("0", "y", "( y + 1 )", "( M + 1 )"):
        new, e = weq(P, f"x = {v}", parse(Q), "x", v)
        assert new == sb(Q, v)
        hs.append(e)
    rm = split_top(" ".join(Q.split()[4:]), "->")[1]
    ph = "M e. NN0"
    c0 = K(P, ph, parts=[ph])
    c01 = c0.sub("m e. NN0")
    n = c01.th("nn0nlt0", A="m")
    c01.add("pm2.21d", [n], f"( m < 0 -> {rm} )")
    rr(c01, f"( m < 0 -> {rm} )", "m", "NN0")
    qy = sb(Q, "y")
    cs = K(P, f"( ( {ph} /\\ y e. NN0 ) /\\ {qy} )",
           parts=[f"( {ph} /\\ y e. NN0 )", qy])
    cs.splitall(f"( {ph} /\\ y e. NN0 )")
    rj = " ".join(("j" if w == "m" else w) for w in rm.split())
    c2 = cs.sub("j e. NN0")
    c3 = c2.sub("j < ( y + 1 )")
    bi = c3.th("nn0leltp1", M="j", N="y")
    c3.add("mpbird", ["j < ( y + 1 )", bi], "j <_ y")
    bi2 = c3.th("leloe", A="j", B="y")
    dj = "( j < y \\/ j = y )"
    c3.add("mpbid", ["j <_ y", bi2], dj)
    ca = c3.sub("j < y")
    body = ca.inst(qy, ["j"])
    ca.add("mpd", ["j < y", body], rj)
    c3.facts[f"( j < y -> {rj} )"] = P.s(
        "ex", [ca.get(rj)], f"|- ( {c3.s} -> ( j < y -> {rj} ) )")
    cb = c3.sub("j = y")
    rk = cb.th("rznpnestep", M="y")
    ry = " ".join(("y" if w == "m" else w) for w in rm.split())
    bk = " ".join(rk.split()[4:])
    new, e = weq(P, "k = n", parse(bk), "k", "n")
    assert "A. n e. NN0 " + new == ry, (new, ry)
    cbs = P.s("cbvralvw", [e], f"|- ( {rk} <-> {ry} )")
    cb.add("sylib", [rk, cbs], ry)
    new, e = weq(P, "j = y", parse(rj), "j", "y")
    assert new == ry
    cb.add("syl", ["j = y", e], f"( {rj} <-> {ry} )")
    cb.add("mpbird", [ry, f"( {rj} <-> {ry} )"], rj)
    c3.facts[f"( j = y -> {rj} )"] = P.s(
        "ex", [cb.get(rj)], f"|- ( {c3.s} -> ( j = y -> {rj} ) )")
    c3.add("jaod", [f"( j < y -> {rj} )", f"( j = y -> {rj} )"],
           f"( {dj} -> {rj} )")
    c3.add("mpd", [dj, f"( {dj} -> {rj} )"], rj)
    c2.facts[f"( j < ( y + 1 ) -> {rj} )"] = P.s(
        "ex", [c3.get(rj)], f"|- ( {c2.s} -> ( j < ( y + 1 ) -> {rj} ) )")
    qj = rr(c2, f"( j < ( y + 1 ) -> {rj} )", "j", "NN0")
    qy1 = sb(Q, "( y + 1 )")
    new, e = weq(P, "j = m", parse(f"( j < ( y + 1 ) -> {rj} )"), "j", "m")
    assert "A. m e. NN0 " + new == qy1
    cbs = P.s("cbvralvw", [e], f"|- ( {qj} <-> {qy1} )")
    cs.add("sylib", [qj, cbs], qy1)
    qm = sb(Q, "( M + 1 )")
    ind = P.s("nn0indd", hs + [c0.get(sb(Q, "0")), cs.get(qy1)],
              f"|- ( ( {ph} /\\ ( M + 1 ) e. NN0 ) -> {qm} )")
    _, H, f = start(["M e. NN0", "N e. NN0", "M < N"], P)
    f.th("peano2nn0", N="M")
    f.use(ind, ["M e. NN0", "( M + 1 ) e. NN0"], qm)
    a = f.inst(qm, ["M"])
    f.th("ltp1", A="M")
    r1 = split_top(a, "->")[1]
    f.add("mpd", ["M < ( M + 1 )", a], r1)
    b = f.inst(r1, ["N"])
    goal = split_top(b, "->")[1]
    f.add("mpd", ["M < N", b], goal)
    return thm(
        "rznpne0",
        "If ` M ` is less than ` N ` , then ` R0n ` refutes that their "
        "numerals are equal.  Proved by strong induction on ` M ` with "
        "~ rznpnestep .",
        finish(P, H, goal), P.steps,
        ["$d j k m n x y $.", "$d j k m n x y M $.",
         "$d j k m n x y N $."])


def rzne():
    P, H, c = start(["M e. NN0", "N e. NN0", "M =/= N"])
    nm, nn = "( Numn ` M )", "( Numn ` N )"
    bi = c.th("lttri2", A="M", B="N")
    dj = "( M < N \\/ N < M )"
    c.add("mpbid", ["M =/= N", bi], dj)
    g1 = f"R0n |-n ( FNeg ` ( {nm} =n {nn} ) )"
    ca = c.sub("M < N")
    ca.th("rznpne0", M="M", N="N")
    c.facts[f"( M < N -> {g1} )"] = P.s(
        "ex", [ca.get(g1)], f"|- ( {c.s} -> ( M < N -> {g1} ) )")
    cb = c.sub("N < M")
    g2 = cb.th("rznpne0", M="N", N="M")
    imp = cb.th("eqthnpnesym", T="R0n", A=nn, B=nm)
    cb.add("mpd", [g2, imp], g1)
    c.facts[f"( N < M -> {g1} )"] = P.s(
        "ex", [cb.get(g1)], f"|- ( {c.s} -> ( N < M -> {g1} ) )")
    c.add("jaod", [f"( M < N -> {g1} )", f"( N < M -> {g1} )"],
          f"( {dj} -> {g1} )")
    c.add("mpd", [dj, f"( {dj} -> {g1} )"], g1)
    e = c.th("fnegeq", A=nm, B=nn)
    goal = f"R0n |-n ( {nm} =/=n {nn} )"
    c.add("breqtrd", [g1, e], goal)
    return thm(
        "rznpne",
        "Numerals of different numbers are provably different in "
        "` R0n ` , by ~ rznpne0 .  This is numeral_ne_numeral_of_ne of the "
        "Foundation library for Lean, proved there in models.".replace(
            "numeral_ne_numeral_of_ne", "the theorem numeral" "__ne__"
            "numeral" "__of__" "ne"),
        finish(P, H, goal), P.steps)


def rznlt():
    P, H, c = start(["M e. NN0", "N e. NN0", "-. M < N"])
    nm, nn = "( Numn ` M )", "( Numn ` N )"
    bi = c.th("lenlt", A="N", B="M")
    c.add("mpbird", ["-. M < N", bi], "N <_ M")
    ci = c.sub("i e. NN0")
    c2 = ci.sub("i < N")
    for x in ("i", "N", "M"):
        c2.need(f"{x} e. RR")
    c2.add("ltletrd", ["i e. RR", "N e. RR", "M e. RR", "i < N", "N <_ M"],
           "i < M")
    g = c2.th("rznpne0", M="i", N="M")
    imp = c2.th("eqthnpnesym", T="R0n", A="( Numn ` i )", B=nm)
    f2 = split_top(imp, "->")[1]
    c2.add("mpd", [g, imp], f2)
    ci.facts[f"( i < N -> {f2} )"] = P.s(
        "ex", [c2.get(f2)], f"|- ( {ci.s} -> ( i < N -> {f2} ) )")
    rr(ci, f"( i < N -> {f2} )", "i", "NN0")
    X = f"( 0 ( FSubst ` ( BOrn ` N ) ) {nm} )"
    c.th("rznpbornot", U=nm, N="N")
    c.th("rznpborl", N="N", U=nm)
    lt = f"( {nm} <n {nn} )"
    g1 = c.th("eqthnpmt", T="R0n", A=lt, B=X)
    e = c.th("fneglt", A=nm, B=nn)
    goal = f"R0n |-n ( {nm} -.<n {nn} )"
    c.add("breqtrd", [g1, e], goal)
    return thm(
        "rznpnlt",
        "If ` M ` is not less than ` N ` , then ` R0n ` proves that the "
        "numeral of ` M ` is not less than the numeral of ` N ` :  the "
        "axiom ~ rznbor reduces it to the inequalities ~ rznpne0 of "
        "numerals.",
        finish(P, H, goal), P.steps, ["$d i M $.", "$d i N $."])


def rzax(label, lab, op, op2, word):
    P, H, c = start(["M e. NN0", "N e. NN0"])
    ax = c.th(lab, M="M", N="N")
    axs = ax.split(" e. R0n")[0]
    goal = c.th("prvnax", T="R0n", V="_V", A=axs)
    return thm(
        label,
        f"The theory ` R0n ` proves the {word} of two numerals:  it is an "
        f"axiom, by ~ {lab} .",
        finish(P, H, goal), P.steps)


def build():
    tbsh0()
    stm()
    tsb()
    sfat("eqthnpsfeq", "=n", "sformeq")
    sfat("eqthnpsflt", "<n", "sformlt")
    sbat("eqthnpsbeq", "=n", "fsubsteq")
    sbat("eqthnpsblt", "<n", "fsubstlt")
    sbim()
    sbal()
    for k in (2, 3, 4):
        ai(k)
    pa = [H0, st0("A")]
    instance("eqthnprefl", "eqthnrefl", 1, ["A"], pa,
             "Reflexivity of equality for a closed term ` A ` in a theory "
             "` T ` containing the equality axioms:  the instance of "
             "~ eqthnrefl at ` A ` .")
    p2 = [H0, conj([st0("A"), st0("B")])]
    p3 = [H0, conj([st0("A"), st0("B"), st0("C")])]
    p4 = [H0, conj([conj([st0("A"), st0("B")]),
                    conj([st0("C"), st0("D")])])]
    instance("eqthnpsymi", "eqthnsym", 2, ["A", "B"], p2,
             "The instance of the symmetry axiom ~ eqthnsym at closed "
             "terms ` A ` and ` B ` is provable.")
    instance("eqthnptri", "eqthntr", 3, ["A", "B", "C"], p3,
             "The instance of the transitivity axiom ~ eqthntr at closed "
             "terms ` A ` , ` B ` and ` C ` is provable.")
    for lab, ax, word in (("eqthnpaddi", "eqthnadd", "addition"),
                          ("eqthnpmuli", "eqthnmul", "multiplication"),
                          ("eqthnplti", "eqthnlt", "the order")):
        instance(lab, ax, 4, ["A", "B", "C", "D"], p4,
                 f"The instance of the equality axiom ~ {ax} for {word} "
                 "at closed terms ` A ` , ` B ` , ` C ` and ` D ` is "
                 "provable.")
    target("eqthnpsym", "eqthnpsymi", p2, ["T |-n ( A =n B )"],
           "( B =n A )", 1,
           "Symmetry of provable equality of closed terms in a theory "
           "containing the equality axioms, by ~ eqthnpsymi .")
    target("eqthnptr", "eqthnptri", p3,
           ["T |-n ( A =n B )", "T |-n ( B =n C )"], "( A =n C )", 2,
           "Transitivity of provable equality of closed terms in a theory "
           "containing the equality axioms, by ~ eqthnptri .")
    target("eqthnpadd", "eqthnpaddi", p4,
           ["T |-n ( A =n B )", "T |-n ( C =n D )"],
           "( ( A +n C ) =n ( B +n D ) )", 2,
           "Provably equal closed terms have provably equal sums, by "
           "~ eqthnpaddi .")
    target("eqthnpmul", "eqthnpmuli", p4,
           ["T |-n ( A =n B )", "T |-n ( C =n D )"],
           "( ( A .n C ) =n ( B .n D ) )", 2,
           "Provably equal closed terms have provably equal products, by "
           "~ eqthnpmuli .")
    target("eqthnplt", "eqthnplti", p4,
           ["T |-n ( A =n B )", "T |-n ( C =n D )", "T |-n ( A <n C )"],
           "( B <n D )", 3,
           "The provable order of closed terms respects provable "
           "equality, by ~ eqthnplti .")
    rzax("rznpadd", "rznadd", "+n", "+", "sum")
    rzax("rznpmul", "rznmul", ".n", "x.", "product")
    ornim()
    or1()
    or2()
    an2()
    an1()
    borsb()
    borprv()
    rzlt()
    orbot()
    raa()
    mt()
    nor()
    nesym()
    borl()
    bornot()
    nestep()
    ne0()
    rzne()
    rznlt()


build()
