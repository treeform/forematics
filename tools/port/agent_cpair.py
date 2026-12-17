"""Cantor pairing NCPair and its inverses NC1st, NC2nd."""
AUTHOR = "opus"
N0 = "NN0"
XP = "( NN0 X. NN0 )"
CNV = "`' NCPair"


def P(a, b):
    """Returns the Cantor pair of two expressions."""
    return f"( {a} NCPair {b} )"


def T(w):
    """Returns the triangular number ` ( ( w + 1 ) _C 2 ) ` ."""
    return f"( ( {w} + 1 ) _C 2 )"


def add(a, b):
    """Returns a sum."""
    return f"( {a} + {b} )"


def conj(xs):
    """Returns the conjunction of one to three wffs."""
    if len(xs) == 1:
        return xs[0]
    return "( " + " /\\ ".join(xs) + " )"


class B:
    """Collects worksheet steps, remembering the body of each step."""

    def __init__(self, ctx):
        self.ctx = ctx
        self.steps = []
        self.body = {}

    def raw(self, name, ref, hyps, formula=None):
        """Adds a step with a full formula."""
        if formula:
            self.steps.append((name, ref, hyps, formula))
        else:
            self.steps.append((name, ref, hyps))

    def d(self, name, ref, hyps, body, ctx=None):
        """Adds a step ` ( ctx -> body ) ` ."""
        ctx = ctx or self.ctx
        self.body[name] = body
        self.steps.append((name, ref, hyps, f"|- ( {ctx} -> {body} )"))

    def cl(self, name, ref, deps, body, ctx=None):
        """Applies a closed theorem whose antecedents are earlier steps."""
        deps = deps.split()
        ant = conj([self.body[x] for x in deps])
        self.raw(name + "i", ref, "", f"|- ( {ant} -> {body} )")
        syl = {1: "syl", 2: "syl2anc", 3: "syl3anc"}[len(deps)]
        self.d(name, syl, " ".join(deps + [name + "i"]), body, ctx)

    def c0(self, name, ref, hyps, stmt, ctx=None):
        """Adds a theorem without antecedent under the context."""
        self.raw(name + "i", ref, hyps, f"|- {stmt}")
        self.d(name, "a1i", name + "i", stmt, ctx)


def thm(label, text, concl, steps, dv=None):
    """Packs one theorem."""
    out = dict(label=label, lean=None, module="", text=text, hyps=[],
               concl=f"|- {concl}", steps=steps)
    if dv:
        out["dvlines"] = dv
    return out


AB = "( A e. NN0 /\\ B e. NN0 )"
AB2 = "( ( A + B ) + 1 )"
VAL = f"( ( {AB2} _C 2 ) + B )"

# ncpairval
DF = ("|- NCPair = ( x e. NN0 , y e. NN0 |-> "
      "( ( ( ( x + y ) + 1 ) _C 2 ) + y ) )")
s = B(AB)
R = "( ( ( ( x + y ) + 1 ) _C 2 ) + y )"
G = "( ( ( ( A + y ) + 1 ) _C 2 ) + y )"
s.raw("a1", "id", "", "|- ( x = A -> x = A )")
s.raw("a2", "oveq1d", "a1", "|- ( x = A -> ( x + y ) = ( A + y ) )")
s.raw("a3", "oveq1d", "a2",
      "|- ( x = A -> ( ( x + y ) + 1 ) = ( ( A + y ) + 1 ) )")
s.raw("a4", "oveq1d", "a3", "|- ( x = A -> ( ( ( x + y ) + 1 ) _C 2 ) = "
      "( ( ( A + y ) + 1 ) _C 2 ) )")
s.raw("a5", "oveq1d", "a4", f"|- ( x = A -> {R} = {G} )")
s.raw("b1", "id", "", "|- ( y = B -> y = B )")
s.raw("b2", "oveq2d", "b1", "|- ( y = B -> ( A + y ) = ( A + B ) )")
s.raw("b3", "oveq1d", "b2", f"|- ( y = B -> ( ( A + y ) + 1 ) = {AB2} )")
s.raw("b4", "oveq1d", "b3", f"|- ( y = B -> ( ( ( A + y ) + 1 ) _C 2 ) = "
      f"( {AB2} _C 2 ) )")
s.raw("b5", "oveq12d", "b4 b1", f"|- ( y = B -> {G} = {VAL} )")
s.raw("c", "df-ncpair", "", DF)
s.raw("e", "ovex", "", f"|- {VAL} e. _V")
s.raw("v", "ovmpo", "a5 b5 c e")
ncpairval = thm(
    "ncpairval",
    "Value of the Cantor pairing function, see ~ df-ncpair .",
    f"( {AB} -> {P('A', 'B')} = {VAL} )", s.steps,
    ["$d x y A $.", "$d x y B $."])

# ncpairf
XY = "( x e. NN0 /\\ y e. NN0 )"
s = B(XY)
s.d("x", "simpl", "", "x e. NN0")
s.d("y", "simpr", "", "y e. NN0")
s.d("s", "nn0addcld", "x y", "( x + y ) e. NN0")
s.cl("s1", "peano2nn0", "s", "( ( x + y ) + 1 ) e. NN0")
s.c0("two", "2z", "", "2 e. ZZ")
s.cl("bc", "bccl", "s1 two", "( ( ( x + y ) + 1 ) _C 2 ) e. NN0")
s.d("r", "nn0addcld", "bc y", f"{R} e. NN0")
s.raw("g", "rgen2", "r", f"|- A. x e. NN0 A. y e. NN0 {R} e. NN0")
s.raw("c", "df-ncpair", "", DF)
s.raw("f", "fmpo", "c", f"|- ( A. x e. NN0 A. y e. NN0 {R} e. NN0 <-> "
      f"NCPair : {XP} --> NN0 )")
s.raw("q", "mpbi", "g f")
ncpairf = thm(
    "ncpairf",
    "The Cantor pairing function maps pairs of nonnegative integers to "
    "nonnegative integers.",
    f"NCPair : {XP} --> NN0", s.steps, ["$d x y $."])

# ncpaircl
s = B(AB)
s.raw("f", "ncpairf", "")
s.raw("c", "fovcdm", "", f"|- ( ( NCPair : {XP} --> NN0 /\\ A e. NN0 /\\ "
      f"B e. NN0 ) -> {P('A', 'B')} e. NN0 )")
s.raw("q", "mp3an1", "f c")
ncpaircl = thm(
    "ncpaircl", "Closure of the Cantor pairing function.",
    f"( {AB} -> {P('A', 'B')} e. NN0 )", s.steps)

# ncpairex
s = B(AB)
MPO = f"( x e. NN0 , y e. NN0 |-> {R} )"
s.raw("c", "df-ncpair", "", DF)
s.raw("n", "nn0ex", "")
s.raw("m", "mpoex", "n n", f"|- {MPO} e. _V")
s.raw("q", "eqeltri", "c m")
ncpairex = thm(
    "ncpairex", "The Cantor pairing function is a set.",
    "NCPair e. _V", s.steps, ["$d x y $."])

# ncpair00
s = B(AB)
Z = "( ( ( ( 0 + 0 ) + 1 ) _C 2 ) + 0 )"
s.raw("z", "0nn0", "")
s.raw("vi", "ncpairval", "", f"|- ( ( 0 e. NN0 /\\ 0 e. NN0 ) -> "
      f"{P('0', '0')} = {Z} )")
s.raw("v", "mp2an", "z z vi")
s.raw("e0", "00id", "")
s.raw("e1", "oveq1i", "e0", "|- ( ( 0 + 0 ) + 1 ) = ( 0 + 1 )")
s.raw("e2", "0p1e1", "")
s.raw("e3", "eqtri", "e1 e2")
s.raw("e4", "oveq1i", "e3", "|- ( ( ( 0 + 0 ) + 1 ) _C 2 ) = ( 1 _C 2 )")
s.raw("o1", "1nn0", "")
s.raw("t2", "2z", "")
s.raw("l", "1lt2", "")
s.raw("lo", "olci", "l", "|- ( 2 < 0 \\/ 1 < 2 )")
s.raw("bvi", "bcval4", "", "|- ( ( 1 e. NN0 /\\ 2 e. ZZ /\\ "
      "( 2 < 0 \\/ 1 < 2 ) ) -> ( 1 _C 2 ) = 0 )")
s.raw("bv", "mp3an", "o1 t2 lo bvi")
s.raw("e5", "eqtri", "e4 bv")
s.raw("e6", "oveq1i", "e5", f"|- {Z} = ( 0 + 0 )")
s.raw("e7", "eqtri", "e6 e0")
s.raw("q", "eqtri", "v e7")
ncpair00 = thm(
    "ncpair00", "The pair of zero and zero is zero.",
    f"{P('0', '0')} = 0", s.steps)

# ncpairtri
NN = "N e. NN0"
s = B(NN)
s.raw("t2", "2z", "")
s.raw("pi", "bcpasc", "", "|- ( ( N e. NN0 /\\ 2 e. ZZ ) -> ( ( N _C 2 ) + "
      "( N _C ( 2 - 1 ) ) ) = ( ( N + 1 ) _C 2 ) )")
s.raw("p", "mpan2", "t2 pi")
s.raw("m", "2m1e1", "")
s.raw("m2", "oveq2i", "m", "|- ( N _C ( 2 - 1 ) ) = ( N _C 1 )")
s.raw("b1", "bcn1", "", "|- ( N e. NN0 -> ( N _C 1 ) = N )")
s.raw("b2", "eqtrid", "m2 b1")
s.raw("b3", "oveq2d", "b2", "|- ( N e. NN0 -> ( ( N _C 2 ) + "
      "( N _C ( 2 - 1 ) ) ) = ( ( N _C 2 ) + N ) )")
s.raw("q", "eqtr3d", "p b3")
ncpairtri = thm(
    "ncpairtri",
    "Recursion for the triangular numbers used by the Cantor pairing "
    "function, from Pascal's rule ~ bcpasc .",
    "( N e. NN0 -> ( ( N + 1 ) _C 2 ) = ( ( N _C 2 ) + N ) )", s.steps)

# ncpairtrile
MN = "( M e. NN0 /\\ N e. NN0 /\\ M <_ N )"
s = B(MN)
s.d("m", "simp1", "", "M e. NN0")
s.d("n", "simp2", "", "N e. NN0")
s.d("le", "simp3", "", "M <_ N")
s.c0("one", "ax-1cn", "", "1 e. CC")
s.c0("oneR", "1re", "", "1 e. RR")
for v in "MN":
    w = v.lower()
    s.cl(f"{w}1", "peano2nn0", w, f"( {v} + 1 ) e. NN0")
    s.cl(f"b{w}", "bcn2", f"{w}1", f"( ( {v} + 1 ) _C 2 ) = ( ( ( {v} + 1 ) "
         f"x. ( ( {v} + 1 ) - 1 ) ) / 2 )")
    s.d(f"{w}c", "nn0cnd", w, f"{v} e. CC")
    s.d(f"p{w}", "pncand", f"{w}c one", f"( ( {v} + 1 ) - 1 ) = {v}")
    s.d(f"p{w}2", "oveq2d", f"p{w}", f"( ( {v} + 1 ) x. ( ( {v} + 1 ) - 1 ) )"
        f" = ( ( {v} + 1 ) x. {v} )")
    s.d(f"p{w}3", "oveq1d", f"p{w}2", f"( ( ( {v} + 1 ) x. ( ( {v} + 1 ) - 1 )"
        f" ) / 2 ) = ( ( ( {v} + 1 ) x. {v} ) / 2 )")
    s.d(f"e{w}", "eqtrd", f"b{w} p{w}3", f"( ( {v} + 1 ) _C 2 ) = "
        f"( ( ( {v} + 1 ) x. {v} ) / 2 )")
    s.d(f"{w}R", "nn0red", w, f"{v} e. RR")
    s.d(f"{w}1R", "nn0red", f"{w}1", f"( {v} + 1 ) e. RR")
s.cl("g1", "nn0ge0", "m1", "0 <_ ( M + 1 )")
s.cl("g2", "nn0ge0", "m", "0 <_ M")
s.d("lm1", "leadd1dd", "mR nR oneR le", "( M + 1 ) <_ ( N + 1 )")
s.d("lm", "lemul12ad", "m1R n1R mR nR g1 g2 lm1 le",
    "( ( M + 1 ) x. M ) <_ ( ( N + 1 ) x. N )")
s.d("pR", "remulcld", "m1R mR", "( ( M + 1 ) x. M ) e. RR")
s.d("qR", "remulcld", "n1R nR", "( ( N + 1 ) x. N ) e. RR")
s.c0("tw", "2rp", "", "2 e. RR+")
s.d("ld", "lediv1dd", "pR qR tw lm",
    "( ( ( M + 1 ) x. M ) / 2 ) <_ ( ( ( N + 1 ) x. N ) / 2 )")
s.d("x1", "eqbrtrd", "em ld",
    "( ( M + 1 ) _C 2 ) <_ ( ( ( N + 1 ) x. N ) / 2 )")
s.d("q", "breqtrrd", "x1 en", "( ( M + 1 ) _C 2 ) <_ ( ( N + 1 ) _C 2 )")
ncpairtrile = thm(
    "ncpairtrile",
    "The triangular numbers ` ( ( N + 1 ) _C 2 ) ` used by the Cantor "
    "pairing function are monotone on ` NN0 ` .",
    f"( {MN} -> ( ( M + 1 ) _C 2 ) <_ ( ( N + 1 ) _C 2 ) )", s.steps)

# ncpairsuc
s = B(AB)
K = "( ( ( ( A + 1 ) + B ) + 1 ) _C 2 )"
K2 = "( ( ( A + ( B + 1 ) ) + 1 ) _C 2 )"
s.d("a", "simpl", "", "A e. NN0")
s.d("b", "simpr", "", "B e. NN0")
s.cl("a1", "peano2nn0", "a", "( A + 1 ) e. NN0")
s.cl("b1", "peano2nn0", "b", "( B + 1 ) e. NN0")
s.cl("v1", "ncpairval", "a1 b", f"{P('( A + 1 )', 'B')} = ( {K} + B )")
s.cl("v2", "ncpairval", "a b1",
     f"{P('A', '( B + 1 )')} = ( {K2} + ( B + 1 ) )")
s.d("ac", "nn0cnd", "a", "A e. CC")
s.d("bc", "nn0cnd", "b", "B e. CC")
s.c0("one", "ax-1cn", "", "1 e. CC")
s.d("e1", "add32d", "ac one bc", "( ( A + 1 ) + B ) = ( ( A + B ) + 1 )")
s.d("e2", "addassd", "ac bc one", "( ( A + B ) + 1 ) = ( A + ( B + 1 ) )")
s.d("e3", "eqtrd", "e1 e2", "( ( A + 1 ) + B ) = ( A + ( B + 1 ) )")
s.d("e4", "oveq1d", "e3",
    "( ( ( A + 1 ) + B ) + 1 ) = ( ( A + ( B + 1 ) ) + 1 )")
s.d("e5", "oveq1d", "e4", f"{K} = {K2}")
s.d("k1", "nn0addcld", "a1 b", "( ( A + 1 ) + B ) e. NN0")
s.cl("k2", "peano2nn0", "k1", "( ( ( A + 1 ) + B ) + 1 ) e. NN0")
s.c0("two", "2z", "", "2 e. ZZ")
s.cl("k", "bccl", "k2 two", f"{K} e. NN0")
s.d("kc", "nn0cnd", "k", f"{K} e. CC")
s.d("f1", "oveq1d", "v1",
    f"( {P('( A + 1 )', 'B')} + 1 ) = ( ( {K} + B ) + 1 )")
s.d("f2", "addassd", "kc bc one",
    f"( ( {K} + B ) + 1 ) = ( {K} + ( B + 1 ) )")
s.d("f3", "oveq1d", "e5", f"( {K} + ( B + 1 ) ) = ( {K2} + ( B + 1 ) )")
s.d("f4", "eqtrd", "f1 f2",
    f"( {P('( A + 1 )', 'B')} + 1 ) = ( {K} + ( B + 1 ) )")
s.d("f5", "eqtrd", "f4 f3",
    f"( {P('( A + 1 )', 'B')} + 1 ) = ( {K2} + ( B + 1 ) )")
s.d("q", "eqtr4d", "f5 v2",
    f"( {P('( A + 1 )', 'B')} + 1 ) = {P('A', '( B + 1 )')}")
ncpairsuc = thm(
    "ncpairsuc",
    "The successor of the pair of ` ( A + 1 ) ` and ` B ` is the pair of "
    "` A ` and ` ( B + 1 ) ` :  the pairing function walks down a diagonal.",
    f"( {AB} -> ( {P('( A + 1 )', 'B')} + 1 ) = {P('A', '( B + 1 )')} )",
    s.steps)

# ncpair0suc
s = B("B e. NN0")
B1 = "( B + 1 )"
TB = "( ( B + 1 ) _C 2 )"
TB1 = "( ( ( B + 1 ) + 1 ) _C 2 )"
s.c0("z", "0nn0", "", "0 e. NN0")
s.d("b", "id", "", "B e. NN0")
s.cl("v1", "ncpairval", "z b",
     f"{P('0', 'B')} = ( ( ( ( 0 + B ) + 1 ) _C 2 ) + B )")
s.d("bc", "nn0cnd", "b", "B e. CC")
s.cl("al", "addlid", "bc", "( 0 + B ) = B")
s.d("a2", "oveq1d", "al", f"( ( 0 + B ) + 1 ) = {B1}")
s.d("a3", "oveq1d", "a2", f"( ( ( 0 + B ) + 1 ) _C 2 ) = {TB}")
s.d("a4", "oveq1d", "a3",
    f"( ( ( ( 0 + B ) + 1 ) _C 2 ) + B ) = ( {TB} + B )")
s.d("w1", "eqtrd", "v1 a4", f"{P('0', 'B')} = ( {TB} + B )")
s.d("w2", "oveq1d", "w1", f"( {P('0', 'B')} + 1 ) = ( ( {TB} + B ) + 1 )")
s.cl("b1", "peano2nn0", "b", f"{B1} e. NN0")
s.c0("two", "2z", "", "2 e. ZZ")
s.cl("t", "bccl", "b1 two", f"{TB} e. NN0")
s.d("tc", "nn0cnd", "t", f"{TB} e. CC")
s.c0("one", "ax-1cn", "", "1 e. CC")
s.d("w3", "addassd", "tc bc one",
    f"( ( {TB} + B ) + 1 ) = ( {TB} + {B1} )")
s.cl("tr", "ncpairtri", "b1", f"{TB1} = ( {TB} + {B1} )")
s.d("w4", "eqtrd", "w2 w3", f"( {P('0', 'B')} + 1 ) = ( {TB} + {B1} )")
s.d("w5", "eqtr4d", "w4 tr", f"( {P('0', 'B')} + 1 ) = {TB1}")
s.cl("v2", "ncpairval", "b1 z",
     f"{P(B1, '0')} = ( ( ( ( {B1} + 0 ) + 1 ) _C 2 ) + 0 )")
s.d("b1c", "nn0cnd", "b1", f"{B1} e. CC")
s.cl("r1", "addrid", "b1c", f"( {B1} + 0 ) = {B1}")
s.d("r2", "oveq1d", "r1", f"( ( {B1} + 0 ) + 1 ) = ( {B1} + 1 )")
s.d("r3", "oveq1d", "r2", f"( ( ( {B1} + 0 ) + 1 ) _C 2 ) = {TB1}")
s.d("r4", "oveq1d", "r3",
    f"( ( ( ( {B1} + 0 ) + 1 ) _C 2 ) + 0 ) = ( {TB1} + 0 )")
s.cl("b2", "peano2nn0", "b1", f"( {B1} + 1 ) e. NN0")
s.cl("u", "bccl", "b2 two", f"{TB1} e. NN0")
s.d("uc", "nn0cnd", "u", f"{TB1} e. CC")
s.cl("r5", "addrid", "uc", f"( {TB1} + 0 ) = {TB1}")
s.d("r6", "eqtrd", "v2 r4", f"{P(B1, '0')} = ( {TB1} + 0 )")
s.d("r7", "eqtrd", "r6 r5", f"{P(B1, '0')} = {TB1}")
s.d("q", "eqtr4d", "w5 r7", f"( {P('0', 'B')} + 1 ) = {P(B1, '0')}")
ncpair0suc = thm(
    "ncpair0suc",
    "The successor of the pair of zero and ` B ` is the pair of "
    "` ( B + 1 ) ` and zero:  the pairing function moves to the next "
    "diagonal.",
    f"( B e. NN0 -> ( {P('0', 'B')} + 1 ) = {P(B1, '0')} )", s.steps)

# ncpairp1rn
C1 = f"( {AB} /\\ A e. NN )"
C2 = f"( {AB} /\\ A = 0 )"
RN = "ran NCPair"
s = B(AB)
s.raw("f", "ncpairf", "")
s.raw("fnj", "ffn", "", f"|- ( NCPair : {XP} --> NN0 -> NCPair Fn {XP} )")
s.raw("fni", "ax-mp", "f fnj")
s.d("fn1", "a1i", "fni", f"NCPair Fn {XP}", C1)
s.d("fn2", "a1i", "fni", f"NCPair Fn {XP}", C2)
s.ctx = C1
s.d("an", "simpr", "", "A e. NN")
s.cl("am", "nnm1nn0", "an", "( A - 1 ) e. NN0")
s.d("b", "simplr", "", "B e. NN0")
s.cl("b1", "peano2nn0", "b", "( B + 1 ) e. NN0")
s.cl("su", "ncpairsuc", "am b", f"( {P('( ( A - 1 ) + 1 )', 'B')} + 1 ) = "
     f"{P('( A - 1 )', '( B + 1 )')}")
s.cl("acn", "nncn", "an", "A e. CC")
s.cl("np", "npcan1", "acn", "( ( A - 1 ) + 1 ) = A")
s.d("o1", "oveq1d", "np", f"{P('( ( A - 1 ) + 1 )', 'B')} = {P('A', 'B')}")
s.d("o2", "oveq1d", "o1", f"( {P('( ( A - 1 ) + 1 )', 'B')} + 1 ) = "
    f"( {P('A', 'B')} + 1 )")
s.d("e", "eqtr3d", "o2 su",
    f"( {P('A', 'B')} + 1 ) = {P('( A - 1 )', '( B + 1 )')}")
s.cl("r", "fnovrn", "fn1 am b1", f"{P('( A - 1 )', '( B + 1 )')} e. {RN}")
s.d("c1", "eqeltrd", "e r", f"( {P('A', 'B')} + 1 ) e. {RN}")
s.ctx = C2
s.d("a0", "simpr", "", "A = 0")
s.d("p1", "oveq1d", "a0", f"{P('A', 'B')} = {P('0', 'B')}")
s.d("p2", "oveq1d", "p1", f"( {P('A', 'B')} + 1 ) = ( {P('0', 'B')} + 1 )")
s.d("bb", "simplr", "", "B e. NN0")
s.cl("sb", "ncpair0suc", "bb", f"( {P('0', 'B')} + 1 ) = {P(B1, '0')}")
s.d("e2", "eqtrd", "p2 sb", f"( {P('A', 'B')} + 1 ) = {P(B1, '0')}")
s.cl("bb1", "peano2nn0", "bb", "( B + 1 ) e. NN0")
s.c0("z", "0nn0", "", "0 e. NN0")
s.cl("r2", "fnovrn", "fn2 bb1 z", f"{P(B1, '0')} e. {RN}")
s.d("c2", "eqeltrd", "e2 r2", f"( {P('A', 'B')} + 1 ) e. {RN}")
s.ctx = AB
s.d("a", "simpl", "", "A e. NN0")
s.raw("el", "elnn0", "", "|- ( A e. NN0 <-> ( A e. NN \\/ A = 0 ) )")
s.d("o", "sylib", "a el", "( A e. NN \\/ A = 0 )")
s.d("q", "mpjaodan", "c1 c2 o", f"( {P('A', 'B')} + 1 ) e. {RN}")
ncpairp1rn = thm(
    "ncpairp1rn",
    "The successor of a pair is again a pair, by ~ ncpairsuc and "
    "~ ncpair0suc .  Lemma for ~ ncpairrn .",
    f"( {AB} -> ( {P('A', 'B')} + 1 ) e. {RN} )", s.steps)

# ncpairrn
s = B(AB)
for nm, v in [("h0", "0"), ("hy", "y"), ("h1", "( y + 1 )"), ("hn", "n")]:
    s.raw(nm, "eleq1", "", f"|- ( x = {v} -> ( x e. {RN} <-> {v} e. {RN} ) )")
s.raw("f", "ncpairf", "")
s.raw("fnj", "ffn", "", f"|- ( NCPair : {XP} --> NN0 -> NCPair Fn {XP} )")
s.raw("fni", "ax-mp", "f fnj")
s.raw("z", "0nn0", "")
s.raw("bri", "fnovrn", "", f"|- ( ( NCPair Fn {XP} /\\ 0 e. NN0 /\\ "
      f"0 e. NN0 ) -> {P('0', '0')} e. {RN} )")
s.raw("br", "mp3an", "fni z z bri")
s.raw("b00", "ncpair00", "")
s.raw("base", "eqeltrri", "b00 br")
s.raw("ovi", "ovelrn", "", f"|- ( NCPair Fn {XP} -> ( y e. {RN} <-> "
      f"E. a e. NN0 E. b e. NN0 y = {P('a', 'b')} ) )")
s.raw("ov", "ax-mp", "fni ovi")
s.raw("ov2", "biimpi", "ov")
s.raw("lem", "ncpairp1rn", "", f"|- ( ( a e. NN0 /\\ b e. NN0 ) -> "
      f"( {P('a', 'b')} + 1 ) e. {RN} )")
s.raw("eq", "oveq1", "", f"|- ( y = {P('a', 'b')} -> ( y + 1 ) = "
      f"( {P('a', 'b')} + 1 ) )")
s.raw("eqe", "eleq1d", "eq", f"|- ( y = {P('a', 'b')} -> ( ( y + 1 ) e. "
      f"{RN} <-> ( {P('a', 'b')} + 1 ) e. {RN} ) )")
s.raw("im", "syl5ibrcom", "lem eqe")
s.raw("rx", "rexlimivv", "im")
s.raw("st0", "syl", "ov2 rx")
s.raw("st", "a1i", "st0", f"|- ( y e. NN0 -> ( y e. {RN} -> ( y + 1 ) e. "
      f"{RN} ) )")
s.raw("ind", "nn0ind", "h0 hy h1 hn base st")
s.raw("ss", "ssriv", "ind")
s.raw("frj", "frn", "", f"|- ( NCPair : {XP} --> NN0 -> {RN} C_ NN0 )")
s.raw("fr", "ax-mp", "f frj")
s.raw("q", "eqssi", "fr ss")
ncpairrn = thm(
    "ncpairrn",
    "Every nonnegative integer is a pair:  the range of the Cantor pairing "
    "function is ` NN0 ` .  Proved by induction with ~ ncpairp1rn .",
    f"{RN} = NN0", s.steps, ["$d a b n x y $."])

# ncpairfo
s = B(AB)
s.raw("f", "ncpairf", "")
s.raw("r", "ncpairrn", "")
s.raw("d", "dffo2", "", f"|- ( NCPair : {XP} -onto-> NN0 <-> "
      f"( NCPair : {XP} --> NN0 /\\ {RN} = NN0 ) )")
s.raw("q", "mpbir2an", "f r d")
ncpairfo = thm(
    "ncpairfo", "The Cantor pairing function is onto ` NN0 ` .",
    f"NCPair : {XP} -onto-> NN0", s.steps)

# ncpairltsum
CD = "( C e. NN0 /\\ D e. NN0 )"
S = "( A + B )"
TT = "( C + D )"
L = f"( {AB} /\\ {CD} /\\ {S} < {TT} )"
s = B(L)
s.d("a", "simp1l", "", "A e. NN0")
s.d("b", "simp1r", "", "B e. NN0")
s.d("c", "simp2l", "", "C e. NN0")
s.d("d", "simp2r", "", "D e. NN0")
s.d("lt", "simp3", "", f"{S} < {TT}")
s.d("s", "nn0addcld", "a b", f"{S} e. NN0")
s.d("t", "nn0addcld", "c d", f"{TT} e. NN0")
s.cl("vab", "ncpairval", "a b", f"{P('A', 'B')} = ( {T(S)} + B )")
s.cl("vcd", "ncpairval", "c d", f"{P('C', 'D')} = ( {T(TT)} + D )")
S1 = f"( {S} + 1 )"
s.cl("s1", "peano2nn0", "s", f"{S1} e. NN0")
s.cl("t1", "peano2nn0", "t", f"( {TT} + 1 ) e. NN0")
s.cl("s2", "peano2nn0", "s1", f"( {S1} + 1 ) e. NN0")
s.c0("two", "2z", "", "2 e. ZZ")
s.cl("ts", "bccl", "s1 two", f"{T(S)} e. NN0")
s.cl("tt", "bccl", "t1 two", f"{T(TT)} e. NN0")
s.cl("ts1", "bccl", "s2 two", f"{T(S1)} e. NN0")
s.d("bR", "nn0red", "b", "B e. RR")
s.d("dR", "nn0red", "d", "D e. RR")
s.d("s1R", "nn0red", "s1", f"{S1} e. RR")
s.d("tsR", "nn0red", "ts", f"{T(S)} e. RR")
s.d("ttR", "nn0red", "tt", f"{T(TT)} e. RR")
s.d("ts1R", "nn0red", "ts1", f"{T(S1)} e. RR")
s.cl("bles", "nn0addge2", "bR a", f"B <_ {S}")
s.cl("lpi", "nn0leltp1", "b s", f"( B <_ {S} <-> B < {S1} )")
s.d("blt", "mpbid", "bles lpi", f"B < {S1}")
s.d("l1i", "ltadd2d", "bR s1R tsR",
    f"( B < {S1} <-> ( {T(S)} + B ) < ( {T(S)} + {S1} ) )")
s.d("l1", "mpbid", "blt l1i", f"( {T(S)} + B ) < ( {T(S)} + {S1} )")
s.cl("tri", "ncpairtri", "s1", f"{T(S1)} = ( {T(S)} + {S1} )")
s.d("l2", "breqtrrd", "l1 tri", f"( {T(S)} + B ) < {T(S1)}")
s.cl("lpt", "nn0ltp1le", "s t", f"( {S} < {TT} <-> {S1} <_ {TT} )")
s.d("le1", "mpbid", "lt lpt", f"{S1} <_ {TT}")
s.cl("mono", "ncpairtrile", "s1 t le1", f"{T(S1)} <_ {T(TT)}")
s.cl("le2", "nn0addge1", "ttR d", f"{T(TT)} <_ ( {T(TT)} + D )")
s.d("xR", "readdcld", "tsR bR", f"( {T(S)} + B ) e. RR")
s.d("yR", "readdcld", "ttR dR", f"( {T(TT)} + D ) e. RR")
s.d("l3", "ltletrd", "xR ts1R ttR l2 mono", f"( {T(S)} + B ) < {T(TT)}")
s.d("l4", "ltletrd", "xR ttR yR l3 le2",
    f"( {T(S)} + B ) < ( {T(TT)} + D )")
s.d("l5", "eqbrtrd", "vab l4", f"{P('A', 'B')} < ( {T(TT)} + D )")
s.d("q", "breqtrrd", "l5 vcd", f"{P('A', 'B')} < {P('C', 'D')}")
ncpairltsum = thm(
    "ncpairltsum",
    "A pair with a smaller sum of components is smaller:  the Cantor "
    "pairing function enumerates the diagonals in order.",
    f"( {L} -> {P('A', 'B')} < {P('C', 'D')} )", s.steps)

# ncpair11
Q = f"( {AB} /\\ {CD} )"
E = f"{P('A', 'B')} = {P('C', 'D')}"
s = B(Q)
s.ctx = f"( {Q} /\\ {S} < {TT} )"
s.d("ab1", "simpll", "", AB)
s.d("cd1", "simplr", "", CD)
s.d("lt1", "simpr", "", f"{S} < {TT}")
s.cl("x1", "ncpairltsum", "ab1 cd1 lt1", f"{P('A', 'B')} < {P('C', 'D')}")
s.cl("p1", "ncpaircl", "ab1", f"{P('A', 'B')} e. NN0")
s.d("p1R", "nn0red", "p1", f"{P('A', 'B')} e. RR")
s.d("ne1", "ltned", "p1R x1", f"{P('A', 'B')} =/= {P('C', 'D')}")
s.d("ex1", "ex", "ne1", f"( {S} < {TT} -> {P('A', 'B')} =/= "
    f"{P('C', 'D')} )", Q)
s.d("n1", "necon2bd", "ex1", f"( {E} -> -. {S} < {TT} )", Q)
s.ctx = f"( {Q} /\\ {TT} < {S} )"
s.d("ab2", "simpll", "", AB)
s.d("cd2", "simplr", "", CD)
s.d("lt2", "simpr", "", f"{TT} < {S}")
s.cl("x2", "ncpairltsum", "cd2 ab2 lt2", f"{P('C', 'D')} < {P('A', 'B')}")
s.cl("p2", "ncpaircl", "cd2", f"{P('C', 'D')} e. NN0")
s.d("p2R", "nn0red", "p2", f"{P('C', 'D')} e. RR")
s.d("ne2", "ltned", "p2R x2", f"{P('C', 'D')} =/= {P('A', 'B')}")
s.d("ne3", "necomd", "ne2", f"{P('A', 'B')} =/= {P('C', 'D')}")
s.d("ex2", "ex", "ne3", f"( {TT} < {S} -> {P('A', 'B')} =/= "
    f"{P('C', 'D')} )", Q)
s.d("n2", "necon2bd", "ex2", f"( {E} -> -. {TT} < {S} )", Q)
s.ctx = f"( {Q} /\\ {E} )"
s.d("m1", "imp", "n1", f"-. {S} < {TT}")
s.d("m2", "imp", "n2", f"-. {TT} < {S}")
s.d("a", "simplll", "", "A e. NN0")
s.d("b", "simpllr", "", "B e. NN0")
s.d("c", "simplrl", "", "C e. NN0")
s.d("d", "simplrr", "", "D e. NN0")
s.d("e", "simpr", "", E)
s.d("s", "nn0addcld", "a b", f"{S} e. NN0")
s.d("t", "nn0addcld", "c d", f"{TT} e. NN0")
s.d("sR", "nn0red", "s", f"{S} e. RR")
s.d("tR", "nn0red", "t", f"{TT} e. RR")
s.cl("tri3", "lttri3", "sR tR",
     f"( {S} = {TT} <-> ( -. {S} < {TT} /\\ -. {TT} < {S} ) )")
s.d("st", "mpbir2and", "m1 m2 tri3", f"{S} = {TT}")
s.d("st1", "oveq1d", "st", f"( {S} + 1 ) = ( {TT} + 1 )")
s.d("st2", "oveq1d", "st1", f"{T(S)} = {T(TT)}")
s.cl("vab", "ncpairval", "a b", f"{P('A', 'B')} = ( {T(S)} + B )")
s.cl("vcd", "ncpairval", "c d", f"{P('C', 'D')} = ( {T(TT)} + D )")
s.d("w1", "eqtr3d", "vab e", f"( {T(S)} + B ) = {P('C', 'D')}")
s.d("w2", "eqtrd", "w1 vcd", f"( {T(S)} + B ) = ( {T(TT)} + D )")
s.d("w3", "oveq1d", "st2", f"( {T(S)} + D ) = ( {T(TT)} + D )")
s.d("w4", "eqtr4d", "w2 w3", f"( {T(S)} + B ) = ( {T(S)} + D )")
s.cl("s1", "peano2nn0", "s", f"( {S} + 1 ) e. NN0")
s.c0("two", "2z", "", "2 e. ZZ")
s.cl("ts", "bccl", "s1 two", f"{T(S)} e. NN0")
s.d("tsc", "nn0cnd", "ts", f"{T(S)} e. CC")
for v in "ABCD":
    s.d(v.lower() + "c", "nn0cnd", v.lower(), f"{v} e. CC")
s.d("can", "addcand", "tsc bc dc",
    f"( ( {T(S)} + B ) = ( {T(S)} + D ) <-> B = D )")
s.d("bd", "mpbid", "w4 can", "B = D")
s.d("w5", "oveq2d", "bd", "( C + B ) = ( C + D )")
s.d("w6", "eqtr4d", "st w5", "( A + B ) = ( C + B )")
s.d("can2", "addcan2d", "ac cc bc", "( ( A + B ) = ( C + B ) <-> A = C )")
s.d("acq", "mpbid", "w6 can2", "A = C")
s.d("j", "jca", "acq bd", "( A = C /\\ B = D )")
s.ctx = Q
s.d("f", "ex", "j", f"( {E} -> ( A = C /\\ B = D ) )")
s.raw("ri", "oveq12", "", f"|- ( ( A = C /\\ B = D ) -> {E} )")
s.d("r", "a1i", "ri", f"( ( A = C /\\ B = D ) -> {E} )")
s.d("q", "impbid", "f r", f"( {E} <-> ( A = C /\\ B = D ) )")
ncpair11 = thm(
    "ncpair11",
    "The Cantor pairing function is one-to-one:  two pairs are equal "
    "exactly when their components are equal.",
    f"( {Q} -> ( {E} <-> ( A = C /\\ B = D ) ) )", s.steps)

# ncpairf1
s = B(AB)
RS = "( ( r e. NN0 /\\ s e. NN0 ) /\\ ( t e. NN0 /\\ u e. NN0 ) )"
E2 = f"{P('r', 's')} = {P('t', 'u')}"
s.raw("i", "ncpair11", "", f"|- ( {RS} -> ( {E2} <-> "
      "( r = t /\\ s = u ) ) )")
s.raw("j", "biimpd", "i")
s.raw("k", "ralrimivva", "j")
s.raw("l", "rgen2", "k")
s.raw("f", "ncpairf", "")
s.raw("d", "f1opr", "", f"|- ( NCPair : {XP} -1-1-> NN0 <-> ( NCPair : "
      f"{XP} --> NN0 /\\ A. r e. NN0 A. s e. NN0 A. t e. NN0 A. u e. NN0 "
      f"( {E2} -> ( r = t /\\ s = u ) ) ) )")
s.raw("q", "mpbir2an", "f l d")
ncpairf1 = thm(
    "ncpairf1", "The Cantor pairing function is one-to-one.",
    f"NCPair : {XP} -1-1-> NN0", s.steps, ["$d r s t u $."])

# ncpairf1o
s = B(AB)
s.raw("f", "ncpairf1", "")
s.raw("o", "ncpairfo", "")
s.raw("d", "df-f1o", "", f"|- ( NCPair : {XP} -1-1-onto-> NN0 <-> "
      f"( NCPair : {XP} -1-1-> NN0 /\\ NCPair : {XP} -onto-> NN0 ) )")
s.raw("q", "mpbir2an", "f o d")
ncpairf1o = thm(
    "ncpairf1o",
    "The Cantor pairing function is a bijection from pairs of nonnegative "
    "integers onto the nonnegative integers.",
    f"NCPair : {XP} -1-1-onto-> NN0", s.steps)

# ncpaircnv
s = B(AB)
s.raw("f", "ncpairf1o", "")
s.raw("i", "f1ocnv", "", f"|- ( NCPair : {XP} -1-1-onto-> NN0 -> "
      f"{CNV} : NN0 -1-1-onto-> {XP} )")
s.raw("q", "ax-mp", "f i")
ncpaircnv = thm(
    "ncpaircnv", "The converse of the Cantor pairing function is a "
    "bijection from ` NN0 ` onto pairs.",
    f"{CNV} : NN0 -1-1-onto-> {XP}", s.steps)


def cnvsteps(s):
    """Raw steps ending in ` g ` : the converse maps NN0 into pairs."""
    s.raw("cv", "ncpaircnv", "")
    s.raw("gi", "f1of", "", f"|- ( {CNV} : NN0 -1-1-onto-> {XP} -> "
          f"{CNV} : NN0 --> {XP} )")
    s.raw("g", "ax-mp", "cv gi")


GF = f"{CNV} : NN0 --> {XP}"
ncf = {}
for k, nm in [("1st", "first"), ("2nd", "second")]:
    NC = f"NC{k}"
    res = f"( {k} |` {XP} )"
    s = B(AB)
    cnvsteps(s)
    s.raw("r", f"f{k}res", "", f"|- {res} : {XP} --> NN0")
    s.raw("coi", "fco", "", f"|- ( ( {res} : {XP} --> NN0 /\\ {GF} ) -> "
          f"( {res} o. {CNV} ) : NN0 --> NN0 )")
    s.raw("co", "mp2an", "r g coi")
    s.raw("rni", "frn", "", f"|- ( {GF} -> ran {CNV} C_ {XP} )")
    s.raw("rn", "ax-mp", "g rni")
    s.raw("cri", "cores", "", f"|- ( ran {CNV} C_ {XP} -> "
          f"( {res} o. {CNV} ) = ( {k} o. {CNV} ) )")
    s.raw("cr", "ax-mp", "rn cri")
    s.raw("df", f"df-nc{k}", "")
    s.raw("e", "eqtr4i", "cr df")
    s.raw("fe", "feq1i", "e", f"|- ( ( {res} o. {CNV} ) : NN0 --> NN0 <-> "
          f"{NC} : NN0 --> NN0 )")
    s.raw("q", "mpbi", "co fe")
    ncf[k + "f"] = thm(
        f"nc{k}f", f"The {nm} component of an unpaired number is a "
        "nonnegative integer.", f"{NC} : NN0 --> NN0", s.steps)
    s = B(AB)
    s.raw("f", f"nc{k}f", "")
    s.raw("i", "ffvelcdm", "", f"|- ( ( {NC} : NN0 --> NN0 /\\ N e. NN0 ) "
          f"-> ( {NC} ` N ) e. NN0 )")
    s.raw("q", "mpan", "f i")
    ncf[k + "cl"] = thm(
        f"nc{k}cl", f"Closure of the {nm} component of an unpaired number.",
        f"( N e. NN0 -> ( {NC} ` N ) e. NN0 )", s.steps)
    s = B(AB)
    s.raw("df", f"df-nc{k}", "")
    s.raw("e", "fveq1i", "df", f"|- ( {NC} ` N ) = ( ( {k} o. {CNV} ) ` N )")
    cnvsteps(s)
    s.raw("i", "fvco3", "", f"|- ( ( {GF} /\\ N e. NN0 ) -> "
          f"( ( {k} o. {CNV} ) ` N ) = ( {k} ` ( {CNV} ` N ) ) )")
    s.raw("v", "mpan", "g i")
    s.raw("q", "eqtrid", "e v")
    ncf[k + "val"] = thm(
        f"nc{k}val", f"Value of the {nm} component of an unpaired number, "
        f"see ~ df-nc{k} .",
        f"( N e. NN0 -> ( {NC} ` N ) = ( {k} ` ( {CNV} ` N ) ) )", s.steps)
    s = B(AB)
    PAB = P("A", "B")
    s.d("c", "ncpaircl", "", f"{PAB} e. NN0")
    s.cl("v", f"nc{k}val", "c",
         f"( {NC} ` {PAB} ) = ( {k} ` ( {CNV} ` {PAB} ) )")
    s.raw("ov", "df-ov", "", f"|- {PAB} = ( NCPair ` <. A , B >. )")
    s.raw("ov2", "fveq2i", "ov", f"|- ( {CNV} ` {PAB} ) = "
          f"( {CNV} ` ( NCPair ` <. A , B >. ) )")
    s.d("op", "opelxpi", "", f"<. A , B >. e. {XP}")
    s.c0("fo", "ncpairf1o", "", f"NCPair : {XP} -1-1-onto-> NN0")
    s.cl("inv", "f1ocnvfv1", "fo op",
         f"( {CNV} ` ( NCPair ` <. A , B >. ) ) = <. A , B >.")
    s.d("inv2", "eqtrid", "ov2 inv", f"( {CNV} ` {PAB} ) = <. A , B >.")
    s.d("f", "fveq2d", "inv2",
        f"( {k} ` ( {CNV} ` {PAB} ) ) = ( {k} ` <. A , B >. )")
    comp = "A" if k == "1st" else "B"
    s.d("o", f"op{k}g", "", f"( {k} ` <. A , B >. ) = {comp}")
    s.d("e1", "eqtrd", "v f", f"( {NC} ` {PAB} ) = ( {k} ` <. A , B >. )")
    s.d("q", "eqtrd", "e1 o", f"( {NC} ` {PAB} ) = {comp}")
    ncf[k + "pair"] = thm(
        f"nc{k}pair", f"The {nm} component of a pair.",
        f"( {AB} -> ( {NC} ` {PAB} ) = {comp} )", s.steps)

# ncpair1st2nd
s = B("N e. NN0")
GN = f"( {CNV} ` N )"
G1 = f"( 1st ` {GN} )"
G2 = f"( 2nd ` {GN} )"
LHS = P("( NC1st ` N )", "( NC2nd ` N )")
cnvsteps(s)
s.d("gg", "a1i", "g", GF)
s.d("n", "id", "", "N e. NN0")
s.cl("gn", "ffvelcdm", "gg n", f"{GN} e. {XP}")
s.cl("o12", "1st2nd2", "gn", f"{GN} = <. {G1} , {G2} >.")
s.d("v1", "nc1stval", "", f"( NC1st ` N ) = {G1}")
s.d("v2", "nc2ndval", "", f"( NC2nd ` N ) = {G2}")
s.d("o", "oveq12d", "v1 v2", f"{LHS} = {P(G1, G2)}")
s.raw("dov", "df-ov", "", f"|- {P(G1, G2)} = ( NCPair ` <. {G1} , {G2} >. )")
s.d("o2", "eqtrdi", "o dov", f"{LHS} = ( NCPair ` <. {G1} , {G2} >. )")
s.d("f", "fveq2d", "o12",
    f"( NCPair ` {GN} ) = ( NCPair ` <. {G1} , {G2} >. )")
s.d("o3", "eqtr4d", "o2 f", f"{LHS} = ( NCPair ` {GN} )")
s.c0("fo", "ncpairf1o", "", f"NCPair : {XP} -1-1-onto-> NN0")
s.cl("fv2", "f1ocnvfv2", "fo n", f"( NCPair ` {GN} ) = N")
s.d("q", "eqtrd", "o3 fv2", f"{LHS} = N")
ncpair1st2nd = thm(
    "ncpair1st2nd",
    "A nonnegative integer is the pair of its two components.",
    f"( N e. NN0 -> {LHS} = N )", s.steps)

# ncpairaddle
s = B(AB)
s.d("a", "simpl", "", "A e. NN0")
s.d("b", "simpr", "", "B e. NN0")
s.d("s", "nn0addcld", "a b", f"{S} e. NN0")
s.c0("two", "2z", "", "2 e. ZZ")
s.cl("sc", "bccl", "s two", f"( {S} _C 2 ) e. NN0")
s.d("sR", "nn0red", "s", f"{S} e. RR")
s.d("bR", "nn0red", "b", "B e. RR")
s.cl("g", "nn0addge2", "sR sc", f"{S} <_ ( ( {S} _C 2 ) + {S} )")
s.cl("tri", "ncpairtri", "s", f"{T(S)} = ( ( {S} _C 2 ) + {S} )")
s.d("g2", "breqtrrd", "g tri", f"{S} <_ {T(S)}")
s.cl("s1", "peano2nn0", "s", f"( {S} + 1 ) e. NN0")
s.cl("ts", "bccl", "s1 two", f"{T(S)} e. NN0")
s.d("tsR", "nn0red", "ts", f"{T(S)} e. RR")
s.cl("g3", "nn0addge1", "tsR b", f"{T(S)} <_ ( {T(S)} + B )")
s.d("yR", "readdcld", "tsR bR", f"( {T(S)} + B ) e. RR")
s.d("l", "letrd", "sR tsR yR g2 g3", f"{S} <_ ( {T(S)} + B )")
s.d("v", "ncpairval", "", f"{P('A', 'B')} = ( {T(S)} + B )")
s.d("q", "breqtrrd", "l v", f"{S} <_ {P('A', 'B')}")
ncpairaddle = thm(
    "ncpairaddle", "The sum of the components is at most the pair.",
    f"( {AB} -> {S} <_ {P('A', 'B')} )", s.steps)

ge = {}
for nm, v in [("ncpairge1", "A"), ("ncpairge2", "B")]:
    s = B(AB)
    s.d("a", "simpl", "", "A e. NN0")
    s.d("b", "simpr", "", "B e. NN0")
    s.d("vR", "nn0red", v.lower(), f"{v} e. RR")
    if v == "A":
        s.cl("g", "nn0addge1", "vR b", f"A <_ {S}")
    else:
        s.cl("g", "nn0addge2", "vR a", f"B <_ {S}")
    s.d("l", "ncpairaddle", "", f"{S} <_ {P('A', 'B')}")
    s.d("s", "nn0addcld", "a b", f"{S} e. NN0")
    s.d("sR", "nn0red", "s", f"{S} e. RR")
    s.d("p", "ncpaircl", "", f"{P('A', 'B')} e. NN0")
    s.d("pR", "nn0red", "p", f"{P('A', 'B')} e. RR")
    s.d("q", "letrd", "vR sR pR g l", f"{v} <_ {P('A', 'B')}")
    ge[nm] = thm(
        nm, f"The {'first' if v == 'A' else 'second'} component is at most "
        "the pair.", f"( {AB} -> {v} <_ {P('A', 'B')} )", s.steps)

le = {}
for k, g in [("1st", "ncpairge1"), ("2nd", "ncpairge2")]:
    s = B("N e. NN0")
    s.d("c1", "nc1stcl", "", "( NC1st ` N ) e. NN0")
    s.d("c2", "nc2ndcl", "", "( NC2nd ` N ) e. NN0")
    s.cl("g", g, "c1 c2", f"( NC{k} ` N ) <_ {LHS}")
    s.d("e", "ncpair1st2nd", "", f"{LHS} = N")
    s.d("q", "breqtrd", "g e", f"( NC{k} ` N ) <_ N")
    le[k] = thm(
        f"nc{k}le", f"The {'first' if k == '1st' else 'second'} component "
        "of an unpaired number is at most the number.",
        f"( N e. NN0 -> ( NC{k} ` N ) <_ N )", s.steps)

# ncpairlt1, ncpairlt2
ABC = "( A e. NN0 /\\ B e. NN0 /\\ C e. NN0 )"
lts = {}
for nm, x, y in [("ncpairlt1", "A", "B"), ("ncpairlt2", "B", "A")]:
    lo = P("A", "B")
    hi = P("C", "B") if x == "A" else P("A", "C")
    s = B(f"( {ABC} /\\ {x} < C )")
    s.d("a", "simpl1", "", "A e. NN0")
    s.d("b", "simpl2", "", "B e. NN0")
    s.d("c", "simpl3", "", "C e. NN0")
    s.d("lt", "simpr", "", f"{x} < C")
    s.d("ab", "jca", "a b", AB)
    for v in "ABC":
        s.d(v.lower() + "R", "nn0red", v.lower(), f"{v} e. RR")
    if x == "A":
        s.d("cb", "jca", "c b", "( C e. NN0 /\\ B e. NN0 )")
        s.d("i", "ltadd1d", "aR cR bR",
            "( A < C <-> ( A + B ) < ( C + B ) )")
        s.d("l", "mpbid", "lt i", "( A + B ) < ( C + B )")
        s.cl("x", "ncpairltsum", "ab cb l", f"{lo} < {hi}")
    else:
        s.d("ac", "jca", "a c", "( A e. NN0 /\\ C e. NN0 )")
        s.d("i", "ltadd2d", "bR cR aR",
            "( B < C <-> ( A + B ) < ( A + C ) )")
        s.d("l", "mpbid", "lt i", "( A + B ) < ( A + C )")
        s.cl("x", "ncpairltsum", "ab ac l", f"{lo} < {hi}")
    s.d("q", "ex", "x", f"( {x} < C -> {lo} < {hi} )", ABC)
    lts[nm] = thm(
        nm, "The Cantor pairing function is strictly increasing in its "
        f"{'first' if x == 'A' else 'second'} argument.",
        f"( {ABC} -> ( {x} < C -> {lo} < {hi} ) )", s.steps)

z0 = {}
for k in ["1st", "2nd"]:
    s = B(AB)
    s.raw("z", "0nn0", "")
    s.raw("pi", f"nc{k}pair", "", f"|- ( ( 0 e. NN0 /\\ 0 e. NN0 ) -> "
          f"( NC{k} ` {P('0', '0')} ) = 0 )")
    s.raw("p", "mp2an", "z z pi")
    s.raw("e", "ncpair00", "")
    s.raw("f", "fveq2i", "e", f"|- ( NC{k} ` {P('0', '0')} ) = "
          f"( NC{k} ` 0 )")
    s.raw("q", "eqtr3i", "f p")
    z0[k] = thm(
        f"nc{k}0", f"The {'first' if k == '1st' else 'second'} component "
        "of zero is zero.", f"( NC{k} ` 0 ) = 0", s.steps)

# ncpaireq0
s = B(AB)
s.c0("z", "0nn0", "", "0 e. NN0")
s.d("zz", "jca", "z z", "( 0 e. NN0 /\\ 0 e. NN0 )")
s.d("ab", "id", "", AB)
s.cl("i", "ncpair11", "ab zz",
     f"( {P('A', 'B')} = {P('0', '0')} <-> ( A = 0 /\\ B = 0 ) )")
s.raw("e", "ncpair00", "")
s.raw("e2", "eqeq2i", "e",
      f"|- ( {P('A', 'B')} = {P('0', '0')} <-> {P('A', 'B')} = 0 )")
s.raw("q", "bitr3id", "e2 i")
ncpaireq0 = thm(
    "ncpaireq0", "A pair is zero exactly when both components are zero.",
    f"( {AB} -> ( {P('A', 'B')} = 0 <-> ( A = 0 /\\ B = 0 ) ) )", s.steps)

ALL = [ncpairval, ncpairf, ncpaircl, ncpairex, ncpair00, ncpairtri,
       ncpairtrile, ncpairsuc, ncpair0suc, ncpairp1rn, ncpairrn, ncpairfo,
       ncpairltsum, ncpair11, ncpairf1, ncpairf1o, ncpaircnv,
       ncf["1stf"], ncf["2ndf"], ncf["1stcl"], ncf["2ndcl"],
       ncf["1stval"], ncf["2ndval"], ncf["1stpair"], ncf["2ndpair"],
       ncpair1st2nd, ncpairaddle, ge["ncpairge1"], ge["ncpairge2"],
       le["1st"], le["2nd"], lts["ncpairlt1"], lts["ncpairlt2"],
       z0["1st"], z0["2nd"], ncpaireq0]
