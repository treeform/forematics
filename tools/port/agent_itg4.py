"""Integrals and measurable functions, fourth pass: set differences and
complements of the domain, bounds by a dominating function, intervals with
one closed end, cancelling adjacent directed integrals, the negation of an
integrable function, and absolute values and powers of measurable
functions, from Mathlib."""
from agent_itg import DX, DY, DA, DB, DVD, OXY, dmem, dibl, di

AUTHOR = "opus"
BOCH = "Mathlib.MeasureTheory.Integral.Bochner.Basic"
BSET = "Mathlib.MeasureTheory.Integral.Bochner.Set"
INTG = "Mathlib.MeasureTheory.Function.L1Space.Integrable"
IVL = "Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic"
BMET = "Mathlib.MeasureTheory.Constructions.BorelSpace.Metric"
GARI = "Mathlib.MeasureTheory.Group.Arithmetic"

PX = "( ph /\\ x e. A )"
MA = "( x e. A |-> B )"
YDV = ["$d x y $.", "$d y A $.", "$d y B $.", "$d y ph $."]
MDV = ["$d x A $.", "$d x ph $."] + YDV


def comp(g, gf, gcn, sub, extra=()):
    """Returns steps proving ( x e. A |-> T ) e. MblFn for the composition of
    the measurable ( x e. A |-> B ) with g.  gf is a step proving
    ( ph -> g = ( y e. CC |-> S ) ), gcn a step proving
    ( ph -> g e. ( CC -cn-> CC ) ), sub a step proving ( y = B -> S = T ).
    """
    return list(extra) + [
        ("f", "fmpttd", "b", f"|- ( ph -> {MA} : A --> CC )"),
        ("k0", "cncombf", "",
         f"|- ( ( {MA} e. MblFn /\\ {MA} : A --> CC /\\ "
         f"{g} e. ( CC -cn-> CC ) ) -> ( {g} o. {MA} ) e. MblFn )"),
        ("k", "syl3anc", f"m f {gcn} k0"),
        ("fe", "eqidd", "", f"|- ( ph -> {MA} = {MA} )"),
        ("co", "fmptco", f"b fe {gf} {sub}"),
        ("qed", "eqeltrrd", "co k"),
    ]


MBFH = [("b", f"|- ( {PX} -> B e. CC )"),
        ("m", f"|- ( ph -> {MA} e. MblFn )")]

mbfabs = dict(
    label="mbfabs", lean="Measurable.norm", module=BMET,
    text="The absolute value of a measurable function is measurable.  "
    "Compare ~ cncombf .",
    hyps=MBFH,
    concl="|- ( ph -> ( x e. A |-> ( abs ` B ) ) e. MblFn )",
    dvlines=MDV,
    steps=comp("abs", "ae", "a3", "sb", [
        ("r", "ax-resscn", ""),
        ("ss", "ssid", "", "|- CC C_ CC"),
        ("s0", "cncfss", "",
         "|- ( ( RR C_ CC /\\ CC C_ CC ) -> "
         "( CC -cn-> RR ) C_ ( CC -cn-> CC ) )"),
        ("s2", "mp2an", "r ss s0"),
        ("a1", "sseli", "s2",
         "|- ( abs e. ( CC -cn-> RR ) -> abs e. ( CC -cn-> CC ) )"),
        ("ac", "abscncf", ""),
        ("a2", "ax-mp", "ac a1"),
        ("a3", "a1i", "a2", "|- ( ph -> abs e. ( CC -cn-> CC ) )"),
        ("af0", "absf", ""),
        ("af", "a1i", "af0", "|- ( ph -> abs : CC --> RR )"),
        ("ae", "feqmptd", "af",
         "|- ( ph -> abs = ( y e. CC |-> ( abs ` y ) ) )"),
        ("sb", "fveq2", "", "|- ( y = B -> ( abs ` y ) = ( abs ` B ) )"),
    ]),
)

PW = "( y e. CC |-> ( y ^ N ) )"
mbfpow = dict(
    label="mbfpow", lean="Measurable.pow__const", module=GARI,
    text="A nonnegative integer power of a measurable function is "
    "measurable.",
    hyps=MBFH + [("n", "|- ( ph -> N e. NN0 )")],
    concl="|- ( ph -> ( x e. A |-> ( B ^ N ) ) e. MblFn )",
    dvlines=MDV + ["$d x N $.", "$d y N $."],
    steps=comp(PW, "pe", "pc", "sb", [
        ("p0", "expcncf", "",
         f"|- ( N e. NN0 -> {PW} e. ( CC -cn-> CC ) )"),
        ("pc", "syl", "n p0"),
        ("pe", "eqidd", "", f"|- ( ph -> {PW} = {PW} )"),
        ("sb", "oveq1", "", "|- ( y = B -> ( y ^ N ) = ( B ^ N ) )"),
    ]),
)

itgeq0 = dict(
    label="itgeq0",
    lean="MeasureTheory.setIntegral__eq__zero__of__forall__eq__zero",
    module=BSET,
    text="An integral is zero if the integrand is zero on the domain.  "
    "Compare ~ itgz .",
    hyps=[("z", f"|- ( {PX} -> B = 0 )")],
    concl="|- ( ph -> S. A B _d x = 0 )",
    dvlines=["$d x ph $."],
    steps=[
        ("e", "itgeq2dv", "z", "|- ( ph -> S. A B _d x = S. A 0 _d x )"),
        ("n", "itgz", "", "|- S. A 0 _d x = 0"),
        ("qed", "eqtrdi", "e n"),
    ],
)

MBL = [
    ("mb0", "iblmbf", "",
     "|- ( ( x e. A |-> C ) e. L^1 -> ( x e. A |-> C ) e. MblFn )"),
    ("mb", "syl", "i mb0"),
    ("md0", "mbfdm", "",
     "|- ( ( x e. A |-> C ) e. MblFn -> "
     "dom ( x e. A |-> C ) e. dom vol )"),
    ("md", "syl", "mb md0"),
    ("ra", "ralrimiva", "c", "|- ( ph -> A. x e. A C e. V )"),
    ("dm0", "dmmptg", "",
     "|- ( A. x e. A C e. V -> dom ( x e. A |-> C ) = A )"),
    ("dm", "syl", "ra dm0"),
    ("am", "eqeltrrd", "dm md"),
]


def sub(n, s, inc):
    """Returns steps for the integrand on the subset s of A, whose inclusion
    is the step inc and whose measurability is the step v{n}: membership
    c{n}, integrability i{n} and the value g{n}."""
    return [
        (f"x{n}", "sselda", inc, f"|- ( ( ph /\\ x e. {s} ) -> x e. A )"),
        (f"c{n}", "syldan", f"x{n} c"),
        (f"i{n}", "iblss", f"{inc} v{n} c i"),
        (f"g{n}", "itgcl", f"c{n} i{n}"),
    ]


SC = [("c", f"|- ( {PX} -> C e. V )"),
      ("i", "|- ( ph -> ( x e. A |-> C ) e. L^1 )")]
SDV = ["$d x A $.", "$d x B $.", "$d x ph $.", "$d x V $."]
DAB = "( A \\ B )"
IAB = "( A i^i B )"

itgdif = dict(
    label="itgdif", lean="MeasureTheory.setIntegral__sdiff", module=BSET,
    text="The integral over a set difference is the difference of the "
    "integrals.  Compare ~ itgsplit .",
    hyps=[("b", "|- ( ph -> B e. dom vol )"), ("s", "|- ( ph -> B C_ A )")]
    + SC,
    concl=f"|- ( ph -> S. {DAB} C _d x = "
    "( S. A C _d x - S. B C _d x ) )",
    dvlines=SDV,
    steps=MBL + [
        ("v2", "difmbl", "", f"|- ( ( A e. dom vol /\\ B e. dom vol ) -> "
         f"{DAB} e. dom vol )"),
        ("vd", "syl2anc", "am b v2"),
        ("sd", "difssd", "", f"|- ( ph -> {DAB} C_ A )"),
        ("xb", "sselda", "s", "|- ( ( ph /\\ x e. B ) -> x e. A )"),
        ("cb", "syldan", "xb c"),
        ("ib", "iblss", "s b c i"),
        ("gb", "itgcl", "cb ib"),
        ("xd", "sselda", "sd", f"|- ( ( ph /\\ x e. {DAB} ) -> x e. A )"),
        ("cd", "syldan", "xd c"),
        ("id", "iblss", "sd vd c i"),
        ("gd", "itgcl", "cd id"),
        ("ga", "itgcl", "c i"),
        ("j0", "disjdif", "", f"|- ( B i^i {DAB} ) = (/)"),
        ("j1", "fveq2i", "j0",
         f"|- ( vol* ` ( B i^i {DAB} ) ) = ( vol* ` (/) )"),
        ("o0", "ovol0", ""),
        ("j2", "eqtri", "j1 o0"),
        ("j", "a1i", "j2", f"|- ( ph -> ( vol* ` ( B i^i {DAB} ) ) = 0 )"),
        ("u0", "undif", "", f"|- ( B C_ A <-> ( B u. {DAB} ) = A )"),
        ("u1", "sylib", "s u0"),
        ("u", "eqcomd", "u1"),
        ("sp", "itgsplit", "j u c ib id"),
        ("sp2", "eqcomd", "sp"),
        ("sa", "subaddd", "ga gb gd"),
        ("e", "mpbird", "sp2 sa"),
        ("qed", "eqcomd", "e"),
    ],
)

itgindif = dict(
    label="itgindif", lean="MeasureTheory.integral__inter__add__sdiff",
    module=BSET,
    text="Split an integral into the parts inside and outside a measurable "
    "set.  Compare ~ itgsplit .",
    hyps=[("b", "|- ( ph -> B e. dom vol )")] + SC,
    concl=f"|- ( ph -> ( S. {IAB} C _d x + S. {DAB} C _d x ) = "
    "S. A C _d x )",
    dvlines=SDV,
    steps=MBL + [
        ("v1", "inmbl", "", f"|- ( ( A e. dom vol /\\ B e. dom vol ) -> "
         f"{IAB} e. dom vol )"),
        ("vi", "syl2anc", "am b v1"),
        ("v2", "difmbl", "", f"|- ( ( A e. dom vol /\\ B e. dom vol ) -> "
         f"{DAB} e. dom vol )"),
        ("vd", "syl2anc", "am b v2"),
        ("si0", "inss1", "", f"|- {IAB} C_ A"),
        ("si", "a1i", "si0", f"|- ( ph -> {IAB} C_ A )"),
        ("sd", "difssd", "", f"|- ( ph -> {DAB} C_ A )"),
        ("ii", "iblss", "si vi c i"),
        ("id", "iblss", "sd vd c i"),
        ("j0", "inindif", "", f"|- ( {IAB} i^i {DAB} ) = (/)"),
        ("j1", "fveq2i", "j0",
         f"|- ( vol* ` ( {IAB} i^i {DAB} ) ) = ( vol* ` (/) )"),
        ("o0", "ovol0", ""),
        ("j2", "eqtri", "j1 o0"),
        ("j", "a1i", "j2",
         f"|- ( ph -> ( vol* ` ( {IAB} i^i {DAB} ) ) = 0 )"),
        ("u0", "inundif", "", f"|- ( {IAB} u. {DAB} ) = A"),
        ("u1", "eqcomi", "u0"),
        ("u", "a1i", "u1", f"|- ( ph -> A = ( {IAB} u. {DAB} ) )"),
        ("sp", "itgsplit", "j u c ii id"),
        ("qed", "eqcomd", "sp"),
    ],
)

RC = [("a", "|- ( ph -> A e. dom vol )"),
      ("c", "|- ( ( ph /\\ x e. RR ) -> C e. V )"),
      ("i", "|- ( ph -> ( x e. RR |-> C ) e. L^1 )")]
CDV = ["$d x A $.", "$d x ph $.", "$d x V $."]

itgaddcmpl = dict(
    label="itgaddcmpl", lean="MeasureTheory.integral__add__compl",
    module=BSET,
    text="The integrals over a measurable set and over its complement add "
    "up to the integral over the reals.",
    hyps=RC,
    concl="|- ( ph -> ( S. A C _d x + S. ( RR \\ A ) C _d x ) = "
    "S. RR C _d x )",
    dvlines=CDV,
    steps=[
        ("t", "itgindif", "a c i",
         "|- ( ph -> ( S. ( RR i^i A ) C _d x + S. ( RR \\ A ) C _d x ) = "
         "S. RR C _d x )"),
        ("r0", "mblss", "", "|- ( A e. dom vol -> A C_ RR )"),
        ("r", "syl", "a r0"),
        ("q0", "sseqin2", "", "|- ( A C_ RR <-> ( RR i^i A ) = A )"),
        ("q", "sylib", "r q0"),
        ("g0", "itgeq1", "",
         "|- ( ( RR i^i A ) = A -> S. ( RR i^i A ) C _d x = "
         "S. A C _d x )"),
        ("g", "syl", "q g0"),
        ("o", "oveq1d", "g",
         "|- ( ph -> ( S. ( RR i^i A ) C _d x + S. ( RR \\ A ) C _d x ) = "
         "( S. A C _d x + S. ( RR \\ A ) C _d x ) )"),
        ("qed", "eqtr3d", "o t"),
    ],
)

itgcmpl = dict(
    label="itgcmpl", lean="MeasureTheory.setIntegral__compl", module=BSET,
    text="The integral over the complement of a measurable set.  Compare "
    "~ itgaddcmpl .",
    hyps=RC,
    concl="|- ( ph -> S. ( RR \\ A ) C _d x = "
    "( S. RR C _d x - S. A C _d x ) )",
    dvlines=CDV,
    steps=[
        ("r0", "mblss", "", "|- ( A e. dom vol -> A C_ RR )"),
        ("r", "syl", "a r0"),
        ("qed", "itgdif", "a r c i"),
    ],
)

AB = "( abs ` B )"
itgabsle2 = dict(
    label="itgabsle2", lean="MeasureTheory.norm__integral__le__of__norm__le",
    module=BOCH,
    text="Bound the absolute value of an integral by the integral of a "
    "function dominating the absolute value of the integrand.  Compare "
    "~ itgabs .",
    hyps=[("b", f"|- ( {PX} -> B e. V )"),
          ("i", f"|- ( ph -> {MA} e. L^1 )"),
          ("c", f"|- ( {PX} -> C e. RR )"),
          ("j", "|- ( ph -> ( x e. A |-> C ) e. L^1 )"),
          ("l", f"|- ( {PX} -> {AB} <_ C )")],
    concl="|- ( ph -> ( abs ` S. A B _d x ) <_ S. A C _d x )",
    dvlines=["$d x A $.", "$d x ph $.", "$d x V $."],
    steps=[
        ("a", "itgabs", "b i"),
        ("ia", "iblabs", "b i"),
        ("g", "itgcl", "b i"),
        ("ab", "abscld", "g"),
        ("mb0", "iblmbf", "", f"|- ( {MA} e. L^1 -> {MA} e. MblFn )"),
        ("mb", "syl", "i mb0"),
        ("bc", "mbfmptcl", "mb b"),
        ("abx", "abscld", "bc"),
        ("le", "itgle", "ia j abx c l"),
        ("r1", "itgrecl", "abx ia"),
        ("r2", "itgrecl", "c j"),
        ("qed", "letrd", "ab r1 r2 a le"),
    ],
)

itgabsle = dict(
    label="itgabsle",
    lean="MeasureTheory.norm__setIntegral__le__of__norm__le__const",
    module=BSET,
    text="Bound the absolute value of an integral over a set of finite "
    "measure by a bound on the absolute value of the integrand times the "
    "measure of the set.  Compare ~ ditgabsle .",
    hyps=[("a", "|- ( ph -> A e. dom vol )"),
          ("v", "|- ( ph -> ( vol ` A ) e. RR )"),
          ("b", f"|- ( {PX} -> B e. V )"),
          ("i", f"|- ( ph -> {MA} e. L^1 )"),
          ("r", "|- ( ph -> C e. RR )"),
          ("l", f"|- ( {PX} -> {AB} <_ C )")],
    concl="|- ( ph -> ( abs ` S. A B _d x ) <_ ( C x. ( vol ` A ) ) )",
    dvlines=["$d x A $.", "$d x C $.", "$d x ph $.", "$d x V $."],
    steps=[
        ("rc", "recnd", "r"),
        ("k0", "iblconst", "",
         "|- ( ( A e. dom vol /\\ ( vol ` A ) e. RR /\\ C e. CC ) -> "
         "( A X. { C } ) e. L^1 )"),
        ("k1", "syl3anc", "a v rc k0"),
        ("fc", "fconstmpt", "", "|- ( A X. { C } ) = ( x e. A |-> C )"),
        ("k", "eqeltrrid", "fc k1"),
        ("rx", "adantr", "r", f"|- ( {PX} -> C e. RR )"),
        ("t", "itgabsle2", "b i rx k l"),
        ("e0", "itgconst", "",
         "|- ( ( A e. dom vol /\\ ( vol ` A ) e. RR /\\ C e. CC ) -> "
         "S. A C _d x = ( C x. ( vol ` A ) ) )"),
        ("e", "syl3anc", "a v rc e0"),
        ("qed", "breqtrd", "t e"),
    ],
)

OAB = "( A (,) B )"
ditgabsle2 = dict(
    label="ditgabsle2",
    lean="intervalIntegral.norm__integral__le__of__norm__le", module=IVL,
    text="Bound the absolute value of a directed integral by the directed "
    "integral of a function dominating the absolute value of the "
    "integrand.  Compare ~ ditgabs .",
    hyps=[("l", "|- ( ph -> A <_ B )"),
          ("c", f"|- ( ( ph /\\ x e. {OAB} ) -> C e. V )"),
          ("i", f"|- ( ph -> ( x e. {OAB} |-> C ) e. L^1 )"),
          ("d", f"|- ( ( ph /\\ x e. {OAB} ) -> D e. RR )"),
          ("j", f"|- ( ph -> ( x e. {OAB} |-> D ) e. L^1 )"),
          ("e", f"|- ( ( ph /\\ x e. {OAB} ) -> ( abs ` C ) <_ D )")],
    concl=f"|- ( ph -> ( abs ` {di('A', 'B', 'C')} ) <_ "
    f"{di('A', 'B', 'D')} )",
    dvlines=["$d x A $.", "$d x B $.", "$d x ph $.", "$d x V $."],
    steps=[
        ("p1", "ditgpos", "l",
         f"|- ( ph -> {di('A', 'B', 'C')} = S. {OAB} C _d x )"),
        ("f1", "fveq2d", "p1",
         f"|- ( ph -> ( abs ` {di('A', 'B', 'C')} ) = "
         f"( abs ` S. {OAB} C _d x ) )"),
        ("p2", "ditgpos", "l",
         f"|- ( ph -> {di('A', 'B', 'D')} = S. {OAB} D _d x )"),
        ("t", "itgabsle2", "c i d j e"),
        ("u", "eqbrtrd", "f1 t"),
        ("qed", "breqtrrd", "u p2"),
    ],
)

DC = ("c", "|- ( ph -> C e. ( X [,] Y ) )")
ditgcan = dict(
    label="ditgcan",
    lean="intervalIntegral.integral__add__adjacent__intervals__cancel",
    module=IVL,
    text="Directed integrals around a cycle of limits add up to zero.  "
    "Compare ~ ditgsplit .",
    hyps=[DX, DY, DA, DB, DC, dmem("d", "D"), dibl("i", "D")],
    concl=f"|- ( ph -> ( ( {di('A', 'B', 'D')} + {di('B', 'C', 'D')} ) + "
    f"{di('C', 'A', 'D')} ) = 0 )",
    dvlines=DVD + ["$d x C $."],
    steps=[
        ("s", "ditgsplit", "x y a b c d i"),
        ("w", "ditgswap", "x y a c d i"),
        ("o", "oveq1d", "s",
         f"|- ( ph -> ( {di('A', 'C', 'D')} + {di('C', 'A', 'D')} ) = "
         f"( ( {di('A', 'B', 'D')} + {di('B', 'C', 'D')} ) + "
         f"{di('C', 'A', 'D')} ) )"),
        ("w2", "oveq2d", "w",
         f"|- ( ph -> ( {di('A', 'C', 'D')} + {di('C', 'A', 'D')} ) = "
         f"( {di('A', 'C', 'D')} + -u {di('A', 'C', 'D')} ) )"),
        ("g", "ditgcl", "x y a c d i"),
        ("n", "negidd", "g"),
        ("t", "eqtrd", "w2 n"),
        ("qed", "eqtr3d", "o t"),
    ],
)

NB = "( x e. A |-> -u B )"
P1 = f"( ph /\\ {NB} e. L^1 )"
P2 = f"( ph /\\ {MA} e. L^1 )"
# iblneg needs x disjoint from ph, so the context holding the integrability
# of the mapping in x is used with a fresh bound variable y.
D = "[_ y / x ]_ B"
YA = "( y e. A |-> [_ y / x ]_ B )"
NYA = "( y e. A |-> -u [_ y / x ]_ B )"
iblnegb = dict(
    label="iblnegb", lean="MeasureTheory.integrable__neg__iff", module=INTG,
    text="A function is integrable if and only if its negative is.  "
    "Compare ~ iblneg .",
    hyps=[("b", f"|- ( {PX} -> B e. CC )")],
    concl=f"|- ( ph -> ( {NB} e. L^1 <-> {MA} e. L^1 ) )",
    dvlines=["$d x A $.", "$d x ph $."] + YDV,
    steps=[
        ("f1", "nfcv", "", "|- F/_ y B"),
        ("f2", "nfcsb1v", "", f"|- F/_ x {D}"),
        ("q", "csbeq1a", "", f"|- ( x = y -> B = {D} )"),
        ("cv", "cbvmpt", "f1 f2 q", f"|- {MA} = {YA}"),
        ("g1", "nfcv", "", "|- F/_ y -u B"),
        ("g2", "nfneg", "f2", f"|- F/_ x -u {D}"),
        ("qn", "negeqd", "q", f"|- ( x = y -> -u B = -u {D} )"),
        ("cn", "cbvmpt", "g1 g2 qn", f"|- {NB} = {NYA}"),
        ("r", "ralrimiva", "b", "|- ( ph -> A. x e. A B e. CC )"),
        ("d0", "rspcsbela", "",
         f"|- ( ( y e. A /\\ A. x e. A B e. CC ) -> {D} e. CC )"),
        ("d1", "sylan2", "r d0"),
        ("dc", "ancoms", "d1"),
        ("b1", "adantlr", "dc", f"|- ( ( {P1} /\\ y e. A ) -> {D} e. CC )"),
        ("n1", "negcld", "b1"),
        ("h1", "simpr", "", f"|- ( {P1} -> {NB} e. L^1 )"),
        ("h1y", "eqeltrrid", "cn h1"),
        ("t1", "iblneg", "n1 h1y",
         f"|- ( {P1} -> ( y e. A |-> -u -u {D} ) e. L^1 )"),
        ("nn", "negnegd", "b1"),
        ("e1", "mpteq2dva", "nn",
         f"|- ( {P1} -> ( y e. A |-> -u -u {D} ) = {YA} )"),
        ("r1y", "eqeltrrd", "e1 t1"),
        ("r1", "eqeltrid", "cv r1y"),
        ("b2", "adantlr", "dc", f"|- ( ( {P2} /\\ y e. A ) -> {D} e. CC )"),
        ("h2", "simpr", "", f"|- ( {P2} -> {MA} e. L^1 )"),
        ("h2y", "eqeltrrid", "cv h2"),
        ("r2y", "iblneg", "b2 h2y"),
        ("r2", "eqeltrid", "cn r2y"),
        ("qed", "impbida", "r1 r2"),
    ],
)


def ends(lab, lean, small, close, union, uthm, comm):
    """Returns the theorem that the integral over small equals the one over
    ( A [,] B ), where ( A [,] B ) is small with the end point close added.
    uthm proves the union, with comm set when it puts { close } first."""
    icc = "( A [,] B )"
    dif = f"( {icc} \\ {small} )"
    un = f"( {small} u. {{ {close} }} )"
    cl = close.lower()
    pl = "( ph /\\ A <_ B )"
    pg = "( ph /\\ B < A )"
    usteps = [
        ("arl", "adantr", "ar", f"|- ( {pl} -> A e. RR* )"),
        ("brl", "adantr", "br", f"|- ( {pl} -> B e. RR* )"),
        ("sl", "simpr", "", f"|- ( {pl} -> A <_ B )"),
        ("u1", uthm, "",
         f"|- ( ( A e. RR* /\\ B e. RR* /\\ A <_ B ) -> {union} = {icc} )"),
        ("u2", "syl3anc", "arl brl sl u1"),
    ]
    if comm:
        usteps += [
            ("uc", "uncom", "", f"|- {un} = {union}"),
            ("u3", "eqtrid", "uc u2", f"|- ( {pl} -> {un} = {icc} )"),
        ]
    last = "u3" if comm else "u2"
    return dict(
        label=lab, lean=lean, module=BSET,
        text=f"The integral over ` {small} ` equals the integral over the "
        "closed interval.  Compare ~ itgioo .",
        hyps=[("a", "|- ( ph -> A e. RR )"), ("b", "|- ( ph -> B e. RR )"),
              ("c", f"|- ( ( ph /\\ x e. {icc} ) -> C e. CC )")],
        concl=f"|- ( ph -> S. {small} C _d x = S. {icc} C _d x )",
        dvlines=["$d x A $.", "$d x B $.", "$d x ph $."],
        steps=[
            ("ar", "rexrd", "a"),
            ("br", "rexrd", "b"),
        ] + usteps + [
            ("u5", "eqcomd", last, f"|- ( {pl} -> {icc} = {un} )"),
            ("u6", "eqimssd", "u5"),
            ("d0", "ssundif", "",
             f"|- ( {icc} C_ {un} <-> {dif} C_ {{ {close} }} )"),
            ("d1", "sylib", "u6 d0"),
            ("i0", "icc0", "",
             f"|- ( ( A e. RR* /\\ B e. RR* ) -> "
             f"( {icc} = (/) <-> B < A ) )"),
            ("i1", "syl2anc", "ar br i0"),
            ("i2", "biimpar", "i1"),
            ("i3", "difss", "", f"|- {dif} C_ {icc}"),
            ("i4", "a1i", "i3", f"|- ( {pg} -> {dif} C_ {icc} )"),
            ("i5", "sseqtrd", "i4 i2"),
            ("i6", "0ss", "", f"|- (/) C_ {{ {close} }}"),
            ("i7", "a1i", "i6", f"|- ( {pg} -> (/) C_ {{ {close} }} )"),
            ("d2", "sstrd", "i5 i7"),
            ("d", "ltlecasei", "d2 d1 b a"),
            ("sn", "snssd", cl, f"|- ( ph -> {{ {close} }} C_ RR )"),
            ("n0", "ovolsn", "",
             f"|- ( {close} e. RR -> ( vol* ` {{ {close} }} ) = 0 )"),
            ("n", "syl", f"{cl} n0"),
            ("nl0", "ovolssnul", "",
             f"|- ( ( {dif} C_ {{ {close} }} /\\ {{ {close} }} C_ RR /\\ "
             f"( vol* ` {{ {close} }} ) = 0 ) -> ( vol* ` {dif} ) = 0 )"),
            ("nl", "syl3anc", "d sn n nl0"),
            ("re0", "iccssre", "",
             f"|- ( ( A e. RR /\\ B e. RR ) -> {icc} C_ RR )"),
            ("re", "syl2anc", "a b re0"),
            ("ss0", "iocssicc" if small.startswith("( A (,]")
             else "icossicc", "", f"|- {small} C_ {icc}"),
            ("ss", "a1i", "ss0", f"|- ( ph -> {small} C_ {icc} )"),
            ("t", "itgss3", "ss re nl c"),
            ("qed", "simprd", "t"),
        ],
    )


itgioc = ends("itgioc", "MeasureTheory.integral__Icc__eq__integral__Ioc",
              "( A (,] B )", "A", "( { A } u. ( A (,] B ) )", "snunioc",
              True)
itgico = ends("itgico", "MeasureTheory.integral__Icc__eq__integral__Ico",
              "( A [,) B )", "B", "( ( A [,) B ) u. { B } )", "snunico",
              False)


def oo(lab, lean, small, thm):
    """Returns the theorem that the integral over ( A (,) B ) equals the one
    over small, from ~ itgioo and thm."""
    return dict(
        label=lab, lean=lean, module=BSET,
        text=f"The integral over ` ( A (,) B ) ` equals the integral over "
        f"` {small} ` .  Compare ~ itgioo .",
        hyps=[("a", "|- ( ph -> A e. RR )"), ("b", "|- ( ph -> B e. RR )"),
              ("c", "|- ( ( ph /\\ x e. ( A [,] B ) ) -> C e. CC )")],
        concl=f"|- ( ph -> S. ( A (,) B ) C _d x = S. {small} C _d x )",
        dvlines=["$d x A $.", "$d x B $.", "$d x ph $."],
        steps=[
            ("o", "itgioo", "a b c"),
            ("s", thm, "a b c"),
            ("qed", "eqtr4d", "o s"),
        ],
    )


itgiooioc = oo("itgiooioc", "MeasureTheory.integral__Ioc__eq__integral__Ioo",
               "( A (,] B )", "itgioc")
itgiooico = oo("itgiooico", "MeasureTheory.integral__Ico__eq__integral__Ioo",
               "( A [,) B )", "itgico")

ALL = [mbfabs, mbfpow, itgeq0, itgdif, itgindif, itgaddcmpl, itgcmpl,
       itgabsle2, itgabsle, ditgabsle2, ditgcan, iblnegb, itgioc, itgico,
       itgiooioc, itgiooico]
