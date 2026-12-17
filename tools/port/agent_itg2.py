"""Directed integrals, second pass: constants on the right, division,
rearranging interval endpoints, bounds in any order of the limits and
finite sums, from Mathlib."""
from agent_itg import (DX, DY, DA, DB, DVD, OXY, dmem, dibl, di, si, diff,
                       basics, res, expand)

AUTHOR = "opus"
IVL = "Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic"
SPEC = "Mathlib.Analysis.SpecialFunctions.Integrals.Basic"

D_AB = di("A", "B", "D")
DC = "( D x. C )"
ditgmulc1 = dict(
    label="ditgmulc1", lean="intervalIntegral.integral__mul__const",
    module=IVL,
    text="Multiply a directed integral by a constant on the right.  Compare "
    "~ ditgmulc2 .",
    hyps=[DX, DY, DA, DB, ("k", "|- ( ph -> C e. CC )"), dmem("d", "D"),
          dibl("j", "D")],
    concl=f"|- ( ph -> ( {D_AB} x. C ) = {di('A', 'B', DC)} )",
    dvlines=DVD + ["$d x C $."],
    steps=basics() + res("D", "d", "j") + [
        ("ve", "ovex", "", f"|- {DC} e. _V"),
        ("v", "a1i", "ve", f"|- ( ( ph /\\ x e. {OXY} ) -> {DC} e. _V )"),
        ("l", "iblmulc1", "k d j"),
    ] + expand("M", DC, "v", "l") + expand("D", "D", "d", "j") + [
        ("kb", "itgmulc1", "k cDb lDb"),
        ("ka", "itgmulc1", "k cDa lDa"),
        ("o1", "oveq1d", "eD",
         f"|- ( ph -> ( {D_AB} x. C ) = ( {diff('D')} x. C ) )"),
        ("o2", "subdird", "gDb gDa k"),
        ("o3", "oveq12d", "kb ka",
         f"|- ( ph -> ( ( {si('X', 'B', 'D')} x. C ) - "
         f"( {si('X', 'A', 'D')} x. C ) ) = {diff(DC)} )"),
        ("t", "3eqtrd", "o1 o2 o3"),
        ("qed", "eqtr4d", "t eM"),
    ],
)

DD = "( D / C )"
ditgdivc = dict(
    label="ditgdivc", lean="intervalIntegral.integral__div", module=IVL,
    text="Divide a directed integral by a nonzero constant.  Compare "
    "~ itgdivc .",
    hyps=[DX, DY, DA, DB, ("k", "|- ( ph -> C e. CC )"),
          ("z", "|- ( ph -> C =/= 0 )"), dmem("d", "D"), dibl("j", "D")],
    concl=f"|- ( ph -> ( {D_AB} / C ) = {di('A', 'B', DD)} )",
    dvlines=DVD + ["$d x C $."],
    steps=basics() + res("D", "d", "j") + [
        ("ve", "ovex", "", f"|- {DD} e. _V"),
        ("v", "a1i", "ve", f"|- ( ( ph /\\ x e. {OXY} ) -> {DD} e. _V )"),
        ("l", "ibldivc", "k z d j"),
    ] + expand("M", DD, "v", "l") + expand("D", "D", "d", "j") + [
        ("kb", "itgdivc", "k z cDb lDb"),
        ("ka", "itgdivc", "k z cDa lDa"),
        ("o1", "oveq1d", "eD",
         f"|- ( ph -> ( {D_AB} / C ) = ( {diff('D')} / C ) )"),
        ("o2", "divsubdird", "gDb gDa k z"),
        ("o3", "oveq12d", "kb ka",
         f"|- ( ph -> ( ( {si('X', 'B', 'D')} / C ) - "
         f"( {si('X', 'A', 'D')} / C ) ) = {diff(DD)} )"),
        ("t", "3eqtrd", "o1 o2 o3"),
        ("qed", "eqtr4d", "t eM"),
    ],
)

FOUR = [DX, DY, DA, DB, ("c", "|- ( ph -> C e. ( X [,] Y ) )"),
        ("d", "|- ( ph -> D e. ( X [,] Y ) )"), dmem("e", "E"),
        dibl("i", "E")]
DV4 = DVD + ["$d x C $.", "$d x D $."]


def de(lo, hi):
    """Returns the directed integral of E from lo to hi."""
    return di(lo, hi, "E")


ditgaddcom = dict(
    label="ditgaddcom",
    lean="intervalIntegral.integral__interval__add__interval__comm",
    module=IVL,
    text="Exchange the upper limits in a sum of two directed integrals.",
    hyps=FOUR,
    concl=f"|- ( ph -> ( {de('A', 'B')} + {de('C', 'D')} ) = "
    f"( {de('A', 'D')} + {de('C', 'B')} ) )",
    dvlines=DV4,
    steps=[
        ("s1", "ditgsplit", "x y a c b e i"),
        ("s2", "ditgsplit", "x y a c d e i"),
        ("g1", "ditgcl", "x y a c e i"),
        ("g2", "ditgcl", "x y c b e i"),
        ("g3", "ditgcl", "x y c d e i"),
        ("o1", "oveq1d", "s1",
         f"|- ( ph -> ( {de('A', 'B')} + {de('C', 'D')} ) = "
         f"( ( {de('A', 'C')} + {de('C', 'B')} ) + {de('C', 'D')} ) )"),
        ("o2", "add32d", "g1 g2 g3"),
        ("o3", "oveq1d", "s2",
         f"|- ( ph -> ( {de('A', 'D')} + {de('C', 'B')} ) = "
         f"( ( {de('A', 'C')} + {de('C', 'D')} ) + {de('C', 'B')} ) )"),
        ("t", "eqtrd", "o1 o2"),
        ("qed", "eqtr4d", "t o3"),
    ],
)

ditgsubcom = dict(
    label="ditgsubcom",
    lean="intervalIntegral.integral__interval__sub__interval__comm",
    module=IVL,
    text="Exchange limits in a difference of two directed integrals.  "
    "Compare ~ ditgsubl .",
    hyps=FOUR,
    concl=f"|- ( ph -> ( {de('A', 'B')} - {de('C', 'D')} ) = "
    f"( {de('A', 'C')} - {de('B', 'D')} ) )",
    dvlines=DV4,
    steps=[
        ("s1", "ditgsplit", "x y a c b e i"),
        ("s2", "ditgsplit", "x y c b d e i"),
        ("g1", "ditgcl", "x y a c e i"),
        ("g2", "ditgcl", "x y c b e i"),
        ("g3", "ditgcl", "x y b d e i"),
        ("o", "oveq12d", "s1 s2",
         f"|- ( ph -> ( {de('A', 'B')} - {de('C', 'D')} ) = "
         f"( ( {de('A', 'C')} + {de('C', 'B')} ) - "
         f"( {de('C', 'B')} + {de('B', 'D')} ) ) )"),
        ("c1", "addcomd", "g1 g2"),
        ("c2", "oveq1d", "c1",
         f"|- ( ph -> ( ( {de('A', 'C')} + {de('C', 'B')} ) - "
         f"( {de('C', 'B')} + {de('B', 'D')} ) ) = "
         f"( ( {de('C', 'B')} + {de('A', 'C')} ) - "
         f"( {de('C', 'B')} + {de('B', 'D')} ) ) )"),
        ("p", "pnpcand", "g2 g1 g3"),
        ("qed", "3eqtrd", "o c2 p"),
    ],
)

AP1 = "( A + 1 )"
ditgconstp1 = dict(
    label="ditgconstp1", lean="integral__const__on__unit__interval",
    module=SPEC,
    text="The directed integral of a constant over an interval of length "
    "one.  Compare ~ ditgconst .",
    hyps=[("a", "|- ( ph -> A e. RR )"), ("c", "|- ( ph -> C e. CC )")],
    concl=f"|- ( ph -> {di('A', AP1, 'C')} = C )",
    dvlines=["$d x A $.", "$d x C $.", "$d x ph $."],
    steps=[
        ("o", "1red", "", "|- ( ph -> 1 e. RR )"),
        ("p", "readdcld", "a o"),
        ("k", "ditgconst", "a p c",
         f"|- ( ph -> {di('A', AP1, 'C')} = ( C x. ( {AP1} - A ) ) )"),
        ("ac", "recnd", "a"),
        ("oc", "1cnd", "", "|- ( ph -> 1 e. CC )"),
        ("e", "pncan2d", "ac oc"),
        ("f", "oveq2d", "e",
         f"|- ( ph -> ( C x. ( {AP1} - A ) ) = ( C x. 1 ) )"),
        ("g", "mulridd", "c"),
        ("qed", "3eqtrd", "k f g"),
    ],
)


def reals():
    """Returns steps ra and rb: A and B are real numbers."""
    return [
        ("s0i", "iccssre", "",
         "|- ( ( X e. RR /\\ Y e. RR ) -> ( X [,] Y ) C_ RR )"),
        ("s0", "syl2anc", "x y s0i"),
        ("ra", "sseldd", "s0 a"),
        ("rb", "sseldd", "s0 b"),
    ]


def pair(t, lo, hi, xlo, hiy, bound):
    """Returns steps about C restricted to ( lo (,) hi ), ending in f{t}:
    the absolute value of the integral is bounded by the absolute value of
    the integral of ` ( abs ` C ) ` , or by D times the volume if bound."""
    io = f"( {lo} (,) {hi} )"
    pio = f"( ph /\\ x e. {io} )"
    vol = f"( vol ` {io} )"
    out = [
        (f"w{t}", "jca", "xr yr"),
        (f"n{t}", "jca", f"{xlo} {hiy}"),
        (f"s{t}i", "ioossioo", "",
         f"|- ( ( ( X e. RR* /\\ Y e. RR* ) /\\ ( X <_ {lo} /\\ {hi} <_ Y ) )"
         f" -> {io} C_ {OXY} )"),
        (f"s{t}", "syl2anc", f"w{t} n{t} s{t}i"),
        (f"v{t}i", "ioombl", "", f"|- {io} e. dom vol"),
        (f"v{t}", "a1i", f"v{t}i", f"|- ( ph -> {io} e. dom vol )"),
        (f"m{t}", "sselda", f"s{t}", f"|- ( {pio} -> x e. {OXY} )"),
        (f"c{t}", "syldan", f"m{t} c"),
        (f"i{t}", "iblss", f"s{t} v{t} c i"),
        (f"mb{t}i", "iblmbf", "",
         f"|- ( ( x e. {io} |-> C ) e. L^1 -> ( x e. {io} |-> C ) e. MblFn )"),
        (f"mb{t}", "syl", f"i{t} mb{t}i"),
        (f"k{t}", "mbfmptcl", f"mb{t} c{t}"),
        (f"r{t}", "abscld", f"k{t}"),
        (f"j{t}", "iblabs", f"c{t} i{t}"),
        (f"g{t}", "itgcl", f"c{t} i{t}"),
        (f"h{t}", "itgabs", f"c{t} i{t}"),
        (f"e{t}", "itgrecl", f"r{t} j{t}"),
        (f"o{t}", "abscld", f"g{t}"),
    ]
    if not bound:
        return out + [
            (f"p{t}", "recnd", f"e{t}"),
            (f"u{t}", "abscld", f"p{t}"),
            (f"l{t}", "leabsd", f"e{t}"),
            (f"f{t}", "letrd", f"o{t} e{t} u{t} h{t} l{t}"),
        ]
    rlo, rhi = ("ra", "rb") if lo == "A" else ("rb", "ra")
    return out + [
        (f"t{t}", "syldan", f"m{t} e"),
        (f"dr{t}", "adantr", "r", f"|- ( {pio} -> D e. RR )"),
        (f"vr{t}i", "ioovolcl", "",
         f"|- ( ( {lo} e. RR /\\ {hi} e. RR ) -> {vol} e. RR )"),
        (f"vr{t}", "syl2anc", f"{rlo} {rhi} vr{t}i"),
        (f"ki{t}i", "iblconst", "",
         f"|- ( ( {io} e. dom vol /\\ {vol} e. RR /\\ D e. CC ) -> "
         f"( {io} X. {{ D }} ) e. L^1 )"),
        (f"ki{t}", "syl3anc", f"v{t} vr{t} dc ki{t}i"),
        (f"fc{t}", "fconstmpt", "",
         f"|- ( {io} X. {{ D }} ) = ( x e. {io} |-> D )"),
        (f"kl{t}", "eqeltrrid", f"fc{t} ki{t}"),
        (f"il{t}", "itgle", f"j{t} kl{t} r{t} dr{t} t{t}"),
        (f"ic{t}i", "itgconst", "",
         f"|- ( ( {io} e. dom vol /\\ {vol} e. RR /\\ D e. CC ) -> "
         f"S. {io} D _d x = ( D x. {vol} ) )"),
        (f"ic{t}", "syl3anc", f"v{t} vr{t} dc ic{t}i"),
        (f"ib{t}", "breqtrd", f"il{t} ic{t}"),
        (f"dv{t}", "remulcld", f"r vr{t}"),
        (f"f{t}", "letrd", f"o{t} e{t} dv{t} h{t} ib{t}"),
    ]


P1 = "( ph /\\ A <_ B )"
P2 = "( ph /\\ B <_ A )"
SAB = di("A", "B", "C")
SABA = di("A", "B", "( abs ` C )")


def flip(n, p, f, lo, hi):
    """Returns steps d{n} for the directed integral of f as an integral over
    ( lo (,) hi ), negated in the second case."""
    if n == "1":
        return [(f"d{n}{f[1]}", "ditgpos", "q1",
                 f"|- ( {p} -> {di('A', 'B', f[0])} = "
                 f"{si(lo, hi, f[0])} )")]
    return [(f"d{n}{f[1]}", "ditgneg", "q2 b2 a2",
             f"|- ( {p} -> {di('A', 'B', f[0])} = "
             f"-u {si(lo, hi, f[0])} )")]


def absfix(n, p, f, lo, hi, cl):
    """Returns steps m{n}{f[1]}: the absolute value of the directed integral
    of f equals that of the integral over ( lo (,) hi )."""
    out = flip(n, p, f, lo, hi)
    tag = f"{n}{f[1]}"
    s = si(lo, hi, f[0])
    if n == "1":
        return out + [(f"m{tag}", "fveq2d", f"d{tag}",
                       f"|- ( {p} -> ( abs ` {di('A', 'B', f[0])} ) = "
                       f"( abs ` {s} ) )")]
    return out + [
        (f"x{tag}", "fveq2d", f"d{tag}",
         f"|- ( {p} -> ( abs ` {di('A', 'B', f[0])} ) = "
         f"( abs ` -u {s} ) )"),
        (f"c{tag}", "adantr", cl, f"|- ( {p} -> {s} e. CC )"),
        (f"n{tag}", "absnegd", f"c{tag}"),
        (f"m{tag}", "eqtrd", f"x{tag} n{tag}"),
    ]


def setup():
    """Returns the case hypotheses q, a, b lifted into both cases."""
    out = []
    for n, p, le in (("1", P1, "A <_ B"), ("2", P2, "B <_ A")):
        out += [
            (f"q{n}", "simpr", "", f"|- ( {p} -> {le} )"),
            (f"a{n}", "adantr", "ra", f"|- ( {p} -> A e. RR )"),
            (f"b{n}", "adantr", "rb", f"|- ( {p} -> B e. RR )"),
        ]
    return out


CA = ("C", "a")
AC = ("( abs ` C )", "b")
ditgabs2 = dict(
    label="ditgabs2",
    lean="intervalIntegral.norm__integral__le__abs__integral__norm",
    module=IVL,
    text="The absolute value of a directed integral is at most the absolute "
    "value of the directed integral of the absolute value, in any order of "
    "the limits.  Compare ~ ditgabs .",
    hyps=[DX, DY, DA, DB, dmem("c", "C"), dibl("i", "C")],
    concl=f"|- ( ph -> ( abs ` {SAB} ) <_ ( abs ` {SABA} ) )",
    dvlines=DVD,
    steps=basics() + reals() + pair("1", "A", "B", "xa", "by", False)
    + pair("2", "B", "A", "xb", "ay", False) + setup()
    + absfix("1", P1, CA, "A", "B", "g1")
    + absfix("1", P1, AC, "A", "B", "p1")
    + absfix("2", P2, CA, "B", "A", "g2")
    + absfix("2", P2, AC, "B", "A", "p2") + [
        ("f1p", "adantr", "f1",
         f"|- ( {P1} -> ( abs ` {si('A', 'B', 'C')} ) <_ "
         f"( abs ` {si('A', 'B', '( abs ` C )')} ) )"),
        ("hh1", "3brtr4d", "f1p m1a m1b"),
        ("f2p", "adantr", "f2",
         f"|- ( {P2} -> ( abs ` {si('B', 'A', 'C')} ) <_ "
         f"( abs ` {si('B', 'A', '( abs ` C )')} ) )"),
        ("hh2", "3brtr4d", "f2p m2a m2b"),
        ("qed", "lecasei", "ra rb hh1 hh2"),
    ],
)

BA = "( abs ` ( B - A ) )"


def volcase(n, p, lo, hi, hlo, hhi, absl):
    """Returns steps y{n}: D times the volume of ( lo (,) hi ) is D times
    the absolute value of ( B - A ) ."""
    io = f"( {lo} (,) {hi} )"
    return [
        (f"vo{n}i", "volioo", "",
         f"|- ( ( {lo} e. RR /\\ {hi} e. RR /\\ {lo} <_ {hi} ) -> "
         f"( vol ` {io} ) = ( {hi} - {lo} ) )"),
        (f"vo{n}", "syl3anc", f"{hlo} {hhi} q{n} vo{n}i"),
        (f"ab{n}i", absl, "",
         f"|- ( ( {lo} e. RR /\\ {hi} e. RR /\\ {lo} <_ {hi} ) -> "
         f"{BA} = ( {hi} - {lo} ) )"),
        (f"ab{n}", "syl3anc", f"{hlo} {hhi} q{n} ab{n}i"),
        (f"z{n}", "eqtr4d", f"vo{n} ab{n}"),
        (f"y{n}", "oveq2d", f"z{n}",
         f"|- ( {p} -> ( D x. ( vol ` {io} ) ) = ( D x. {BA} ) )"),
        (f"f{n}p", "adantr", f"f{n}",
         f"|- ( {p} -> ( abs ` {si(lo, hi, 'C')} ) <_ "
         f"( D x. ( vol ` {io} ) ) )"),
        (f"hh{n}a", "eqbrtrd", f"m{n}a f{n}p"),
        (f"hh{n}", "breqtrd", f"hh{n}a y{n}"),
    ]


ditgabsle = dict(
    label="ditgabsle",
    lean="intervalIntegral.norm__integral__le__of__norm__le__const",
    module=IVL,
    text="Bound the absolute value of a directed integral, in any order of "
    "the limits, by a bound on the absolute value of the integrand times "
    "the length of the interval.",
    hyps=[DX, DY, DA, DB, dmem("c", "C"), dibl("i", "C"),
          ("r", "|- ( ph -> D e. RR )"),
          ("e", f"|- ( ( ph /\\ x e. {OXY} ) -> ( abs ` C ) <_ D )")],
    concl=f"|- ( ph -> ( abs ` {SAB} ) <_ ( D x. {BA} ) )",
    dvlines=DVD + ["$d x D $."],
    steps=basics() + reals() + [("dc", "recnd", "r")]
    + pair("1", "A", "B", "xa", "by", True)
    + pair("2", "B", "A", "xb", "ay", True) + setup()
    + absfix("1", P1, CA, "A", "B", "g1")
    + absfix("2", P2, CA, "B", "A", "g2")
    + volcase("1", P1, "A", "B", "a1", "b1", "abssubge0")
    + volcase("2", P2, "B", "A", "b2", "a2", "abssuble0") + [
        ("qed", "lecasei", "ra rb hh1 hh2"),
    ],
)

SUM = "sum_ k e. M C"
K = "( ph /\\ k e. M )"


def part(h, e):
    """Returns steps for the integrals over ( X (,) e ) : f{h} splits the
    integral of the sum, c{h} and i{h} restrict the hypotheses for each k.
    """
    io = f"( X (,) {e} )"
    return [
        (f"e{h}", "sseld", f"s{h}",
         f"|- ( ph -> ( x e. {io} -> x e. {OXY} ) )"),
        (f"n{h}", "anim1d", f"e{h}",
         f"|- ( ph -> ( ( x e. {io} /\\ k e. M ) -> "
         f"( x e. {OXY} /\\ k e. M ) ) )"),
        (f"p{h}", "imp", f"n{h}"),
        (f"c{h}", "syldan", f"p{h} c"),
        (f"sk{h}", "adantr", f"s{h}", f"|- ( {K} -> {io} C_ {OXY} )"),
        (f"vk{h}", "adantr", f"v{h}", f"|- ( {K} -> {io} e. dom vol )"),
        (f"i{h}", "iblss", f"sk{h} vk{h} ck i"),
        (f"t{h}", "itgfsum", f"v{h} f c{h} i{h}"),
        (f"f{h}", "simprd", f"t{h}"),
        (f"r{h}", "ancom2s", f"c{h}",
         f"|- ( ( ph /\\ ( k e. M /\\ x e. {io} ) ) -> C e. V )"),
        (f"q{h}", "anassrs", f"r{h}"),
        (f"g{h}", "itgcl", f"q{h} i{h}"),
    ]


ditgfsum = dict(
    label="ditgfs", lean="intervalIntegral.integral__finsetSum",
    module=IVL,
    text="The directed integral of a finite sum is the sum of the directed "
    "integrals.  Compare ~ itgfsum .",
    hyps=[DX, DY, DA, DB, ("f", "|- ( ph -> M e. Fin )"),
          ("c", f"|- ( ( ph /\\ ( x e. {OXY} /\\ k e. M ) ) -> C e. V )"),
          ("i", f"|- ( {K} -> ( x e. {OXY} |-> C ) e. L^1 )")],
    concl=f"|- ( ph -> {di('A', 'B', SUM)} = "
    f"sum_ k e. M {di('A', 'B', 'C')} )",
    dvlines=DVD + ["$d x k $.", "$d x M $.", "$d k ph $.", "$d k M $.",
                   "$d k A $.", "$d k B $.", "$d k X $.", "$d k Y $."],
    steps=basics() + [
        ("ck1", "ancom2s", "c",
         f"|- ( ( ph /\\ ( k e. M /\\ x e. {OXY} ) ) -> C e. V )"),
        ("ck", "anassrs", "ck1"),
        ("vyi", "ioombl", "", f"|- {OXY} e. dom vol"),
        ("vy", "a1i", "vyi", f"|- ( ph -> {OXY} e. dom vol )"),
        ("ty", "itgfsum", "vy f c i"),
        ("ly", "simpld", "ty"),
        ("sve", "sumex", "", f"|- {SUM} e. _V"),
        ("sv", "a1i", "sve", f"|- ( ( ph /\\ x e. {OXY} ) -> {SUM} e. _V )"),
    ] + expand("S", SUM, "sv", "ly") + part("a", "A") + part("b", "B") + [
        ("kx", "adantr", "x", f"|- ( {K} -> X e. RR )"),
        ("ky", "adantr", "y", f"|- ( {K} -> Y e. RR )"),
        ("kxx", "adantr", "xx", f"|- ( {K} -> X e. ( X [,] Y ) )"),
        ("ka", "adantr", "a", f"|- ( {K} -> A e. ( X [,] Y ) )"),
        ("kb", "adantr", "b", f"|- ( {K} -> B e. ( X [,] Y ) )"),
        ("ku", "ditgsubl", "kx ky kxx kb ka ck i"),
        ("kxb", "adantr", "xb", f"|- ( {K} -> X <_ B )"),
        ("kxa", "adantr", "xa", f"|- ( {K} -> X <_ A )"),
        ("kpb", "ditgpos", "kxb",
         f"|- ( {K} -> {di('X', 'B', 'C')} = {si('X', 'B', 'C')} )"),
        ("kpa", "ditgpos", "kxa",
         f"|- ( {K} -> {di('X', 'A', 'C')} = {si('X', 'A', 'C')} )"),
        ("ko", "oveq12d", "kpb kpa",
         f"|- ( {K} -> ( {di('X', 'B', 'C')} - {di('X', 'A', 'C')} ) = "
         f"{diff('C')} )"),
        ("ke", "eqtr3d", "ku ko"),
        ("sm", "sumeq2dv", "ke"),
        ("fd", "fsumsub", "f gb ga"),
        ("ro", "oveq12d", "fb fa",
         f"|- ( ph -> {diff(SUM)} = "
         f"( sum_ k e. M {si('X', 'B', 'C')} - "
         f"sum_ k e. M {si('X', 'A', 'C')} ) )"),
        ("t1", "eqtrd", "eS ro"),
        ("t2", "eqtrd", "sm fd"),
        ("qed", "eqtr4d", "t1 t2"),
    ],
)

ALL = [ditgmulc1, ditgdivc, ditgaddcom, ditgsubcom, ditgconstp1, ditgabs2,
       ditgabsle, ditgfsum]
