"""Lebesgue and directed integrals: constants, conjugates, linearity of
directed integrals, explicit values and bounds, from Mathlib."""
AUTHOR = "opus"
BOCH = "Mathlib.MeasureTheory.Integral.Bochner.Basic"
BSET = "Mathlib.MeasureTheory.Integral.Bochner.Set"
BCLM = "Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap"
INTG = "Mathlib.MeasureTheory.Function.L1Space.Integrable"
IVL = "Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic"
SPEC = "Mathlib.Analysis.SpecialFunctions.Integrals.Basic"

PX = "( ph /\\ x e. A )"
HC = ("c", "|- ( ph -> C e. CC )")
HZ = ("z", "|- ( ph -> C =/= 0 )")
HB = ("b", f"|- ( {PX} -> B e. V )")
HI = ("i", "|- ( ph -> ( x e. A |-> B ) e. L^1 )")
SA = "S. A B _d x"
DVS = ["$d x A $.", "$d x C $.", "$d x ph $.", "$d x V $."]

# Hypotheses of the directed integral, in the style of ditgsplit.
OXY = "( X (,) Y )"
DX = ("x", "|- ( ph -> X e. RR )")
DY = ("y", "|- ( ph -> Y e. RR )")
DA = ("a", "|- ( ph -> A e. ( X [,] Y ) )")
DB = ("b", "|- ( ph -> B e. ( X [,] Y ) )")


def dmem(name, f):
    """Returns the hypothesis that the integrand f is a set on ( X (,) Y )."""
    return (name, f"|- ( ( ph /\\ x e. {OXY} ) -> {f} e. V )")


def dibl(name, f):
    """Returns the hypothesis that the integrand f is integrable."""
    return (name, f"|- ( ph -> ( x e. {OXY} |-> {f} ) e. L^1 )")


DVD = ["$d x A $.", "$d x B $.", "$d x ph $.", "$d x V $.", "$d x X $.",
       "$d x Y $."]


def si(lo, hi, f):
    """Returns the Lebesgue integral of f over ( lo (,) hi )."""
    return f"S. ( {lo} (,) {hi} ) {f} _d x"


def di(lo, hi, f):
    """Returns the directed integral of f from lo to hi."""
    return f"S_ [ {lo} -> {hi} ] {f} _d x"


def basics():
    """Returns steps for X <_ A , A <_ Y , X <_ B , B <_ Y and X e. [ X , Y ].
    """
    out = [("xr", "rexrd", "x"), ("yr", "rexrd", "y")]
    for e in ("A", "B"):
        h = e.lower()
        out += [
            (f"x{h}i", "iccgelb", "",
             f"|- ( ( X e. RR* /\\ Y e. RR* /\\ {e} e. ( X [,] Y ) ) -> "
             f"X <_ {e} )"),
            (f"x{h}", "syl3anc", f"xr yr {h} x{h}i"),
            (f"{h}yi", "iccleub", "",
             f"|- ( ( X e. RR* /\\ Y e. RR* /\\ {e} e. ( X [,] Y ) ) -> "
             f"{e} <_ Y )"),
            (f"{h}y", "syl3anc", f"xr yr {h} {h}yi"),
            (f"s{h}i", "iooss2", "",
             f"|- ( ( Y e. RR* /\\ {e} <_ Y ) -> "
             f"( X (,) {e} ) C_ {OXY} )"),
            (f"s{h}", "syl2anc", f"yr {h}y s{h}i"),
            (f"v{h}i", "ioombl", "", f"|- ( X (,) {e} ) e. dom vol"),
            (f"v{h}", "a1i", f"v{h}i",
             f"|- ( ph -> ( X (,) {e} ) e. dom vol )"),
            (f"m{h}", "sselda", f"s{h}",
             f"|- ( ( ph /\\ x e. ( X (,) {e} ) ) -> x e. {OXY} )"),
        ]
    out += [
        ("arx", "eliccxr", "", "|- ( A e. ( X [,] Y ) -> A e. RR* )"),
        ("ar", "syl", "a arx"),
        ("xy", "xrletrd", "xr ar yr xa ay"),
        ("xxi", "lbicc2", "",
         "|- ( ( X e. RR* /\\ Y e. RR* /\\ X <_ Y ) -> X e. ( X [,] Y ) )"),
        ("xx", "syl3anc", "xr yr xy xxi"),
    ]
    return out


def res(t, hc, hl):
    """Returns steps restricting an integrand to ( X (,) A ) and ( X (,) B ).

    For h in a, b the steps are c{t}{h} (membership), l{t}{h}
    (integrability) and g{t}{h} (the integral is a complex number).
    """
    out = []
    for h in ("a", "b"):
        out += [
            (f"c{t}{h}", "syldan", f"m{h} {hc}"),
            (f"l{t}{h}", "iblss", f"s{h} v{h} {hc} {hl}"),
            (f"g{t}{h}", "itgcl", f"c{t}{h} l{t}{h}"),
        ]
    return out


def expand(t, f, hc, hl):
    """Returns steps ending in e{t}, the directed integral of f from A to B
    as a difference of two integrals over intervals starting at X."""
    return [
        (f"u{t}", "ditgsubl", f"x y xx b a {hc} {hl}"),
        (f"pb{t}", "ditgpos", "xb",
         f"|- ( ph -> {di('X', 'B', f)} = {si('X', 'B', f)} )"),
        (f"pa{t}", "ditgpos", "xa",
         f"|- ( ph -> {di('X', 'A', f)} = {si('X', 'A', f)} )"),
        (f"o{t}", "oveq12d", f"pb{t} pa{t}",
         f"|- ( ph -> ( {di('X', 'B', f)} - {di('X', 'A', f)} ) = "
         f"( {si('X', 'B', f)} - {si('X', 'A', f)} ) )"),
        (f"e{t}", "eqtr3d", f"u{t} o{t}"),
    ]


def diff(f):
    """Returns the difference of the integrals of f over ( X (,) B ) and
    ( X (,) A )."""
    return f"( {si('X', 'B', f)} - {si('X', 'A', f)} )"


itgmulc1 = dict(
    label="itgmulc1", lean="MeasureTheory.integral__mul__const", module=BOCH,
    text="Multiply an integral by a constant on the right.  Compare "
    "~ itgmulc2 .",
    hyps=[HC, HB, HI],
    concl=f"|- ( ph -> ( {SA} x. C ) = S. A ( B x. C ) _d x )",
    dvlines=DVS,
    steps=[
        ("s", "itgcl", "b i"),
        ("m1", "mulcomd", "s c"),
        ("m2", "itgmulc2", "c b i"),
        ("mbi", "iblmbf", "",
         "|- ( ( x e. A |-> B ) e. L^1 -> ( x e. A |-> B ) e. MblFn )"),
        ("mb", "syl", "i mbi"),
        ("bc", "mbfmptcl", "mb b"),
        ("cx", "adantr", "c", f"|- ( {PX} -> C e. CC )"),
        ("m3", "mulcomd", "cx bc"),
        ("m4", "itgeq2dv", "m3",
         "|- ( ph -> S. A ( C x. B ) _d x = S. A ( B x. C ) _d x )"),
        ("qed", "3eqtrd", "m1 m2 m4"),
    ],
)

iblmulc1 = dict(
    label="iblmulc1", lean="MeasureTheory.Integrable.mul__const", module=INTG,
    text="A constant multiple on the right of an integrable function is "
    "integrable.  Compare ~ iblmulc2 .",
    hyps=[HC, HB, HI],
    concl="|- ( ph -> ( x e. A |-> ( B x. C ) ) e. L^1 )",
    dvlines=DVS,
    steps=[
        ("l", "iblmulc2", "c b i"),
        ("mbi", "iblmbf", "",
         "|- ( ( x e. A |-> B ) e. L^1 -> ( x e. A |-> B ) e. MblFn )"),
        ("mb", "syl", "i mbi"),
        ("bc", "mbfmptcl", "mb b"),
        ("cx", "adantr", "c", f"|- ( {PX} -> C e. CC )"),
        ("m3", "mulcomd", "cx bc"),
        ("m4", "mpteq2dva", "m3",
         "|- ( ph -> ( x e. A |-> ( C x. B ) ) = "
         "( x e. A |-> ( B x. C ) ) )"),
        ("qed", "eqeltrrd", "m4 l"),
    ],
)

DIVPRE = [
    ("r", "reccld", "c z"),
    ("mbi", "iblmbf", "",
     "|- ( ( x e. A |-> B ) e. L^1 -> ( x e. A |-> B ) e. MblFn )"),
    ("mb", "syl", "i mbi"),
    ("bc", "mbfmptcl", "mb b"),
    ("cx", "adantr", "c", f"|- ( {PX} -> C e. CC )"),
    ("zx", "adantr", "z", f"|- ( {PX} -> C =/= 0 )"),
    ("d3", "divrecd", "bc cx zx"),
]

itgdivc = dict(
    label="itgdivc", lean="MeasureTheory.integral__div", module=BOCH,
    text="Divide an integral by a nonzero constant.",
    hyps=[HC, HZ, HB, HI],
    concl=f"|- ( ph -> ( {SA} / C ) = S. A ( B / C ) _d x )",
    dvlines=DVS,
    steps=DIVPRE + [
        ("s", "itgcl", "b i"),
        ("d1", "divrecd", "s c z"),
        ("d2", "itgmulc1", "r b i"),
        ("d4", "itgeq2dv", "d3",
         "|- ( ph -> S. A ( B / C ) _d x = S. A ( B x. ( 1 / C ) ) _d x )"),
        ("t", "eqtrd", "d1 d2"),
        ("qed", "eqtr4d", "t d4"),
    ],
)

ibldivc = dict(
    label="ibldivc", lean="MeasureTheory.Integrable.div__const", module=INTG,
    text="An integrable function divided by a nonzero constant is "
    "integrable.",
    hyps=[HC, HZ, HB, HI],
    concl="|- ( ph -> ( x e. A |-> ( B / C ) ) e. L^1 )",
    dvlines=DVS,
    steps=DIVPRE + [
        ("l", "iblmulc1", "r b i"),
        ("m4", "mpteq2dva", "d3",
         "|- ( ph -> ( x e. A |-> ( B / C ) ) = "
         "( x e. A |-> ( B x. ( 1 / C ) ) ) )"),
        ("qed", "eqeltrd", "m4 l"),
    ],
)

itgle0 = dict(
    label="itgle0", lean="MeasureTheory.setIntegral__nonpos", module=BSET,
    text="The integral of a nonpositive function is nonpositive.  Compare "
    "~ itgge0 .",
    hyps=[("i", HI[1]), ("b", f"|- ( {PX} -> B e. RR )"),
          ("n", f"|- ( {PX} -> B <_ 0 )")],
    concl=f"|- ( ph -> {SA} <_ 0 )",
    dvlines=["$d x A $.", "$d x ph $."],
    steps=[
        ("nb0", "le0neg1d", "b"),
        ("nb", "mpbid", "n nb0"),
        ("li", "iblneg", "b i"),
        ("rn", "renegcld", "b"),
        ("g", "itgge0", "li rn nb"),
        ("ng", "itgneg", "b i"),
        ("g2", "breqtrrd", "g ng"),
        ("sr", "itgrecl", "b i"),
        ("le", "le0neg1d", "sr"),
        ("qed", "mpbird", "g2 le"),
    ],
)

RB = "S. A ( Re ` B ) _d x"
IB = "S. A ( Im ` B ) _d x"
itgcj = dict(
    label="itgcj", lean="integral__conj", module=BCLM,
    text="The integral of the complex conjugate of a function is the "
    "conjugate of its integral.",
    hyps=[HB, HI],
    concl=f"|- ( ph -> ( * ` {SA} ) = S. A ( * ` B ) _d x )",
    dvlines=["$d x A $.", "$d x ph $.", "$d x V $."],
    steps=[
        ("s", "itgcl", "b i"),
        ("mbi", "iblmbf", "",
         "|- ( ( x e. A |-> B ) e. L^1 -> ( x e. A |-> B ) e. MblFn )"),
        ("mb", "syl", "i mbi"),
        ("bc", "mbfmptcl", "mb b"),
        ("cb", "cjcld", "bc"),
        ("rer", "recld", "bc"),
        ("imr", "imcld", "bc"),
        ("cn", "iblcn", "bc"),
        ("ri", "mpbid", "i cn"),
        ("rl", "simpld", "ri"),
        ("il", "simprd", "ri"),
        ("iln", "iblneg", "imr il"),
        ("rci", "recj", "",
         "|- ( B e. CC -> ( Re ` ( * ` B ) ) = ( Re ` B ) )"),
        ("rc", "syl", "bc rci"),
        ("ici", "imcj", "",
         "|- ( B e. CC -> ( Im ` ( * ` B ) ) = -u ( Im ` B ) )"),
        ("ic", "syl", "bc ici"),
        ("rm", "mpteq2dva", "rc",
         "|- ( ph -> ( x e. A |-> ( Re ` ( * ` B ) ) ) = "
         "( x e. A |-> ( Re ` B ) ) )"),
        ("rcl", "eqeltrd", "rm rl"),
        ("im", "mpteq2dva", "ic",
         "|- ( ph -> ( x e. A |-> ( Im ` ( * ` B ) ) ) = "
         "( x e. A |-> -u ( Im ` B ) ) )"),
        ("icl", "eqeltrd", "im iln"),
        ("rcic", "jca", "rcl icl"),
        ("cn2", "iblcn", "cb"),
        ("cl", "mpbird", "rcic cn2"),
        ("cv", "itgcnval", "cb cl"),
        ("e1", "itgeq2dv", "rc",
         f"|- ( ph -> S. A ( Re ` ( * ` B ) ) _d x = {RB} )"),
        ("e2", "itgeq2dv", "ic",
         "|- ( ph -> S. A ( Im ` ( * ` B ) ) _d x = "
         "S. A -u ( Im ` B ) _d x )"),
        ("e3", "itgneg", "imr il"),
        ("e4", "eqtr4d", "e2 e3"),
        ("e5", "oveq2d", "e4",
         "|- ( ph -> ( _i x. S. A ( Im ` ( * ` B ) ) _d x ) = "
         f"( _i x. -u {IB} ) )"),
        ("e6", "oveq12d", "e1 e5",
         "|- ( ph -> ( S. A ( Re ` ( * ` B ) ) _d x + "
         "( _i x. S. A ( Im ` ( * ` B ) ) _d x ) ) = "
         f"( {RB} + ( _i x. -u {IB} ) ) )"),
        ("ii", "ax-icn", ""),
        ("ic1", "a1i", "ii", "|- ( ph -> _i e. CC )"),
        ("gr", "itgcl", "rer rl"),
        ("gi", "itgcl", "imr il"),
        ("e7", "mulneg2d", "ic1 gi"),
        ("e8", "oveq2d", "e7",
         f"|- ( ph -> ( {RB} + ( _i x. -u {IB} ) ) = "
         f"( {RB} + -u ( _i x. {IB} ) ) )"),
        ("mi", "mulcld", "ic1 gi"),
        ("e9", "negsubd", "gr mi"),
        ("t1", "3eqtrd", "cv e6 e8"),
        ("t2", "eqtrd", "t1 e9"),
        ("rmi", "remim", "",
         f"|- ( {SA} e. CC -> ( * ` {SA} ) = "
         f"( ( Re ` {SA} ) - ( _i x. ( Im ` {SA} ) ) ) )"),
        ("c1", "syl", "s rmi"),
        ("re", "itgre", "b i"),
        ("imi", "itgim", "b i"),
        ("c2", "oveq2d", "imi",
         f"|- ( ph -> ( _i x. ( Im ` {SA} ) ) = ( _i x. {IB} ) )"),
        ("c3", "oveq12d", "re c2",
         f"|- ( ph -> ( ( Re ` {SA} ) - ( _i x. ( Im ` {SA} ) ) ) = "
         f"( {RB} - ( _i x. {IB} ) ) )"),
        ("c4", "eqtrd", "c1 c3"),
        ("qed", "eqtr4d", "c4 t2"),
    ],
)

D_AB = di("A", "B", "D")
D_AC = di("A", "C", "D")
D_CB = di("C", "B", "D")
ditgsubl = dict(
    label="ditgsubl", lean="intervalIntegral.integral__interval__sub__left",
    module=IVL,
    text="The difference of two directed integrals with the same lower "
    "limit is a directed integral between their upper limits.  Compare "
    "~ ditgsplit .",
    hyps=[DX, DY, DA, DB, ("c", "|- ( ph -> C e. ( X [,] Y ) )"),
          dmem("d", "D"), dibl("i", "D")],
    concl=f"|- ( ph -> ( {D_AB} - {D_AC} ) = {D_CB} )",
    dvlines=DVD + ["$d x C $."],
    steps=[
        ("sp", "ditgsplit", "x y a c b d i"),
        ("g1", "ditgcl", "x y a c d i"),
        ("g2", "ditgcl", "x y c b d i"),
        ("o", "oveq1d", "sp",
         f"|- ( ph -> ( {D_AB} - {D_AC} ) = "
         f"( ( {D_AC} + {D_CB} ) - {D_AC} ) )"),
        ("p", "pncan2d", "g1 g2"),
        ("qed", "eqtrd", "o p"),
    ],
)


def binop(label, lean, text, op, ibl, itg, alg):
    """Returns a theorem splitting a directed integral of C op D ."""
    f = f"( C {op} D )"
    lhs = f"( {di('A', 'B', 'C')} {op} {di('A', 'B', 'D')} )"
    return dict(
        label=label, lean=lean, module=IVL, text=text,
        hyps=[DX, DY, DA, DB, dmem("c", "C"), dibl("i", "C"),
              dmem("d", "D"), dibl("j", "D")],
        concl=f"|- ( ph -> {di('A', 'B', f)} = {lhs} )",
        dvlines=DVD,
        steps=basics() + res("C", "c", "i") + res("D", "d", "j") + [
            ("ve", "ovex", "", f"|- {f} e. _V"),
            ("v", "a1i", "ve",
             f"|- ( ( ph /\\ x e. {OXY} ) -> {f} e. _V )"),
            ("l", ibl, "c i d j"),
        ] + expand("S", f, "v", "l") + expand("C", "C", "c", "i")
        + expand("D", "D", "d", "j") + [
            ("ab", itg, "cCb lCb cDb lDb"),
            ("aa", itg, "cCa lCa cDa lDa"),
            ("r2", "oveq12d", "ab aa",
             f"|- ( ph -> {diff(f)} = "
             f"( ( {si('X', 'B', 'C')} {op} {si('X', 'B', 'D')} ) - "
             f"( {si('X', 'A', 'C')} {op} {si('X', 'A', 'D')} ) ) )"),
            ("r3", alg, "gCb gDb gCa gDa"),
            ("r4", "oveq12d", "eC eD",
             f"|- ( ph -> {lhs} = ( {diff('C')} {op} {diff('D')} ) )"),
            ("t", "3eqtrd", "eS r2 r3"),
            ("qed", "eqtr4d", "t r4"),
        ],
    )


ditgadd = binop(
    "ditgadd", "intervalIntegral.integral__add",
    "The directed integral of a sum is the sum of the directed integrals.  "
    "Compare ~ itgadd .", "+", "ibladd", "itgadd", "addsub4d")
ditgsub = binop(
    "ditgsub", "intervalIntegral.integral__sub",
    "The directed integral of a difference is the difference of the "
    "directed integrals.  Compare ~ itgsub .", "-", "iblsub", "itgsub",
    "sub4d")

NC = "-u C"
ditgneg2 = dict(
    label="ditgneg2", lean="intervalIntegral.integral__neg", module=IVL,
    text="The directed integral of the negative of a function is the "
    "negative of its directed integral.  Compare ~ itgneg and, for "
    "reversed limits, ~ ditgneg .",
    hyps=[DX, DY, DA, DB, dmem("c", "C"), dibl("i", "C")],
    concl=f"|- ( ph -> -u {di('A', 'B', 'C')} = {di('A', 'B', NC)} )",
    dvlines=DVD,
    steps=basics() + res("C", "c", "i") + [
        ("ve", "negex", "", "|- -u C e. _V"),
        ("v", "a1i", "ve", f"|- ( ( ph /\\ x e. {OXY} ) -> -u C e. _V )"),
        ("l", "iblneg", "c i"),
    ] + expand("N", NC, "v", "l") + expand("C", "C", "c", "i") + [
        ("nb", "itgneg", "cCb lCb"),
        ("na", "itgneg", "cCa lCa"),
        ("n1", "negeqd", "eC"),
        ("n2", "negsubdi2d", "gCb gCa"),
        ("n3", "neg2subd", "gCb gCa"),
        ("n4", "eqcomd", "n3"),
        ("t1", "3eqtrd", "n1 n2 n4"),
        ("o", "oveq12d", "nb na",
         f"|- ( ph -> ( -u {si('X', 'B', 'C')} - -u {si('X', 'A', 'C')} ) "
         f"= {diff(NC)} )"),
        ("t", "eqtrd", "t1 o"),
        ("qed", "eqtr4d", "t eN"),
    ],
)

CD = "( C x. D )"
ditgmulc2 = dict(
    label="ditgmulc2", lean="intervalIntegral.integral__const__mul",
    module=IVL,
    text="Multiply a directed integral by a constant.  Compare "
    "~ itgmulc2 .",
    hyps=[DX, DY, DA, DB, ("k", "|- ( ph -> C e. CC )"), dmem("d", "D"),
          dibl("j", "D")],
    concl=f"|- ( ph -> ( C x. {D_AB} ) = {di('A', 'B', CD)} )",
    dvlines=DVD + ["$d x C $."],
    steps=basics() + res("D", "d", "j") + [
        ("ve", "ovex", "", f"|- {CD} e. _V"),
        ("v", "a1i", "ve", f"|- ( ( ph /\\ x e. {OXY} ) -> {CD} e. _V )"),
        ("l", "iblmulc2", "k d j"),
    ] + expand("M", CD, "v", "l") + expand("D", "D", "d", "j") + [
        ("kb", "itgmulc2", "k cDb lDb"),
        ("ka", "itgmulc2", "k cDa lDa"),
        ("o1", "oveq2d", "eD",
         f"|- ( ph -> ( C x. {D_AB} ) = ( C x. {diff('D')} ) )"),
        ("o2", "subdid", "k gDb gDa"),
        ("o3", "oveq12d", "kb ka",
         f"|- ( ph -> ( ( C x. {si('X', 'B', 'D')} ) - "
         f"( C x. {si('X', 'A', 'D')} ) ) = {diff(CD)} )"),
        ("t", "3eqtrd", "o1 o2 o3"),
        ("qed", "eqtr4d", "t eM"),
    ],
)


P1 = "( ph /\\ A <_ B )"
P2 = "( ph /\\ B <_ A )"


def cases(f, rhs, extra):
    """Returns the steps lifting the hypotheses a, b and those in extra
    into both cases, with d1 and d2 the directed integral as a Lebesgue
    integral."""
    out = []
    for n, p, le in (("1", P1, "A <_ B"), ("2", P2, "B <_ A")):
        out += [
            (f"a{n}", "adantr", "a", f"|- ( {p} -> A e. RR )"),
            (f"b{n}", "adantr", "b", f"|- ( {p} -> B e. RR )"),
            (f"l{n}", "simpr", "", f"|- ( {p} -> {le} )"),
        ]
        for h, s in extra:
            out.append((f"{h}{n}", "adantr", h, f"|- ( {p} -> {s} )"))
    out += [
        ("d1", "ditgpos", "l1",
         f"|- ( {P1} -> {di('A', 'B', f)} = {si('A', 'B', f)} )"),
        ("d2", "ditgneg", "l2 b2 a2",
         f"|- ( {P2} -> {di('A', 'B', f)} = -u {si('B', 'A', f)} )"),
    ]
    return out


def cst(p, lo, hi, hlo, hhi, hle, hc, t):
    """Returns steps ending in q{t}, the integral of C over ( lo (,) hi )."""
    io = f"( {lo} (,) {hi} )"
    vol = f"( vol ` {io} )"
    return [
        (f"v{t}i", "volioo", "",
         f"|- ( ( {lo} e. RR /\\ {hi} e. RR /\\ {lo} <_ {hi} ) -> "
         f"{vol} = ( {hi} - {lo} ) )"),
        (f"v{t}", "syl3anc", f"{hlo} {hhi} {hle} v{t}i"),
        (f"r{t}", "resubcld", f"{hhi} {hlo}"),
        (f"w{t}", "eqeltrd", f"v{t} r{t}"),
        (f"m{t}i", "ioombl", "", f"|- {io} e. dom vol"),
        (f"m{t}", "a1i", f"m{t}i", f"|- ( {p} -> {io} e. dom vol )"),
        (f"k{t}i", "itgconst", "",
         f"|- ( ( {io} e. dom vol /\\ {vol} e. RR /\\ C e. CC ) -> "
         f"S. {io} C _d x = ( C x. {vol} ) )"),
        (f"k{t}", "syl3anc", f"m{t} w{t} {hc} k{t}i"),
        (f"o{t}", "oveq2d", f"v{t}",
         f"|- ( {p} -> ( C x. {vol} ) = ( C x. ( {hi} - {lo} ) ) )"),
        (f"q{t}", "eqtrd", f"k{t} o{t}"),
    ]


DVC = ["$d x A $.", "$d x B $.", "$d x C $.", "$d x ph $."]
ditgconst = dict(
    label="ditgconst", lean="intervalIntegral.integral__const", module=IVL,
    text="The directed integral of a constant.  Compare ~ itgconst .",
    hyps=[("a", "|- ( ph -> A e. RR )"), ("b", "|- ( ph -> B e. RR )"),
          HC],
    concl=f"|- ( ph -> {di('A', 'B', 'C')} = ( C x. ( B - A ) ) )",
    dvlines=DVC,
    steps=cases("C", None, [("c", "C e. CC")])
    + cst(P1, "A", "B", "a1", "b1", "l1", "c1", "1")
    + cst(P2, "B", "A", "b2", "a2", "l2", "c2", "2") + [
        ("h1", "eqtrd", "d1 q1"),
        ("n2", "negeqd", "q2"),
        ("s2", "recnd", "r2"),
        ("e2", "mulneg2d", "c2 s2"),
        ("e2r", "eqcomd", "e2"),
        ("ac", "recnd", "a2"),
        ("bc", "recnd", "b2"),
        ("f2", "negsubdi2d", "ac bc"),
        ("g2", "oveq2d", "f2",
         f"|- ( {P2} -> ( C x. -u ( A - B ) ) = ( C x. ( B - A ) ) )"),
        ("t2", "3eqtrd", "d2 n2 e2r"),
        ("h2", "eqtrd", "t2 g2"),
        ("qed", "lecasei", "a b h1 h2"),
    ],
)

ditg1 = dict(
    label="ditg1", lean="integral__one", module=SPEC,
    text="The directed integral of ` 1 ` from ` A ` to ` B ` is "
    "` ( B - A ) ` .",
    hyps=[("a", "|- ( ph -> A e. RR )"), ("b", "|- ( ph -> B e. RR )")],
    concl=f"|- ( ph -> {di('A', 'B', '1')} = ( B - A ) )",
    dvlines=["$d x A $.", "$d x B $.", "$d x ph $."],
    steps=[
        ("o", "1cnd", "", "|- ( ph -> 1 e. CC )"),
        ("k", "ditgconst", "a b o",
         f"|- ( ph -> {di('A', 'B', '1')} = ( 1 x. ( B - A ) ) )"),
        ("r", "resubcld", "b a"),
        ("rc", "recnd", "r"),
        ("m", "mullidd", "rc"),
        ("qed", "eqtrd", "k m"),
    ],
)

XN = "( x ^ N )"
N1 = "( N + 1 )"


def pw(p, lo, hi, hlo, hhi, hle, hn, t):
    """Returns steps ending in q{t}, the integral of x ^ N over
    ( lo (,) hi )."""
    pp = f"( {p} /\\ x e. ( {lo} [,] {hi} ) )"
    return [
        (f"s{t}i", "iccssre", "",
         f"|- ( ( {lo} e. RR /\\ {hi} e. RR ) -> ( {lo} [,] {hi} ) C_ RR )"),
        (f"s{t}", "syl2anc", f"{hlo} {hhi} s{t}i"),
        (f"x{t}", "sselda", f"s{t}", f"|- ( {pp} -> x e. RR )"),
        (f"y{t}", "recnd", f"x{t}"),
        (f"z{t}", "adantr", hn, f"|- ( {pp} -> N e. NN0 )"),
        (f"e{t}", "expcld", f"y{t} z{t}"),
        (f"i{t}", "itgioo", f"{hlo} {hhi} e{t}"),
        (f"p{t}", "itgpowd", f"{hlo} {hhi} {hle} {hn}",
         f"|- ( {p} -> S. ( {lo} [,] {hi} ) {XN} _d x = "
         f"( ( ( {hi} ^ {N1} ) - ( {lo} ^ {N1} ) ) / {N1} ) )"),
        (f"q{t}", "eqtrd", f"i{t} p{t}"),
    ]


BP = f"( B ^ {N1} )"
AP = f"( A ^ {N1} )"
ditgpow = dict(
    label="ditgpow", lean="integral__pow", module=SPEC,
    text="The directed integral of a monomial.  Compare ~ itgpowd .",
    hyps=[("a", "|- ( ph -> A e. RR )"), ("b", "|- ( ph -> B e. RR )"),
          ("n", "|- ( ph -> N e. NN0 )")],
    concl=f"|- ( ph -> {di('A', 'B', XN)} = ( ( {BP} - {AP} ) / {N1} ) )",
    dvlines=["$d x A $.", "$d x B $.", "$d x N $.", "$d x ph $."],
    steps=cases(XN, None, [("n", "N e. NN0")])
    + pw(P1, "A", "B", "a1", "b1", "l1", "n1", "1")
    + pw(P2, "B", "A", "b2", "a2", "l2", "n2", "2") + [
        ("h1", "eqtrd", "d1 q1"),
        ("g2", "negeqd", "q2"),
        ("npi", "peano2nn0", "", f"|- ( N e. NN0 -> {N1} e. NN0 )"),
        ("n3", "syl", "n2 npi"),
        ("nni", "nn0p1nn", "", f"|- ( N e. NN0 -> {N1} e. NN )"),
        ("nn", "syl", "n2 nni"),
        ("nc", "nncnd", "nn"),
        ("nz", "nnne0d", "nn"),
        ("ac", "recnd", "a2"),
        ("bc", "recnd", "b2"),
        ("ap", "expcld", "ac n3"),
        ("bp", "expcld", "bc n3"),
        ("df", "subcld", "ap bp"),
        ("dn", "divnegd", "df nc nz"),
        ("ng", "negsubdi2d", "ap bp"),
        ("o2", "oveq1d", "ng",
         f"|- ( {P2} -> ( -u ( {AP} - {BP} ) / {N1} ) = "
         f"( ( {BP} - {AP} ) / {N1} ) )"),
        ("t2", "3eqtrd", "d2 g2 dn"),
        ("h2", "eqtrd", "t2 o2"),
        ("qed", "lecasei", "a b h1 h2"),
    ],
)

ditgid = dict(
    label="ditgid", lean="integral__id", module=SPEC,
    text="The directed integral of the identity function.",
    hyps=[("a", "|- ( ph -> A e. RR )"), ("b", "|- ( ph -> B e. RR )")],
    concl=f"|- ( ph -> {di('A', 'B', 'x')} = "
    "( ( ( B ^ 2 ) - ( A ^ 2 ) ) / 2 ) )",
    dvlines=["$d x A $.", "$d x B $.", "$d x ph $."],
    steps=[
        ("o", "1nn0", ""),
        ("on", "a1i", "o", "|- ( ph -> 1 e. NN0 )"),
        ("p", "ditgpow", "a b on",
         f"|- ( ph -> {di('A', 'B', '( x ^ 1 )')} = "
         "( ( ( B ^ ( 1 + 1 ) ) - ( A ^ ( 1 + 1 ) ) ) / ( 1 + 1 ) ) )"),
        ("r", "simpr", "", "|- ( ( ph /\\ x e. RR ) -> x e. RR )"),
        ("rc", "recnd", "r"),
        ("ei", "exp1", "", "|- ( x e. CC -> ( x ^ 1 ) = x )"),
        ("e", "syl", "rc ei"),
        ("q", "ditgeq3dv", "e",
         f"|- ( ph -> {di('A', 'B', '( x ^ 1 )')} = {di('A', 'B', 'x')} )"),
        ("t", "1p1e2", ""),
        ("e1", "oveq2i", "t", "|- ( B ^ ( 1 + 1 ) ) = ( B ^ 2 )"),
        ("e2", "oveq2i", "t", "|- ( A ^ ( 1 + 1 ) ) = ( A ^ 2 )"),
        ("e3", "oveq12i", "e1 e2",
         "|- ( ( B ^ ( 1 + 1 ) ) - ( A ^ ( 1 + 1 ) ) ) = "
         "( ( B ^ 2 ) - ( A ^ 2 ) )"),
        ("e4", "oveq12i", "e3 t",
         "|- ( ( ( B ^ ( 1 + 1 ) ) - ( A ^ ( 1 + 1 ) ) ) / ( 1 + 1 ) ) = "
         "( ( ( B ^ 2 ) - ( A ^ 2 ) ) / 2 )"),
        ("f", "eqtrdi", "p e4"),
        ("qed", "eqtr3d", "q f"),
    ],
)

OAB = "( A (,) B )"
HL = ("l", "|- ( ph -> A <_ B )")
DVO = ["$d x A $.", "$d x B $.", "$d x ph $."]
ditgabs = dict(
    label="ditgabs", lean="intervalIntegral.abs__integral__le__integral__abs",
    module=IVL,
    text="The absolute value of a directed integral with ` A <_ B ` is at "
    "most the directed integral of the absolute value.  Compare ~ itgabs .",
    hyps=[HL, ("c", f"|- ( ( ph /\\ x e. {OAB} ) -> C e. V )"),
          ("i", f"|- ( ph -> ( x e. {OAB} |-> C ) e. L^1 )")],
    concl=f"|- ( ph -> ( abs ` {di('A', 'B', 'C')} ) <_ "
    f"{di('A', 'B', '( abs ` C )')} )",
    dvlines=DVO + ["$d x V $."],
    steps=[
        ("p", "ditgpos", "l",
         f"|- ( ph -> {di('A', 'B', 'C')} = {si('A', 'B', 'C')} )"),
        ("q", "ditgpos", "l",
         f"|- ( ph -> {di('A', 'B', '( abs ` C )')} = "
         f"{si('A', 'B', '( abs ` C )')} )"),
        ("t", "itgabs", "c i"),
        ("f", "fveq2d", "p",
         f"|- ( ph -> ( abs ` {di('A', 'B', 'C')} ) = "
         f"( abs ` {si('A', 'B', 'C')} ) )"),
        ("g", "eqbrtrd", "f t"),
        ("qed", "breqtrrd", "g q"),
    ],
)

ditgle = dict(
    label="ditgle", lean="intervalIntegral.integral__mono__on__of__le__Ioo",
    module=IVL,
    text="Monotonicity of the directed integral with ` A <_ B ` .  Compare "
    "~ itgle .",
    hyps=[HL, ("i", f"|- ( ph -> ( x e. {OAB} |-> C ) e. L^1 )"),
          ("j", f"|- ( ph -> ( x e. {OAB} |-> D ) e. L^1 )"),
          ("c", f"|- ( ( ph /\\ x e. {OAB} ) -> C e. RR )"),
          ("d", f"|- ( ( ph /\\ x e. {OAB} ) -> D e. RR )"),
          ("e", f"|- ( ( ph /\\ x e. {OAB} ) -> C <_ D )")],
    concl=f"|- ( ph -> {di('A', 'B', 'C')} <_ {di('A', 'B', 'D')} )",
    dvlines=DVO,
    steps=[
        ("t", "itgle", "i j c d e"),
        ("p", "ditgpos", "l",
         f"|- ( ph -> {di('A', 'B', 'C')} = {si('A', 'B', 'C')} )"),
        ("q", "ditgpos", "l",
         f"|- ( ph -> {di('A', 'B', 'D')} = {si('A', 'B', 'D')} )"),
        ("qed", "3brtr4d", "t p q"),
    ],
)

ditgge0 = dict(
    label="ditgge0", lean="intervalIntegral.integral__nonneg", module=IVL,
    text="The directed integral of a nonnegative function with ` A <_ B ` "
    "is nonnegative.  Compare ~ itgge0 .",
    hyps=[HL, ("i", f"|- ( ph -> ( x e. {OAB} |-> C ) e. L^1 )"),
          ("c", f"|- ( ( ph /\\ x e. {OAB} ) -> C e. RR )"),
          ("z", f"|- ( ( ph /\\ x e. {OAB} ) -> 0 <_ C )")],
    concl=f"|- ( ph -> 0 <_ {di('A', 'B', 'C')} )",
    dvlines=DVO,
    steps=[
        ("t", "itgge0", "i c z"),
        ("p", "ditgpos", "l",
         f"|- ( ph -> {di('A', 'B', 'C')} = {si('A', 'B', 'C')} )"),
        ("qed", "breqtrrd", "t p"),
    ],
)

ALL = [itgmulc1, iblmulc1, itgdivc, ibldivc, itgle0, itgcj, ditgsubl,
       ditgadd, ditgsub, ditgneg2, ditgmulc2, ditgconst, ditg1, ditgpow,
       ditgid, ditgabs, ditgle, ditgge0]
