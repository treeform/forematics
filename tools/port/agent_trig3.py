"""Cosine and sine of pi/8, pi/16 and pi/32 as nested square roots, from
two half-angle helpers."""
AUTHOR = "opus"
MBASIC = "Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic"

H = "( B / 2 )"
D = "( cos ` B )"
HB = ("b", "|- ( ph -> B e. RR+ )")
HL = ("l", "|- ( ph -> B <_ _pi )")
HC = ("c", f"|- ( ph -> ( 2 x. {D} ) = C )")


def half(fn, op):
    """Steps common to both helpers, up to the square of ` ( fn ` H ) ` ."""
    F = f"( {fn} ` {H} )"
    E = f"( ( 1 {op} {D} ) / 2 )"
    return [
        ("two", "a1i", "2rp", "|- ( ph -> 2 e. RR+ )"),
        ("hp", "rpdivcld", "b two", f"|- ( ph -> {H} e. RR+ )"),
        ("hr", "rpred", "hp"),
        ("hc", "recnd", "hr"),
        ("br", "rpred", "b"),
        ("bc", "recnd", "br"),
        ("pr", "a1i", "pire", "|- ( ph -> _pi e. RR )"),
        ("hl", "lediv1dd", "br pr two l"),
        ("h0", "rpge0d", "hp"),
        ("tc", "a1i", "2cn", "|- ( ph -> 2 e. CC )"),
        ("tz", "a1i", "2ne0", "|- ( ph -> 2 =/= 0 )"),
        ("dr", "recoscld", "br"),
        ("dc", "recnd", "dr"),
        ("fr", f"re{fn}cld" if fn == "sin" else "recoscld", "hr"),
        ("q0", f"{fn}sqcos2t" if fn == "sin" else "cossqcos2t", "",
         f"|- ( {H} e. CC -> ( {F} ^ 2 ) = ( ( 1 / 2 ) {op} "
         f"( ( cos ` ( 2 x. {H} ) ) / 2 ) ) )"),
        ("q0d", "syl", "hc q0"),
        ("q1", "divcan2d", "bc tc tz"),
        ("q1c", "fveq2d", "q1", f"|- ( ph -> ( cos ` ( 2 x. {H} ) ) = {D} )"),
        ("q1d", "oveq1d", "q1c",
         f"|- ( ph -> ( ( cos ` ( 2 x. {H} ) ) / 2 ) = ( {D} / 2 ) )"),
        ("q1e", "oveq2d", "q1d",
         f"|- ( ph -> ( ( 1 / 2 ) {op} ( ( cos ` ( 2 x. {H} ) ) / 2 ) ) = "
         f"( ( 1 / 2 ) {op} ( {D} / 2 ) ) )"),
        ("one", "a1i", "ax-1cn", "|- ( ph -> 1 e. CC )"),
        ("q3", "divdird" if op == "+" else "divsubdird", "one dc tc tz"),
        ("od", "addcld" if op == "+" else "subcld", "one dc"),
        ("q4", "divcan5d", "od tc tc tz tz",
         f"|- ( ph -> ( ( 2 x. ( 1 {op} {D} ) ) / ( 2 x. 2 ) ) = {E} )"),
        ("q5", "adddid" if op == "+" else "subdid", "tc one dc"),
        ("t1", "a1i", "2t1e2", "|- ( ph -> ( 2 x. 1 ) = 2 )"),
        ("q6", "oveq12d", "t1 c",
         f"|- ( ph -> ( ( 2 x. 1 ) {op} ( 2 x. {D} ) ) = ( 2 {op} C ) )"),
        ("q7", "eqtrd", "q5 q6"),
        ("q8", "a1i", "2t2e4", "|- ( ph -> ( 2 x. 2 ) = 4 )"),
        ("q9", "oveq12d", "q7 q8",
         f"|- ( ph -> ( ( 2 x. ( 1 {op} {D} ) ) / ( 2 x. 2 ) ) = "
         f"( ( 2 {op} C ) / 4 ) )"),
        ("q10", "eqtr3d", "q9 q4"),
        ("q11", "eqtrd", "q10 q3"),
        ("s", "eqtrd", "q0d q1e"),
        ("t", "eqtr4d", "s q11"),
        ("t2", "a1i", "2re", "|- ( ph -> 2 e. RR )"),
        ("cr0", "remulcld", "t2 dr", f"|- ( ph -> ( 2 x. {D} ) e. RR )"),
    ]


def finish(fn, op):
    """Steps from the square and the sign of ` ( fn ` H ) ` to the root."""
    F = f"( {fn} ` {H} )"
    R = f"( sqrt ` ( 2 {op} C ) )"
    return [
        ("cr", "eqeltrrd", "c cr0"),
        ("tr", "readdcld" if op == "+" else "resubcld", "t2 cr"),
        ("k4", "a1i", "4nn", "|- ( ph -> 4 e. NN )"),
        ("f4", "nnrpd", "k4"),
        ("g1", "sqge0d", "fr"),
        ("g2", "breqtrd", "g1 t"),
        ("g3", "ge0divd", "tr f4"),
        ("g4", "mpbird", "g2 g3"),
        ("u1", "sqrtsqd", "fr fg"),
        ("u2", "fveq2d", "t",
         f"|- ( ph -> ( sqrt ` ( {F} ^ 2 ) ) = "
         f"( sqrt ` ( ( 2 {op} C ) / 4 ) ) )"),
        ("u3", "sqrtdivd", "tr g4 f4"),
        ("s4", "a1i", "sqrt4", "|- ( ph -> ( sqrt ` 4 ) = 2 )"),
        ("u4", "oveq2d", "s4",
         f"|- ( ph -> ( {R} / ( sqrt ` 4 ) ) = ( {R} / 2 ) )"),
        ("u5", "eqtr3d", "u1 u2"),
        ("qed", "3eqtrd", "u5 u3 u4"),
    ]


def ivl(lo, hi, nlo, nhi):
    """Steps proving ` ( ph -> H e. ( lo [,] hi ) ) ` as step m."""
    return [
        ("e0", "elicc2", "",
         f"|- ( ( {lo} e. RR /\\ {hi} e. RR ) -> ( {H} e. ( {lo} [,] {hi} ) "
         f"<-> ( {H} e. RR /\\ {lo} <_ {H} /\\ {H} <_ {hi} ) ) )"),
        ("e1", "syl2anc", "lo0 hi0 e0"),
        ("j", "3jca", f"hr {nlo} {nhi}"),
        ("m", "mpbird", "j e1"),
    ]


PIH = [
    ("pp", "a1i", "pirp", "|- ( ph -> _pi e. RR+ )"),
    ("hpp", "rpdivcld", "pp two", "|- ( ph -> ( _pi / 2 ) e. RR+ )"),
]

coshalfsqrt = dict(
    label="coshalfsqrt", lean=None, module=MBASIC,
    text="Half-angle formula for the cosine with the doubled cosine as a "
    "parameter, for an angle in ` ( 0 (,] _pi ) ` .  Helper for "
    "Mathlib's \"Real.cos__pi__div__eight\" and its siblings; a form of "
    "\"Real.cos__half\" and of ~ cos2h .",
    hyps=[HB, HL, HC],
    concl=f"|- ( ph -> ( cos ` {H} ) = ( ( sqrt ` ( 2 + C ) ) / 2 ) )",
    steps=half("cos", "+") + PIH + [
        ("hi0", "rpred", "hpp"),
        ("hp0", "rpge0d", "hpp"),
        ("nl", "le0neg2d", "hi0"),
        ("nl2", "mpbid", "hp0 nl"),
        ("lo0", "renegcld", "hi0"),
        ("z", "0red", "", "|- ( ph -> 0 e. RR )"),
        ("lo", "letrd", "lo0 z hr nl2 h0"),
    ] + ivl("-u ( _pi / 2 )", "( _pi / 2 )", "lo", "hl") + [
        ("fg0", "cosq14ge0", "",
         f"|- ( {H} e. ( -u ( _pi / 2 ) [,] ( _pi / 2 ) ) -> "
         f"0 <_ ( cos ` {H} ) )"),
        ("fg", "syl", "m fg0"),
    ] + finish("cos", "+"),
)

sinhalfsqrt = dict(
    label="sinhalfsqrt", lean=None, module=MBASIC,
    text="Half-angle formula for the sine with the doubled cosine as a "
    "parameter, for an angle in ` ( 0 (,] _pi ) ` .  Helper for "
    "Mathlib's \"Real.sin__pi__div__eight\" and its siblings; a form of "
    "\"Real.sin__half__eq__sqrt\" and of ~ sin2h .",
    hyps=[HB, HL, HC],
    concl=f"|- ( ph -> ( sin ` {H} ) = ( ( sqrt ` ( 2 - C ) ) / 2 ) )",
    steps=half("sin", "-") + PIH + [
        ("lo0", "0red", "", "|- ( ph -> 0 e. RR )"),
        ("hi0", "a1i", "pire", "|- ( ph -> _pi e. RR )"),
        ("hh0", "rphalflt", "",
         "|- ( _pi e. RR+ -> ( _pi / 2 ) < _pi )"),
        ("hh", "syl", "pp hh0"),
        ("hr2", "rpred", "hpp"),
        ("hh2", "ltled", "hr2 hi0 hh"),
        ("hpi", "letrd", "hr hr2 hi0 hl hh2"),
    ] + ivl("0", "_pi", "h0", "hpi") + [
        ("fg0", "sinq12ge0", "",
         f"|- ( {H} e. ( 0 [,] _pi ) -> 0 <_ ( sin ` {H} ) )"),
        ("fg", "syl", "m fg0"),
    ] + finish("sin", "-"),
)



def prep(steps):
    """Adds a step for every set.mm label used as an a1i hypothesis."""
    names = set()
    out = []
    for st in steps:
        if st[1] == "a1i" and st[2] not in names:
            out.append(("k" + st[2].replace("-", ""), st[2], ""))
            st = (st[0], "a1i", "k" + st[2].replace("-", "")) + tuple(st[3:])
        names.add(st[0])
        out.append(st)
    return out


S2 = "( sqrt ` 2 )"
R8 = f"( sqrt ` ( 2 + {S2} ) )"
R16 = f"( sqrt ` ( 2 + {R8} ) )"


def cc(x, name):
    """Steps proving ` x e. CC ` for a nested root, last step named name."""
    if x == S2:
        return [(name + "r", "sqrt2re", ""), (name, "recni", name + "r")]
    inner = x[len("( sqrt ` ( 2 + "):-len(" ) )")]
    return cc(inner, name + "i") + [
        (name + "a", "addcli", f"k2cn {name}i"),
        (name + "s", "sqrtcl", "",
         f"|- ( ( 2 + {inner} ) e. CC -> {x} e. CC )"),
        (name, "ax-mp", f"{name}a {name}s"),
    ]


def dbl(prev, x, b):
    """Steps proving ` ( 2 x. ( cos ` B ) ) = x ` as step cv, from the
    theorem prev stating ` ( cos ` B ) = ( x / 2 ) ` ."""
    return cc(x, "xc") + [
        ("c0", prev, ""),
        ("c1", "oveq2i", "c0",
         f"|- ( 2 x. ( cos ` {b} ) ) = ( 2 x. ( {x} / 2 ) )"),
        ("c2", "divcan2i", "xc k2cn k2ne0"),
        ("cv", "eqtri", "c1 c2"),
    ]


QUARTER = [
    ("s2r", "sqrt2re", ""),
    ("s2c", "recni", "s2r"),
    ("s2p0", "rpsqrtcl", "", f"|- ( 2 e. RR+ -> {S2} e. RR+ )"),
    ("k2rp", "2rp", ""),
    ("s2p", "ax-mp", "k2rp s2p0"),
    ("s2z0", "rpne0", "", f"|- ( {S2} e. RR+ -> {S2} =/= 0 )"),
    ("s2z", "ax-mp", "s2p s2z0"),
    ("c0", "sincos4thpi", ""),
    ("c1", "simpri", "c0"),
    ("c2", "oveq2i", "c1",
     f"|- ( 2 x. ( cos ` ( _pi / 4 ) ) ) = ( 2 x. ( 1 / {S2} ) )"),
    ("c3", "divreci", "k2cn s2c s2z"),
    ("k0le2", "0le2", ""),
    ("c4a", "sqrtthi", "k2re"),
    ("c4", "ax-mp", "k0le2 c4a"),
    ("c5", "divcan3i", "s2c s2c s2z"),
    ("c6", "oveq1i", "c4", f"|- ( ( {S2} x. {S2} ) / {S2} ) = ( 2 / {S2} )"),
    ("c7", "eqtr3i", "c6 c5"),
    ("c8", "eqtr4i", "c2 c3"),
    ("cv", "eqtri", "c8 c7"),
]


def const(label, lean, fn, n, nn, m, nm, x, csteps):
    """Packs ` ( fn ` ( _pi / m ) ) ` with ` m = n x. 2 ` ."""
    op = "+" if fn == "cos" else "-"
    B = f"( _pi / {n} )"
    val = f"( ( sqrt ` ( 2 {op} {x} ) ) / 2 )"
    T = "T. ->"
    steps = [
        ("k2cn", "2cn", ""),
        ("k2ne0", "2ne0", ""),
        ("k2re", "2re", ""),
        ("kpirp", "pirp", ""),
        ("kpire", "pire", ""),
        ("kpicn", "picn", ""),
    ] + nn + [
        ("nrp0", "nnrp", "", f"|- ( {n} e. NN -> {n} e. RR+ )"),
        ("nrp", "ax-mp", "nn nrp0"),
        ("n10", "nnge1", "", f"|- ( {n} e. NN -> 1 <_ {n} )"),
        ("n1", "ax-mp", "nn n10"),
        ("pb0", "rpdivcl", "",
         f"|- ( ( _pi e. RR+ /\\ {n} e. RR+ ) -> {B} e. RR+ )"),
        ("pb", "mp2an", "kpirp nrp pb0"),
        ("np", "pm3.2i", "nrp n1"),
        ("pl0", "ledivge1le", "",
         f"|- ( ( _pi e. RR /\\ _pi e. RR+ /\\ ( {n} e. RR+ /\\ 1 <_ {n} ) ) "
         f"-> ( _pi <_ _pi -> {B} <_ _pi ) )"),
        ("pl1", "mp3an", "kpire kpirp np pl0"),
        ("pll", "leidi", "kpire"),
        ("pl", "ax-mp", "pll pl1"),
    ] + csteps + [
        ("tb", "a1i", "pb", f"|- ( {T} {B} e. RR+ )"),
        ("tl", "a1i", "pl", f"|- ( {T} {B} <_ _pi )"),
        ("tc", "a1i", "cv",
         f"|- ( {T} ( 2 x. ( cos ` {B} ) ) = {x} )"),
        ("h", f"{fn}halfsqrt", "tb tl tc"),
        ("hm", "mptru", "h"),
        ("ncc0", "nncn", "", f"|- ( {n} e. NN -> {n} e. CC )"),
        ("ncc", "ax-mp", "nn ncc0"),
        ("nz0", "nnne0", "", f"|- ( {n} e. NN -> {n} =/= 0 )"),
        ("nz", "ax-mp", "nn nz0"),
        ("ncz", "pm3.2i", "ncc nz"),
        ("k2cz", "2cnne0", ""),
        ("dd0", "divdiv1", "",
         f"|- ( ( _pi e. CC /\\ ( {n} e. CC /\\ {n} =/= 0 ) /\\ "
         f"( 2 e. CC /\\ 2 =/= 0 ) ) -> ( {B} / 2 ) = "
         f"( _pi / ( {n} x. 2 ) ) )"),
        ("dd", "mp3an", "kpicn ncz k2cz dd0"),
    ] + nm + [
        ("dm", "oveq2i", "nm",
         f"|- ( _pi / ( {n} x. 2 ) ) = ( _pi / {m} )"),
        ("de", "eqtri", "dd dm"),
        ("fv", "fveq2i", "de",
         f"|- ( {fn} ` ( {B} / 2 ) ) = ( {fn} ` ( _pi / {m} ) )"),
        ("qed", "eqtr3i", "fv hm"),
    ]
    out = []
    for st in steps:
        if len(st) > 3 and st[3] is None:
            st = st[:3]
        out.append(st)
    return dict(
        label=label, lean=lean, module=MBASIC,
        text=f"The {'cosine' if fn == 'cos' else 'sine'} of ` ( _pi / {m} ) ` "
        "as a nested square root.",
        hyps=[], concl=f"|- ( {fn} ` ( _pi / {m} ) ) = {val}",
        steps=out,
    )


N16 = "; 1 6"
NN4 = [("nn", "4nn", "")]
NN8 = [("nn", "8nn", "")]
NN16 = [("k1nn0", "1nn0", ""), ("k6nn", "6nn", ""),
        ("nn", "decnncl", "k1nn0 k6nn", f"|- {N16} e. NN")]
NM4 = [("nm", "4t2e8", "")]
NM8 = [("nm", "8t2e16", "")]
NM16 = [
    ("k2nn0", "2nn0", ""), ("k1nn0b", "1nn0", ""), ("k6nn0", "6nn0", ""),
    ("n16", "eqid", "", f"|- {N16} = {N16}"),
    ("m1", "mullidi", "k2cn", "|- ( 1 x. 2 ) = 2"),
    ("m2", "oveq1i", "m1", "|- ( ( 1 x. 2 ) + 1 ) = ( 2 + 1 )"),
    ("m3", "2p1e3", ""),
    ("m4", "eqtri", "m2 m3"),
    ("m5", "6t2e12", ""),
    ("nm", "decmul1c", "k2nn0 k1nn0b k6nn0 n16 k2nn0 k1nn0b m4 m5",
     f"|- ( {N16} x. 2 ) = ; 3 2"),
]
LN = "Real.{}__pi__div__{}"
cos8thpi = const("cos8thpi", LN.format("cos", "eight"), "cos", "4", NN4,
                 "8", NM4, S2, QUARTER)
sin8thpi = const("sin8thpi", LN.format("sin", "eight"), "sin", "4", NN4,
                 "8", NM4, S2, QUARTER)
cos16thpi = const("cos16thpi", LN.format("cos", "sixteen"), "cos", "8", NN8,
                  N16, NM8, R8, dbl("cos8thpi", R8, "( _pi / 8 )"))
sin16thpi = const("sin16thpi", LN.format("sin", "sixteen"), "sin", "8", NN8,
                  N16, NM8, R8, dbl("cos8thpi", R8, "( _pi / 8 )"))
cos32ndpi = const("cos32ndpi", LN.format("cos", "thirty__two"), "cos", N16,
                  NN16, "; 3 2", NM16, R16, dbl("cos16thpi", R16, "( _pi / ; 1 6 )"))
sin32ndpi = const("sin32ndpi", LN.format("sin", "thirty__two"), "sin", N16,
                  NN16, "; 3 2", NM16, R16, dbl("cos16thpi", R16, "( _pi / ; 1 6 )"))

for t in (coshalfsqrt, sinhalfsqrt):
    t["steps"] = prep(t["steps"])

ALL = [coshalfsqrt, sinhalfsqrt, cos8thpi, sin8thpi, cos16thpi, sin16thpi,
       cos32ndpi, sin32ndpi]
