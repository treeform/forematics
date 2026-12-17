"""Uniformly continuous and Lipschitz maps between metric spaces."""
AUTHOR = "opus"
UBASIC = "Mathlib.Topology.UniformSpace.Basic"
ELIP = "Mathlib.Topology.EMetricSpace.Lipschitz"

HU = ("u", "|- U = ( metUnif ` C )")
HV = ("v", "|- V = ( metUnif ` D )")
HX = ("x", "|- ( ph -> X =/= (/) )")
HY = ("y", "|- ( ph -> Y =/= (/) )")
HJ = ("j", "|- J = ( MetOpen ` C )")
HK = ("k", "|- K = ( MetOpen ` D )")
HF = ("f", "|- ( ph -> F : X --> Y )")
HR = ("r", "|- ( ph -> R e. RR+ )")
FXY = "( ( F ` x ) D ( F ` y ) )"
HL = ("l", f"|- ( ( ph /\\ ( x e. X /\\ y e. X ) ) ->\n      "
      f"{FXY} <_ ( R x. ( x C y ) ) )")
CXY = "( x C y )"
PSI = f"( {CXY} < c -> {FXY} < d )"
UNIF = f"A. d e. RR+ E. c e. RR+ A. x e. X A. y e. X {PSI}"
PNT = f"A. x e. X A. d e. RR+ E. c e. RR+ A. y e. X {PSI}"
DR = "( d / R )"
VARS = ["c", "d", "x", "y"]


def dvs(bound, others):
    """Returns distinct variable lines for bound variables."""
    lines = [f"$d {' '.join(bound)} $."]
    return lines + [f"$d {' '.join(bound)} {v} $." for v in others]


def core(ctx, p, xx, yy, dd):
    """Returns steps giving ` ( ctx -> ( ( x C y ) < ( d / R ) -> ... ) ) `.

    The step names p, xx, yy, dd prove ph, x e. X, y e. X and d e. RR+ in
    the context ctx.
    """
    return [
        ("qc", "syl", f"{p} c", f"|- ( {ctx} -> C e. ( Met ` X ) )"),
        ("qd", "syl", f"{p} d", f"|- ( {ctx} -> D e. ( Met ` Y ) )"),
        ("qf", "syl", f"{p} f", f"|- ( {ctx} -> F : X --> Y )"),
        ("qr", "syl", f"{p} r", f"|- ( {ctx} -> R e. RR+ )"),
        ("qfx", "ffvelcdmd", f"qf {xx}"),
        ("qfy", "ffvelcdmd", f"qf {yy}"),
        ("qm1i", "metcl", "", "|- ( ( D e. ( Met ` Y ) /\\ ( F ` x ) e. Y "
         f"/\\ ( F ` y ) e. Y ) -> {FXY} e. RR )"),
        ("qm1", "syl3anc", "qd qfx qfy qm1i"),
        ("qm2i", "metcl", "", "|- ( ( C e. ( Met ` X ) /\\ x e. X /\\ "
         f"y e. X ) -> {CXY} e. RR )"),
        ("qm2", "syl3anc", f"qc {xx} {yy} qm2i"),
        ("qre", "rpred", "qr"),
        ("qrm", "remulcld", "qre qm2"),
        ("qde", "rpred", dd),
        ("qli", "syl12anc", f"{p} {xx} {yy} l"),
        ("qt0", "lelttr", "", f"|- ( ( {FXY} e. RR /\\ ( R x. {CXY} ) e. RR "
         f"/\\ d e. RR ) -> ( ( {FXY} <_ ( R x. {CXY} ) /\\ ( R x. {CXY} ) "
         f"< d ) -> {FXY} < d ) )"),
        ("qt1", "syl3anc", "qm1 qrm qde qt0"),
        ("qt2", "mpand", "qli qt1"),
        ("qbi", "ltmuldiv2d", "qm2 qde qr", f"|- ( {ctx} -> ( ( R x. {CXY} ) "
         f"< d <-> {CXY} < {DR} ) )"),
        ("qed0", "sylbird", "qbi qt2"),
    ]


def witness(ctx, inner, dd, last):
    """Returns steps closing ` E. c e. RR+ inner ` with c = ( d / R )."""
    sub = inner.replace("< c ", f"< {DR} ")
    return [
        ("wr", "syl", "wp r", f"|- ( {ctx} -> R e. RR+ )"),
        ("wq", "rpdivcld", f"{dd} wr", f"|- ( {ctx} -> {DR} e. RR+ )"),
        ("we1", "breq2", "", f"|- ( c = {DR} -> ( {CXY} < c <-> "
         f"{CXY} < {DR} ) )"),
        ("we2", "imbi1d", "we1", f"|- ( c = {DR} -> ( {PSI} <-> "
         f"( {CXY} < {DR} -> {FXY} < d ) ) )"),
    ] + last + [
        ("wc0", "rspcev", "we4", f"|- ( ( {DR} e. RR+ /\\ {sub} ) -> "
         f"E. c e. RR+ {inner} )"),
        ("wc", "syl2anc", "wq wall wc0"),
    ]


metucncn = dict(
    label="metucncn", lean="UniformContinuous.continuous", module=UBASIC,
    text="A uniformly continuous map between extended metric spaces is "
    "continuous.  Compare ~ ucncn and ~ metucn .",
    hyps=[
        HU, HV, HX, HY,
        ("c", "|- ( ph -> C e. ( *Met ` X ) )"),
        ("d", "|- ( ph -> D e. ( *Met ` Y ) )"),
        HJ, HK,
        ("h", "|- ( ph -> F e. ( U uCn V ) )"),
    ],
    concl="|- ( ph -> F e. ( J Cn K ) )",
    steps=[
        ("cp0", "xmetpsmet", "",
         "|- ( C e. ( *Met ` X ) -> C e. ( PsMet ` X ) )"),
        ("cp", "syl", "c cp0"),
        ("dp0", "xmetpsmet", "",
         "|- ( D e. ( *Met ` Y ) -> D e. ( PsMet ` Y ) )"),
        ("dp", "syl", "d dp0"),
        ("mu", "metucn", "u v x y cp dp", f"|- ( ph -> ( F e. ( U uCn V ) "
         f"<-> ( F : X --> Y /\\ {UNIF} ) ) )"),
        ("mb", "mpbid", "h mu"),
        ("fx", "simpld", "mb"),
        ("un", "simprd", "mb"),
        ("r12", "r19.12", "", f"|- ( E. c e. RR+ A. x e. X A. y e. X {PSI} "
         f"-> A. x e. X E. c e. RR+ A. y e. X {PSI} )"),
        ("ri", "ralimi", "r12", f"|- ( {UNIF} -> A. d e. RR+ A. x e. X "
         f"E. c e. RR+ A. y e. X {PSI} )"),
        ("s1", "syl", "un ri"),
        ("rc", "ralcom", "", f"|- ( A. d e. RR+ A. x e. X E. c e. RR+ "
         f"A. y e. X {PSI} <-> {PNT} )"),
        ("s2", "sylib", "s1 rc"),
        ("cj", "jca", "fx s2"),
        ("mc0", "metcn", "j k", "|- ( ( C e. ( *Met ` X ) /\\ "
         "D e. ( *Met ` Y ) ) -> ( F e. ( J Cn K ) <-> ( F : X --> Y "
         f"/\\ {PNT} ) ) )"),
        ("mc", "syl2anc", "c d mc0"),
        ("qed", "mpbird", "cj mc"),
    ],
    dvlines=dvs(VARS, ["C", "D", "F", "J", "K", "U", "V", "X", "Y", "ph"]),
)

LIPHYPS = [
    ("c", "|- ( ph -> C e. ( Met ` X ) )"),
    ("d", "|- ( ph -> D e. ( Met ` Y ) )"),
    HF, HR, HL,
]

A1 = "( ph /\\ d e. RR+ )"
A3 = f"( {A1} /\\ ( x e. X /\\ y e. X ) )"
INU = f"A. x e. X A. y e. X {PSI}"
metlipucn = dict(
    label="metlipucn", lean="LipschitzWith.uniformContinuous", module=ELIP,
    text="A map between metric spaces with a Lipschitz bound ` R ` is "
    "uniformly continuous.  Compare ~ metucn and ~ equivcau .",
    hyps=[HU, HV, HX, HY] + LIPHYPS,
    concl="|- ( ph -> F e. ( U uCn V ) )",
    steps=[
        ("p", "simpll", "", f"|- ( {A3} -> ph )"),
        ("xx", "simprl", "", f"|- ( {A3} -> x e. X )"),
        ("yy", "simprr", "", f"|- ( {A3} -> y e. X )"),
        ("dd", "simplr", "", f"|- ( {A3} -> d e. RR+ )"),
    ] + core(A3, "p", "xx", "yy", "dd") + [
        ("wall", "ralrimivva", "qed0", f"|- ( {A1} -> A. x e. X A. y e. X "
         f"( {CXY} < {DR} -> {FXY} < d ) )"),
        ("wp", "simpl", "", f"|- ( {A1} -> ph )"),
        ("wd", "simpr", "", f"|- ( {A1} -> d e. RR+ )"),
    ] + witness(A1, INU, "wd", [
        ("we4", "2ralbidv", "we2", f"|- ( c = {DR} -> ( {INU} <-> "
         f"A. x e. X A. y e. X ( {CXY} < {DR} -> {FXY} < d ) ) )"),
    ]) + [
        ("al", "ralrimiva", "wc", f"|- ( ph -> {UNIF} )"),
        ("cj", "jca", "f al"),
        ("cp0", "metxmet", "", "|- ( C e. ( Met ` X ) -> C e. ( *Met ` X ) )"),
        ("cp1", "xmetpsmet", "",
         "|- ( C e. ( *Met ` X ) -> C e. ( PsMet ` X ) )"),
        ("cp", "3syl", "c cp0 cp1"),
        ("dp0", "metxmet", "", "|- ( D e. ( Met ` Y ) -> D e. ( *Met ` Y ) )"),
        ("dp1", "xmetpsmet", "",
         "|- ( D e. ( *Met ` Y ) -> D e. ( PsMet ` Y ) )"),
        ("dp", "3syl", "d dp0 dp1"),
        ("mu", "metucn", "u v x y cp dp", f"|- ( ph -> ( F e. ( U uCn V ) "
         f"<-> ( F : X --> Y /\\ {UNIF} ) ) )"),
        ("qed", "mpbird", "cj mu"),
    ],
    dvlines=dvs(VARS, ["C", "D", "F", "R", "U", "V", "X", "Y", "ph"]),
)

B1 = "( ph /\\ x e. X )"
B2 = f"( {B1} /\\ d e. RR+ )"
B3 = f"( {B2} /\\ y e. X )"
INP = f"A. y e. X {PSI}"
metlipcn = dict(
    label="metlipcn", lean="LipschitzWith.continuous", module=ELIP,
    text="A map between metric spaces with a Lipschitz bound ` R ` is "
    "continuous.  Compare ~ metcn and ~ metlipucn .",
    hyps=[HJ, HK] + LIPHYPS,
    concl="|- ( ph -> F e. ( J Cn K ) )",
    steps=[
        ("p", "simplll", "", f"|- ( {B3} -> ph )"),
        ("xx", "simpllr", "", f"|- ( {B3} -> x e. X )"),
        ("yy", "simpr", "", f"|- ( {B3} -> y e. X )"),
        ("dd", "simplr", "", f"|- ( {B3} -> d e. RR+ )"),
    ] + core(B3, "p", "xx", "yy", "dd") + [
        ("wall", "ralrimiva", "qed0", f"|- ( {B2} -> A. y e. X "
         f"( {CXY} < {DR} -> {FXY} < d ) )"),
        ("wp", "simpll", "", f"|- ( {B2} -> ph )"),
        ("wd", "simpr", "", f"|- ( {B2} -> d e. RR+ )"),
    ] + witness(B2, INP, "wd", [
        ("we4", "ralbidv", "we2", f"|- ( c = {DR} -> ( {INP} <-> "
         f"A. y e. X ( {CXY} < {DR} -> {FXY} < d ) ) )"),
    ]) + [
        ("ad", "ralrimiva", "wc",
         f"|- ( {B1} -> A. d e. RR+ E. c e. RR+ {INP} )"),
        ("ax", "ralrimiva", "ad", f"|- ( ph -> {PNT} )"),
        ("cj", "jca", "f ax"),
        ("cx", "metxmet", "", "|- ( C e. ( Met ` X ) -> C e. ( *Met ` X ) )"),
        ("cxx", "syl", "c cx"),
        ("dx", "metxmet", "", "|- ( D e. ( Met ` Y ) -> D e. ( *Met ` Y ) )"),
        ("dxx", "syl", "d dx"),
        ("mc0", "metcn", "j k", "|- ( ( C e. ( *Met ` X ) /\\ "
         "D e. ( *Met ` Y ) ) -> ( F e. ( J Cn K ) <-> ( F : X --> Y "
         f"/\\ {PNT} ) ) )"),
        ("mc", "syl2anc", "cxx dxx mc0"),
        ("qed", "mpbird", "cj mc"),
    ],
    dvlines=dvs(VARS, ["C", "D", "F", "J", "K", "R", "X", "Y", "ph"]),
)

ALL = [metucncn, metlipucn, metlipcn]
