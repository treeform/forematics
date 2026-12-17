"""Limits of real-indexed functions at infinity, from Mathlib."""
AUTHOR = "opus"
MONOID = "Mathlib.Topology.Algebra.Monoid.Defs"
MONOID2 = "Mathlib.Topology.Algebra.Monoid"
GZERO = "Mathlib.Topology.Algebra.GroupWithZero"
CDIV = "Mathlib.Topology.Algebra.Group.ContinuousDiv"
NCONT = "Mathlib.Analysis.Normed.Group.Continuity"
OCL = "Mathlib.Topology.Order.OrderClosed"
OBAS = "Mathlib.Topology.Order.Basic"

P = "( ph /\\ x e. A )"
Q = "( ph /\\ ( x e. A /\\ M <_ x ) )"
MB = "( x e. A |-> B )"
HV = ("1", f"|- ( {P} -> B e. V )")
HL = ("2", f"|- ( ph -> {MB} ~~>r D )")


def dv(bound, names):
    """Returns distinct variable lines between bound and other variables."""
    out = []
    bs = bound.split()
    for i, b in enumerate(bs):
        for v in bs[i + 1:] + names.split():
            out.append(f"$d {b} {v} $.")
    return out


def pre():
    """Returns steps giving B e. CC, A C_ RR and D e. CC from HV and HL."""
    return [
        ("bc", "rlimmptrcl", "1 2", f"|- ( {P} -> B e. CC )"),
        ("ssi", "rlimss", "",
         f"|- ( {MB} ~~>r D -> dom {MB} C_ RR )"),
        ("ss", "syl", "2 ssi"),
        ("mq", "eqid", "", f"|- {MB} = {MB}"),
        ("dm", "dmmptd", "mq bc", f"|- ( ph -> dom {MB} = A )"),
        ("ar", "eqsstrrd", "dm ss"),
        ("dci", "rlimcl", "", f"|- ( {MB} ~~>r D -> D e. CC )"),
        ("dc", "syl", "2 dci"),
    ]


def konst(c, h):
    """Returns steps giving the constant function c and its limit c."""
    return [
        ("kci", "rlimconst", "",
         f"|- ( ( A C_ RR /\\ {c} e. CC ) -> ( x e. A |-> {c} ) ~~>r {c} )"),
        ("kl", "syl2anc", f"ar {h} kci"),
        ("cc", "adantr", h, f"|- ( {P} -> {c} e. CC )"),
    ]


rlimaddc1 = dict(
    label="rlimaddc1", lean="Filter.Tendsto.add__const", module=MONOID,
    text="Limit of a function plus a constant ` C ` .  Compare "
    "~ rlimadd .",
    hyps=[HV, HL, ("3", "|- ( ph -> C e. CC )")],
    concl="|- ( ph -> ( x e. A |-> ( B + C ) ) ~~>r ( D + C ) )",
    steps=pre() + konst("C", "3") + [("qed", "rlimadd", "bc cc 2 kl")],
    dvlines=dv("x", "A C D ph"),
)

rlimmulc2 = dict(
    label="rlimmulc2", lean="Filter.Tendsto.const__mul", module=MONOID,
    text="Limit of a function multiplied on the left by a constant "
    "` C ` .  Compare ~ rlimmul .",
    hyps=[HV, HL, ("3", "|- ( ph -> C e. CC )")],
    concl="|- ( ph -> ( x e. A |-> ( C x. B ) ) ~~>r ( C x. D ) )",
    steps=pre() + konst("C", "3") + [("qed", "rlimmul", "cc bc kl 2")],
    dvlines=dv("x", "A C D ph"),
)

rlimdivc = dict(
    label="rlimdivc", lean="Filter.Tendsto.div__const", module=GZERO,
    text="Limit of a function divided by a nonzero constant ` C ` .  "
    "Compare ~ rlimdiv .",
    hyps=[HV, HL, ("3", "|- ( ph -> C e. CC )"),
          ("4", "|- ( ph -> C =/= 0 )")],
    concl="|- ( ph -> ( x e. A |-> ( B / C ) ) ~~>r ( D / C ) )",
    steps=pre() + konst("C", "3") + [
        ("cn", "adantr", "4", f"|- ( {P} -> C =/= 0 )"),
        ("qed", "rlimdiv", "bc cc 2 kl 4 cn"),
    ],
    dvlines=dv("x", "A C D ph"),
)

FU0 = f"( {MB} ` u )"
FZ0 = f"( {MB} ` z )"


def fu(t):
    """Returns the function u |-> ( F ` u ) ^ t on A."""
    return f"( u e. A |-> ( {FU0} ^ {t} ) )"


def mot(t):
    """Returns the induction motive for rlimexp."""
    return f"{fu(t)} ~~>r ( D ^ {t} )"


def sub(tag, v):
    """Returns the substitution steps of nn0indd for the value v."""
    return [
        (tag + "a", "oveq2", "",
         f"|- ( n = {v} -> ( {FU0} ^ n ) = ( {FU0} ^ {v} ) )"),
        (tag + "b", "mpteq2dv", tag + "a",
         f"|- ( n = {v} -> {fu('n')} = {fu(v)} )"),
        (tag + "c", "oveq2", "", f"|- ( n = {v} -> ( D ^ n ) = ( D ^ {v} ) )"),
        (tag, "breq12d", f"{tag}b {tag}c",
         f"|- ( n = {v} -> ( {mot('n')} <-> {mot(v)} ) )"),
    ]


S = f"( ( ph /\\ m e. NN0 ) /\\ {mot('m')} )"
SZ = f"( {S} /\\ z e. A )"
T = "( ph /\\ m e. NN0 )"
TZ = f"( {T} /\\ z e. A )"
PR = f"( z e. A |-> ( ( {FZ0} ^ m ) x. {FZ0} ) ) ~~>r ( ( D ^ m ) x. D )"
rlimexp = dict(
    label="rlimexp", lean="Filter.Tendsto.pow", module=MONOID2,
    text="Limit of a power of a function, for a fixed nonnegative integer "
    "exponent ` N ` .  The proof is an induction using ~ rlimmul .",
    hyps=[HV, HL, ("3", "|- ( ph -> N e. NN0 )")],
    concl="|- ( ph -> ( x e. A |-> ( B ^ N ) ) ~~>r ( D ^ N ) )",
    steps=pre() + [
        ("ff", "fmptd", "bc mq", f"|- ( ph -> {MB} : A --> CC )"),
        ("fu", "ffvelcdmda", "ff", f"|- ( ( ph /\\ u e. A ) -> {FU0} e. CC )"),
        ("fz", "ffvelcdmda", "ff", f"|- ( ( ph /\\ z e. A ) -> {FZ0} e. CC )"),
    ] + sub("h0", "0") + sub("hy", "m") + sub("h1", "( m + 1 )")
    + sub("hn", "N") + [
        ("e0", "exp0d", "fu", f"|- ( ( ph /\\ u e. A ) -> ( {FU0} ^ 0 ) = 1 )"),
        ("m0", "mpteq2dva", "e0", f"|- ( ph -> {fu('0')} = ( u e. A |-> 1 ) )"),
        ("d0", "exp0d", "dc"),
        ("k1", "1cnd", "", "|- ( ph -> 1 e. CC )"),
        ("kci", "rlimconst", "",
         "|- ( ( A C_ RR /\\ 1 e. CC ) -> ( u e. A |-> 1 ) ~~>r 1 )"),
        ("kl", "syl2anc", "ar k1 kci"),
        ("b0", "breq12d", "m0 d0",
         f"|- ( ph -> ( {mot('0')} <-> ( u e. A |-> 1 ) ~~>r 1 ) )"),
        ("base", "mpbird", "kl b0"),
        ("sp", "simplll", "", f"|- ( {SZ} -> ph )"),
        ("sm", "simpllr", "", f"|- ( {SZ} -> m e. NN0 )"),
        ("sz", "simpr", "", f"|- ( {SZ} -> z e. A )"),
        ("sf", "syl2anc", "sp sz fz", f"|- ( {SZ} -> {FZ0} e. CC )"),
        ("se", "expcld", "sf sm"),
        ("ih", "simpr", "", f"|- ( {S} -> {mot('m')} )"),
        ("cba", "fveq2", "", f"|- ( u = z -> {FU0} = {FZ0} )"),
        ("cbb", "oveq1d", "cba",
         f"|- ( u = z -> ( {FU0} ^ m ) = ( {FZ0} ^ m ) )"),
        ("cb", "cbvmptv", "cbb",
         f"|- {fu('m')} = ( z e. A |-> ( {FZ0} ^ m ) )"),
        ("ihz", "eqbrtrrid", "cb ih"),
        ("fni", "ffn", "", f"|- ( {MB} : A --> CC -> {MB} Fn A )"),
        ("fnn", "syl", "ff fni"),
        ("d5i", "dffn5", "",
         f"|- ( {MB} Fn A <-> {MB} = ( z e. A |-> {FZ0} ) )"),
        ("d5", "sylib", "fnn d5i"),
        ("fl", "eqbrtrrd", "d5 2"),
        ("fls", "ad2antrr", "fl",
         f"|- ( {S} -> ( z e. A |-> {FZ0} ) ~~>r D )"),
        ("ml", "rlimmul", "se sf ihz fls", f"|- ( {S} -> {PR} )"),
        ("tp", "simpll", "", f"|- ( {TZ} -> ph )"),
        ("tm", "simplr", "", f"|- ( {TZ} -> m e. NN0 )"),
        ("tz", "simpr", "", f"|- ( {TZ} -> z e. A )"),
        ("tf", "syl2anc", "tp tz fz", f"|- ( {TZ} -> {FZ0} e. CC )"),
        ("te", "expp1d", "tf tm"),
        ("tme", "mpteq2dva", "te",
         f"|- ( {T} -> ( z e. A |-> ( {FZ0} ^ ( m + 1 ) ) ) = "
         f"( z e. A |-> ( ( {FZ0} ^ m ) x. {FZ0} ) ) )"),
        ("cc1", "oveq1d", "cba",
         f"|- ( u = z -> ( {FU0} ^ ( m + 1 ) ) = ( {FZ0} ^ ( m + 1 ) ) )"),
        ("cb1", "cbvmptv", "cc1",
         f"|- {fu('( m + 1 )')} = ( z e. A |-> ( {FZ0} ^ ( m + 1 ) ) )"),
        ("teq", "eqtrid", "cb1 tme"),
        ("tdm", "simpr", "", f"|- ( {T} -> m e. NN0 )"),
        ("tdc", "adantr", "dc", f"|- ( {T} -> D e. CC )"),
        ("tde", "expp1d", "tdc tdm"),
        ("tb", "breq12d", "teq tde",
         f"|- ( {T} -> ( {mot('( m + 1 )')} <-> {PR} ) )"),
        ("tbs", "adantr", "tb",
         f"|- ( {S} -> ( {mot('( m + 1 )')} <-> {PR} ) )"),
        ("step", "mpbird", "ml tbs"),
        ("ind", "nn0indd", "h0 hy h1 hn base step"),
        ("mn", "mpdan", "3 ind"),
        ("n1", "nfmpt1", "", f"|- F/_ x {MB}"),
        ("n2", "nfcv", "", "|- F/_ x u"),
        ("n3", "nffv", "n1 n2"),
        ("n4", "nfcv", "", "|- F/_ x ^"),
        ("n5", "nfcv", "", "|- F/_ x N"),
        ("n6", "nfov", "n3 n4 n5"),
        ("n7", "nfcv", "", f"|- F/_ u ( ( {MB} ` x ) ^ N )"),
        ("ca", "fveq2", "", f"|- ( u = x -> {FU0} = ( {MB} ` x ) )"),
        ("cb2", "oveq1d", "ca",
         f"|- ( u = x -> ( {FU0} ^ N ) = ( ( {MB} ` x ) ^ N ) )"),
        ("cv", "cbvmpt", "n6 n7 cb2",
         f"|- {fu('N')} = ( x e. A |-> ( ( {MB} ` x ) ^ N ) )"),
        ("fv", "fvmpt2", "mq",
         f"|- ( ( x e. A /\\ B e. CC ) -> ( {MB} ` x ) = B )"),
        ("px", "simpr", "", f"|- ( {P} -> x e. A )"),
        ("fvp", "syl2anc", "px bc fv"),
        ("fvo", "oveq1d", "fvp",
         f"|- ( {P} -> ( ( {MB} ` x ) ^ N ) = ( B ^ N ) )"),
        ("fme", "mpteq2dva", "fvo"),
        ("feq", "eqtrid", "cv fme"),
        ("qed", "eqbrtrrd", "feq mn"),
    ],
    dvlines=dv("x", "A D N ph") + dv("u z n m", "x A B D N ph V"),
)

HC = ("1", f"|- ( {P} -> B e. CC )")
HR = ("2", "|- ( ph -> A C_ RR )")
R0 = "A. w e. RR+ E. y e. RR A. x e. A ( y <_ x -> ( abs ` {} ) < w ) )"


def r0(t):
    """Returns the epsilon form of convergence of t to zero."""
    return R0.format(t)


rlimsub0b = dict(
    label="rlimsub0b", lean="tendsto__sub__nhds__zero__iff", module=CDIV,
    text="A function converges to ` C ` iff the function of the "
    "differences of its values and ` C ` converges to zero.  Compare "
    "~ climsub0b .",
    hyps=[HC, HR, ("3", "|- ( ph -> C e. CC )")],
    concl=f"|- ( ph -> ( ( x e. A |-> ( B - C ) ) ~~>r 0 <-> "
    f"{MB} ~~>r C ) )",
    steps=[
        ("al", "ralrimiva", "1", "|- ( ph -> A. x e. A B e. CC )"),
        ("r2", "rlim2", "al 2 3",
         f"|- ( ph -> ( {MB} ~~>r C <-> {r0('( B - C )')} )"),
        ("c3", "adantr", "3", f"|- ( {P} -> C e. CC )"),
        ("sc", "subcld", "1 c3"),
        ("al2", "ralrimiva", "sc",
         "|- ( ph -> A. x e. A ( B - C ) e. CC )"),
        ("r0", "rlim0", "al2 2",
         f"|- ( ph -> ( ( x e. A |-> ( B - C ) ) ~~>r 0 <-> "
         f"{r0('( B - C )')} )"),
        ("qed", "bitr4d", "r0 r2"),
    ],
    dvlines=dv("x", "A C ph") + dv("w y", "x A B C ph"),
)

AB = "( abs ` B )"
AAB = "( abs ` ( abs ` B ) )"
rlimabs0 = dict(
    label="rlimabs0", lean="tendsto__zero__iff__norm__tendsto__zero",
    module=NCONT,
    text="A function converges to zero iff its absolute value converges "
    "to zero.  Compare ~ climabs0 .",
    hyps=[HC, HR],
    concl=f"|- ( ph -> ( {MB} ~~>r 0 <-> ( x e. A |-> {AB} ) ~~>r 0 ) )",
    steps=[
        ("al", "ralrimiva", "1", "|- ( ph -> A. x e. A B e. CC )"),
        ("r1", "rlim0", "al 2",
         f"|- ( ph -> ( {MB} ~~>r 0 <-> {r0('B')} )"),
        ("ab", "abscld", "1"),
        ("ac", "recnd", "ab"),
        ("al2", "ralrimiva", "ac", f"|- ( ph -> A. x e. A {AB} e. CC )"),
        ("r2", "rlim0", "al2 2",
         f"|- ( ph -> ( ( x e. A |-> {AB} ) ~~>r 0 <-> {r0(AB)} )"),
        ("eqi", "absidm", "", f"|- ( B e. CC -> {AAB} = {AB} )"),
        ("ei", "syl", "1 eqi"),
        ("b1", "breq1d", "ei",
         f"|- ( {P} -> ( {AAB} < w <-> {AB} < w ) )"),
        ("b2", "imbi2d", "b1",
         f"|- ( {P} -> ( ( y <_ x -> {AAB} < w ) <-> "
         f"( y <_ x -> {AB} < w ) ) )"),
        ("b3", "ralbidva", "b2",
         f"|- ( ph -> ( A. x e. A ( y <_ x -> {AAB} < w ) <-> "
         f"A. x e. A ( y <_ x -> {AB} < w ) ) )"),
        ("b4", "rexbidv", "b3",
         f"|- ( ph -> ( E. y e. RR A. x e. A ( y <_ x -> {AAB} < w ) <-> "
         f"E. y e. RR A. x e. A ( y <_ x -> {AB} < w ) ) )"),
        ("b5", "ralbidv", "b4",
         f"|- ( ph -> ( {r0(AB)[:-2]} <-> {r0('B')[:-2]} ) )"),
        ("rb", "bitrd", "r2 b5"),
        ("qed", "bitr4d", "r1 rb"),
    ],
    dvlines=dv("x", "A ph") + dv("w y", "x A B ph"),
)

rlimabssub0 = dict(
    label="rlimabssub0", lean="tendsto__iff__norm__sub__tendsto__zero",
    module=NCONT,
    text="A function converges to ` C ` iff the distances of its values "
    "to ` C ` converge to zero.  Compare ~ climabssub0 .",
    hyps=[HC, HR, ("3", "|- ( ph -> C e. CC )")],
    concl=f"|- ( ph -> ( {MB} ~~>r C <->\n"
    "      ( x e. A |-> ( abs ` ( B - C ) ) ) ~~>r 0 ) )",
    steps=[
        ("s0", "rlimsub0b", "1 2 3"),
        ("c3", "adantr", "3", f"|- ( {P} -> C e. CC )"),
        ("sc", "subcld", "1 c3"),
        ("a0", "rlimabs0", "sc 2"),
        ("qed", "bitr3d", "s0 a0"),
    ],
    dvlines=dv("x", "A C ph"),
)

EVB = "E. y e. RR A. x e. A ( y <_ x -> {} )"
HB = ("1", f"|- ( {P} -> B e. RR )")


def ev(lt, rp, dif, side, can, bq, goal):
    """Returns the steps of an eventual strict bound for rlimgtev and
    rlimltev; lt is the hypothesis order, dif the positive gap."""
    a = f"( abs ` ( B - D ) ) < {dif}"
    lo, hi = f"( D - {dif} ) < B", f"B < ( D + {dif} )"
    keep = lo if side == "simpl" else hi
    return [
        ("dpi", "difrp", "",
         f"|- ( ( {lt[0]} e. RR /\\ {lt[1]} e. RR ) -> "
         f"( {lt[0]} < {lt[1]} <-> {dif} e. RR+ ) )"),
        ("dp", "syl2anc", rp),
        ("rp", "mpbid", "5 dp"),
        ("al", "ralrimiva", "1", "|- ( ph -> A. x e. A B e. RR )"),
        ("ri", "rlimi", "al rp 2",
         f"|- ( ph -> {EVB.format(a)} )"),
        ("a3", "adantr", "3", f"|- ( {P} -> D e. RR )"),
        ("dr", "rpred", "rp"),
        ("adr", "adantr", "dr", f"|- ( {P} -> {dif} e. RR )"),
        ("ad", "absdifltd", "1 a3 adr"),
        ("bi", "biimpd", "ad"),
        ("si", side, "", f"|- ( ( {lo} /\\ {hi} ) -> {keep} )"),
        ("sp", "syl6", "bi si"),
        ("a4", "adantr", "4", f"|- ( {P} -> C e. RR )"),
        ("dcx", "recnd", "a3"),
        ("ccx", "recnd", "a4"),
        ("nn", can, "dcx ccx"),
        ("bq", bq, "nn", f"|- ( {P} -> ( {keep} <-> {goal} ) )"),
        ("in", "sylibd", "sp bq"),
        ("im", "imim2d", "in",
         f"|- ( {P} -> ( ( y <_ x -> {a} ) -> ( y <_ x -> {goal} ) ) )"),
        ("ra", "ralimdva", "im"),
        ("rx", "reximdv", "ra",
         f"|- ( ph -> ( {EVB.format(a)} -> {EVB.format(goal)} ) )"),
        ("qed", "mpd", "ri rx"),
    ]


rlimgtev = dict(
    label="rlimgtev", lean="Filter.Tendsto.eventually__const__lt",
    module=OCL,
    text="If a real function converges to a limit greater than ` C ` , "
    "then its values are eventually greater than ` C ` .  Compare "
    "~ climgtev .",
    hyps=[HB, HL, ("3", "|- ( ph -> D e. RR )"),
          ("4", "|- ( ph -> C e. RR )"), ("5", "|- ( ph -> C < D )")],
    concl=f"|- ( ph -> {EVB.format('C < B')} )",
    steps=ev(("C", "D"), "4 3 dpi", "( D - C )", "simpl", "nncand",
             "breq1d", "C < B"),
    dvlines=dv("x", "A C D ph") + dv("y", "x A B C D ph"),
)

rlimltev = dict(
    label="rlimltev", lean="Filter.Tendsto.eventually__lt__const",
    module=OCL,
    text="If a real function converges to a limit less than ` C ` , "
    "then its values are eventually less than ` C ` .  Compare "
    "~ climltev .",
    hyps=[HB, HL, ("3", "|- ( ph -> D e. RR )"),
          ("4", "|- ( ph -> C e. RR )"), ("5", "|- ( ph -> D < C )")],
    concl=f"|- ( ph -> {EVB.format('B < C')} )",
    steps=ev(("D", "C"), "3 4 dpi", "( C - D )", "simpr", "pncan3d",
             "breq2d", "B < C"),
    dvlines=dv("x", "A C D ph") + dv("y", "x A B C D ph"),
)

MX = "if ( B <_ C , C , B )"
MN = "if ( B <_ C , B , C )"
LX = "if ( D <_ E , E , D )"
LN = "if ( D <_ E , D , E )"
SB = "( ( B + C ) + ( abs ` ( B - C ) ) )"
SD = "( ( D + E ) + ( abs ` ( D - E ) ) )"
HSUP = ("1", "|- ( ph -> sup ( A , RR* , < ) = +oo )")
HM2 = [HSUP, ("2", f"|- ( ph -> {MB} ~~>r D )"),
       ("3", "|- ( ph -> ( x e. A |-> C ) ~~>r E )"),
       ("4", f"|- ( {P} -> B e. RR )"), ("5", f"|- ( {P} -> C e. RR )")]


def maxsteps():
    """Returns steps proving the limit of the maximum, as step mx."""
    return [
        ("sl", "rlimadd", "4 5 2 3"),
        ("dl", "rlimsub", "4 5 2 3"),
        ("bc", "recnd", "4"),
        ("cc", "recnd", "5"),
        ("dcx", "subcld", "bc cc"),
        ("al", "rlimabs", "dcx dl"),
        ("sr", "readdcld", "4 5"),
        ("ar", "abscld", "dcx"),
        ("tl", "rlimadd", "sr ar sl al"),
        ("tr", "readdcld", "sr ar"),
        ("tc", "recnd", "tr"),
        ("c2", "2cnd", "", "|- ( ph -> 2 e. CC )"),
        ("n2i", "2ne0", ""),
        ("n2", "a1i", "n2i", "|- ( ph -> 2 =/= 0 )"),
        ("hl", "rlimdivc", "tc tl c2 n2"),
        ("ami", "absmax", "",
         f"|- ( ( B e. RR /\\ C e. RR ) -> {MX} = ( {SB} / 2 ) )"),
        ("am", "syl2anc", "4 5 ami"),
        ("me", "mpteq2dva", "am"),
        ("dr", "rlimrecl", "1 2 4"),
        ("er", "rlimrecl", "1 3 5"),
        ("lmi", "absmax", "",
         f"|- ( ( D e. RR /\\ E e. RR ) -> {LX} = ( {SD} / 2 ) )"),
        ("lm", "syl2anc", "dr er lmi"),
        ("bq", "breq12d", "me lm",
         f"|- ( ph -> ( ( x e. A |-> {MX} ) ~~>r {LX} <-> "
         f"( x e. A |-> ( {SB} / 2 ) ) ~~>r ( {SD} / 2 ) ) )"),
        ("mx", "mpbird", "hl bq"),
    ]


rlimmax = dict(
    label="rlimmax", lean="Filter.Tendsto.max", module=OCL,
    text="The pointwise maximum of two converging real functions on an "
    "unbounded set converges to the maximum of their limits.  The proof "
    "uses ~ absmax .  Compare ~ climmax .",
    hyps=HM2,
    concl=f"|- ( ph -> ( x e. A |-> {MX} ) ~~>r {LX} )",
    steps=maxsteps()[:-1] + [("qed", "mpbird", "hl bq")],
    dvlines=dv("x", "A D E ph"),
)

rlimmin = dict(
    label="rlimmin", lean="Filter.Tendsto.min", module=OCL,
    text="The pointwise minimum of two converging real functions on an "
    "unbounded set converges to the minimum of their limits.  Compare "
    "~ climmin .",
    hyps=HM2,
    concl=f"|- ( ph -> ( x e. A |-> {MN} ) ~~>r {LN} )",
    steps=[
        ("mx", "rlimmax", "1 2 3 4 5"),
        ("sl", "rlimadd", "4 5 2 3"),
        ("sr", "readdcld", "4 5"),
        ("xr", "ifcld", "5 4", f"|- ( {P} -> {MX} e. RR )"),
        ("dl", "rlimsub", "sr xr sl mx"),
        ("bc", "recnd", "4"),
        ("cc", "recnd", "5"),
        ("sc", "addcld", "bc cc"),
        ("xc", "recnd", "xr"),
        ("nr", "ifcld", "4 5", f"|- ( {P} -> {MN} e. RR )"),
        ("nc", "recnd", "nr"),
        ("am", "minaddmaxd", "4 5"),
        ("sb", "subadd2d", "sc xc nc",
         f"|- ( {P} -> ( ( ( B + C ) - {MX} ) = {MN} <-> "
         f"( {MN} + {MX} ) = ( B + C ) ) )"),
        ("sd", "mpbird", "am sb"),
        ("me", "mpteq2dva", "sd"),
        ("dr", "rlimrecl", "1 2 4"),
        ("er", "rlimrecl", "1 3 5"),
        ("dc", "recnd", "dr"),
        ("ec", "recnd", "er"),
        ("lc", "addcld", "dc ec"),
        ("lxr", "ifcld", "er dr", f"|- ( ph -> {LX} e. RR )"),
        ("lxc", "recnd", "lxr"),
        ("lnr", "ifcld", "dr er", f"|- ( ph -> {LN} e. RR )"),
        ("lnc", "recnd", "lnr"),
        ("lam", "minaddmaxd", "dr er"),
        ("lsb", "subadd2d", "lc lxc lnc",
         f"|- ( ph -> ( ( ( D + E ) - {LX} ) = {LN} <-> "
         f"( {LN} + {LX} ) = ( D + E ) ) )"),
        ("lsd", "mpbird", "lam lsb"),
        ("bq", "breq12d", "me lsd",
         f"|- ( ph -> ( ( x e. A |-> ( ( B + C ) - {MX} ) ) ~~>r "
         f"( ( D + E ) - {LX} ) <-> ( x e. A |-> {MN} ) ~~>r {LN} ) )"),
        ("qed", "mpbid", "dl bq"),
    ],
    dvlines=dv("x", "A D E ph"),
)

rlimsqz3 = dict(
    label="rlimsqz3",
    lean="tendsto__of__tendsto__of__tendsto__of__le__of__le'",
    module=OBAS,
    text="Squeeze theorem for limits of real functions: a function which "
    "is eventually between two functions converging to the same limit "
    "converges to it.  Compare ~ rlimsqz and ~ rlimsqz2 .",
    hyps=[("1", "|- ( ph -> M e. RR )"), ("2", f"|- ( ph -> {MB} ~~>r D )"),
          ("3", "|- ( ph -> ( x e. A |-> E ) ~~>r D )"),
          ("4", f"|- ( {P} -> B e. RR )"), ("5", f"|- ( {P} -> C e. RR )"),
          ("6", f"|- ( {P} -> E e. RR )"),
          ("7", f"|- ( {Q} -> B <_ C )"), ("8", f"|- ( {Q} -> C <_ E )")],
    concl="|- ( ph -> ( x e. A |-> C ) ~~>r D )",
    steps=[
        ("gl", "rlimsub", "6 4 3 2"),
        ("dci", "rlimcl", "", f"|- ( {MB} ~~>r D -> D e. CC )"),
        ("dc", "syl", "2 dci"),
        ("dd", "subidd", "dc"),
        ("gq", "breq2d", "dd",
         "|- ( ph -> ( ( x e. A |-> ( E - B ) ) ~~>r ( D - D ) <-> "
         "( x e. A |-> ( E - B ) ) ~~>r 0 ) )"),
        ("g0", "mpbid", "gl gq"),
        ("z0", "0cnd", "", "|- ( ph -> 0 e. CC )"),
        ("bc", "recnd", "4"),
        ("cc", "recnd", "5"),
        ("ec", "recnd", "6"),
        ("ebc", "subcld", "ec bc"),
        ("cbc", "subcld", "cc bc"),
        ("qb", "adantrr", "4", f"|- ( {Q} -> B e. RR )"),
        ("qc", "adantrr", "5", f"|- ( {Q} -> C e. RR )"),
        ("qe", "adantrr", "6", f"|- ( {Q} -> E e. RR )"),
        ("z1i", "subge0d", "qc qb"),
        ("z1", "mpbird", "7 z1i"),
        ("be", "letrd", "qb qc qe 7 8"),
        ("z2i", "subge0d", "qe qb"),
        ("z2", "mpbird", "be z2i"),
        ("lei", "lesub1d", "qc qe qb"),
        ("le", "mpbid", "8 lei"),
        ("cbr", "resubcld", "qc qb"),
        ("ebr", "resubcld", "qe qb"),
        ("ab1", "absidd", "cbr z1"),
        ("ab2", "absidd", "ebr z2"),
        ("cbq", "recnd", "cbr"),
        ("ebq", "recnd", "ebr"),
        ("s1", "subid1d", "cbq"),
        ("f1", "fveq2d", "s1",
         f"|- ( {Q} -> ( abs ` ( ( C - B ) - 0 ) ) = "
         "( abs ` ( C - B ) ) )"),
        ("e1", "eqtrd", "f1 ab1"),
        ("s2", "subid1d", "ebq"),
        ("f2", "fveq2d", "s2",
         f"|- ( {Q} -> ( abs ` ( ( E - B ) - 0 ) ) = "
         "( abs ` ( E - B ) ) )"),
        ("e2", "eqtrd", "f2 ab2"),
        ("ab", "3brtr4d", "le e1 e2"),
        ("sq", "rlimsqzlem", "1 z0 g0 ebc cbc ab"),
        ("ad", "rlimadd", "cbc bc sq 2"),
        ("np", "npcand", "cc bc"),
        ("me", "mpteq2dva", "np"),
        ("al", "addlidd", "dc"),
        ("bq", "breq12d", "me al",
         "|- ( ph -> ( ( x e. A |-> ( ( C - B ) + B ) ) ~~>r ( 0 + D ) "
         "<-> ( x e. A |-> C ) ~~>r D ) )"),
        ("qed", "mpbid", "ad bq"),
    ],
    dvlines=dv("x", "A D M ph"),
)

ALL = [rlimaddc1, rlimmulc2, rlimdivc, rlimexp, rlimsub0b, rlimabs0,
       rlimabssub0, rlimgtev, rlimltev, rlimmax, rlimmin, rlimsqz3]
