"""Limits of sequences of complex and real numbers, from Mathlib."""
AUTHOR = "opus"
MONOID = "Mathlib.Topology.Algebra.Monoid.Defs"
GZERO = "Mathlib.Topology.Algebra.GroupWithZero"
CDIV = "Mathlib.Topology.Algebra.Group.ContinuousDiv"
NCONT = "Mathlib.Analysis.Normed.Group.Continuity"
SEP = "Mathlib.Topology.Separation.Basic"
MONO = "Mathlib.Topology.Order.MonotoneConvergence"
OCL = "Mathlib.Topology.Order.OrderClosed"

FK = "( F ` k )"
GK = "( G ` k )"
P = "( ph /\\ k e. Z )"
J = "( ph /\\ j e. Z )"
X = f"( {J} /\\ k e. ( ZZ>= ` j ) )"
EV = "E. j e. Z A. k e. ( ZZ>= ` j )"
HZ = ("1", "|- Z = ( ZZ>= ` M )")
HM = ("2", "|- ( ph -> M e. ZZ )")
HFA = "|- ( ph -> F ~~> A )"
FCC = f"|- ( {P} -> {FK} e. CC )"
FRR = f"|- ( {P} -> {FK} e. RR )"
DV = ["$d j k ph $.", "$d j k A $.", "$d j k B $.", "$d j k F $.",
      "$d j k Z $.", "$d j k M $."]


def dk(names):
    """Returns distinct variable lines between k and the given names."""
    return [f"$d k {v} $." for v in names.split()]


def ad(name, ref, ctx, stmt):
    """Returns a step weakening ( ph -> stmt ) to ( ctx -> stmt )."""
    return (name, "adantr", ref, f"|- ( {ctx} -> {stmt} )")


def adlr(name, ref, ctx, stmt):
    """Returns a step weakening ( P -> stmt ) to ( ( ctx ) /\\ k e. Z )."""
    return (name, "adantlr", ref,
            f"|- ( ( ( {ctx} ) /\\ k e. Z ) -> {stmt} )")


def inner(fr="4"):
    """Returns steps giving ph, j e. Z, k e. Z and a real F k in X."""
    return [
        ("xp", "simpll", "", f"|- ( {X} -> ph )"),
        ("xj", "simplr", "", f"|- ( {X} -> j e. Z )"),
        ("xk", "simpr", "", f"|- ( {X} -> k e. ( ZZ>= ` j ) )"),
        ("kzi", "uztrn2", "1",
         "|- ( ( j e. Z /\\ k e. ( ZZ>= ` j ) ) -> k e. Z )"),
        ("kz", "syl2anc", "xj xk kzi"),
    ] + ([("fr", "syl2anc", f"xp kz {fr}")] if fr else [])


climmulc1 = dict(
    label="climmulc1", lean="Filter.Tendsto.mul__const", module=MONOID,
    text="Limit of a sequence multiplied on the right by a constant "
    "` C ` .  Compare ~ climmulc2 .",
    hyps=[HZ, HM, ("3", HFA), ("4", "|- ( ph -> C e. CC )"),
          ("5", "|- ( ph -> G e. W )"), ("6", FCC),
          ("7", f"|- ( {P} -> {GK} = ( {FK} x. C ) )")],
    concl="|- ( ph -> G ~~> ( A x. C ) )",
    steps=[
        ad("c", "4", P, "C e. CC"),
        ("m", "mulcomd", "6 c",
         f"|- ( {P} -> ( {FK} x. C ) = ( C x. {FK} ) )"),
        ("e", "eqtrd", "7 m"),
        ("l", "climmulc2", "1 2 3 4 5 6 e"),
        ("aci", "climcl", "", "|- ( F ~~> A -> A e. CC )"),
        ("ac", "syl", "3 aci"),
        ("cm", "mulcomd", "ac 4"),
        ("qed", "breqtrrd", "l cm"),
    ],
    dvlines=dk("ph A C F G M Z"),
)

climdivc = dict(
    label="climdivc", lean="Filter.Tendsto.div__const", module=GZERO,
    text="Limit of a sequence divided by a nonzero constant ` C ` .",
    hyps=[HZ, HM, ("3", HFA), ("4", "|- ( ph -> C e. CC )"),
          ("5", "|- ( ph -> C =/= 0 )"), ("6", "|- ( ph -> G e. W )"),
          ("7", FCC), ("8", f"|- ( {P} -> {GK} = ( {FK} / C ) )")],
    concl="|- ( ph -> G ~~> ( A / C ) )",
    steps=[
        ("r", "reccld", "4 5"),
        ad("c", "4", P, "C e. CC"),
        ad("n", "5", P, "C =/= 0"),
        ("d", "divrecd", "7 c n"),
        ("e", "eqtrd", "8 d"),
        ("l", "climmulc1", "1 2 3 r 6 7 e"),
        ("aci", "climcl", "", "|- ( F ~~> A -> A e. CC )"),
        ("ac", "syl", "3 aci"),
        ("dd", "divrecd", "ac 4 5"),
        ("qed", "breqtrrd", "l dd"),
    ],
    dvlines=dk("ph A C F G M Z"),
)

# Iff forms with a constant: forward direction in context Q, backward in R.
R = "( ph /\\ F ~~> A )"


def back(ref, hs, gstmt, lim, extra=()):
    """Returns the backward direction ( ph -> ( F ~~> A -> G ~~> lim ) )."""
    return [
        ("r1", "simpr", "", f"|- ( {R} -> F ~~> A )"),
        ad("r2", "2", R, "M e. ZZ"),
        ad("r4", "4", R, "C e. CC"),
        ad("rg", hs[0], R, "G e. W"),
        adlr("rf", hs[1], "ph /\\ F ~~> A", f"{FK} e. CC"),
        adlr("re", hs[2], "ph /\\ F ~~> A", gstmt),
    ] + list(extra) + [
        ("rl", ref, "1 r2 r1 r4 " + ("r5 " if extra else "") + "rg rf re",
         f"|- ( {R} -> G ~~> {lim} )"),
        ("bw", "ex", "rl"),
    ]


def climcb(label, lean, text, op, lim, back_ref, fwd_ref, inv, cancel,
           nz=False):
    """Returns an iff theorem for a constant subtracted or divided."""
    q = f"( ph /\\ G ~~> {lim} )"
    qc = f"ph /\\ G ~~> {lim}"
    gk = f"{GK} = {op}"
    hyps = [HZ, HM, ("3", "|- ( ph -> A e. CC )"),
            ("4", "|- ( ph -> C e. CC )")]
    if nz:
        hyps.append(("5", "|- ( ph -> C =/= 0 )"))
    fv, hs = ("6", ["7", "8", "9"]) if nz else ("5", ["6", "7", "8"])
    hyps += [(fv, "|- ( ph -> F e. V )"),
             (hs[0], "|- ( ph -> G e. W )"), (hs[1], FCC),
             (hs[2], f"|- ( {P} -> {gk} )")]
    steps = [
        ("q1", "simpr", "", f"|- ( {q} -> G ~~> {lim} )"),
        ad("q2", "2", q, "M e. ZZ"),
        ad("q4", "4", q, "C e. CC"),
        ad("qv", fv, q, "F e. V"),
        ad("q3", "3", q, "A e. CC"),
        ad("c", "4", P, "C e. CC"),
    ]
    if nz:
        steps += [ad("q5", "5", q, "C =/= 0"), ad("n", "5", P, "C =/= 0")]
    steps += inv
    steps += [
        adlr("gq", "gc", qc, f"{GK} e. CC"),
        adlr("fq", "fe", qc, f"{FK} = {cancel[0]}"),
        ("fl", fwd_ref, "1 q2 q1 q4 qv gq fq",
         f"|- ( {q} -> F ~~> {cancel[1]} )"),
        cancel[2],
        ("fw1", "breqtrd", "fl nq"),
        ("fw", "ex", "fw1"),
    ]
    extra = [ad("r5", "5", R, "C =/= 0")] if nz else []
    steps += back(back_ref, hs, gk, lim, extra)
    steps += [("qed", "impbid", "fw bw")]
    return dict(
        label=label, lean=lean, module=CDIV, text=text, hyps=hyps,
        concl=f"|- ( ph -> ( G ~~> {lim} <-> F ~~> A ) )", steps=steps,
        dvlines=dk("ph A C F G M Z"),
    )


climsubc1b = climcb(
    "climsubc1b", "Filter.tendsto__sub__const__iff",
    "A sequence converges to ` A ` iff the sequence with a constant "
    "` C ` subtracted from each term converges to ` ( A - C ) ` .  "
    "Compare ~ climsubc1 .",
    f"( {FK} - C )", "( A - C )", "climsubc1", "climaddc1",
    [
        ("g0", "subcld", "7 c", f"|- ( {P} -> ( {FK} - C ) e. CC )"),
        ("gc", "eqeltrd", "8 g0"),
        ("o", "oveq1d", "8",
         f"|- ( {P} -> ( {GK} + C ) = ( ( {FK} - C ) + C ) )"),
        ("np", "npcand", "7 c"),
        ("fe0", "eqtrd", "o np"),
        ("fe", "eqcomd", "fe0"),
    ],
    (f"( {GK} + C )", "( ( A - C ) + C )",
     ("nq", "npcand", "q3 q4"))
)

climsubc2b = climcb(
    "climsubc2b", "Filter.tendsto__const__sub__iff",
    "A sequence converges to ` A ` iff the sequence of the differences "
    "of a constant ` C ` and its terms converges to ` ( C - A ) ` .  "
    "Compare ~ climsubc2 .",
    f"( C - {FK} )", "( C - A )", "climsubc2", "climsubc2",
    [
        ("g0", "subcld", "c 7", f"|- ( {P} -> ( C - {FK} ) e. CC )"),
        ("gc", "eqeltrd", "8 g0"),
        ("o", "oveq2d", "8",
         f"|- ( {P} -> ( C - {GK} ) = ( C - ( C - {FK} ) ) )"),
        ("np", "nncand", "c 7"),
        ("fe0", "eqtrd", "o np"),
        ("fe", "eqcomd", "fe0"),
    ],
    (f"( C - {GK} )", "( C - ( C - A ) )",
     ("nq", "nncand", "q4 q3"))
)

climdivcb = climcb(
    "climdivcb", "Filter.tendsto__div__const__iff",
    "A sequence converges to ` A ` iff the sequence of its terms divided "
    "by a nonzero constant ` C ` converges to ` ( A / C ) ` .  "
    "Compare ~ climdivc .",
    f"( {FK} / C )", "( A / C )", "climdivc", "climmulc1",
    [
        ("g0", "divcld", "8 c n", f"|- ( {P} -> ( {FK} / C ) e. CC )"),
        ("gc", "eqeltrd", "9 g0"),
        ("o", "oveq1d", "9",
         f"|- ( {P} -> ( {GK} x. C ) = ( ( {FK} / C ) x. C ) )"),
        ("np", "divcan1d", "8 c n"),
        ("fe0", "eqtrd", "o np"),
        ("fe", "eqcomd", "fe0"),
    ],
    (f"( {GK} x. C )", "( ( A / C ) x. C )",
     ("nq", "divcan1d", "q3 q4 q5")),
    nz=True,
)

climsub0b = dict(
    label="climsub0b", lean="tendsto__sub__nhds__zero__iff", module=CDIV,
    text="A sequence converges to ` A ` iff the sequence of the "
    "differences of its terms and ` A ` converges to zero.",
    hyps=[HZ, HM, ("3", "|- ( ph -> A e. CC )"),
          ("4", "|- ( ph -> F e. V )"), ("5", "|- ( ph -> G e. W )"),
          ("6", FCC), ("7", f"|- ( {P} -> {GK} = ( {FK} - A ) )")],
    concl="|- ( ph -> ( G ~~> 0 <-> F ~~> A ) )",
    steps=[
        ("b", "climsubc1b", "1 2 3 3 4 5 6 7"),
        ("s", "subidd", "3"),
        ("bq", "breq2d", "s",
         "|- ( ph -> ( G ~~> ( A - A ) <-> G ~~> 0 ) )"),
        ("qed", "bitr3d", "bq b"),
    ],
    dvlines=dk("ph A F G M Z"),
)

H = "( n e. Z |-> ( ( F ` n ) - A ) )"
climabssub0 = dict(
    label="climabssub0", lean="tendsto__iff__norm__sub__tendsto__zero",
    module=NCONT,
    text="A sequence converges to ` A ` iff the distances of its terms "
    "to ` A ` converge to zero.  Mathlib's "
    "tendsto__iff__dist__tendsto__zero is the same statement with "
    "distances.  Compare ~ climabs0 .",
    hyps=[HZ, HM, ("3", "|- ( ph -> A e. CC )"),
          ("4", "|- ( ph -> F e. V )"), ("5", "|- ( ph -> G e. W )"),
          ("6", FCC),
          ("7", f"|- ( {P} ->\n      {GK} = ( abs ` ( {FK} - A ) ) )")],
    concl="|- ( ph -> ( F ~~> A <-> G ~~> 0 ) )",
    steps=[
        ("zv0", "fvex", "", "|- ( ZZ>= ` M ) e. _V"),
        ("zv", "eqeltri", "1 zv0"),
        ("hvi", "mptex", "zv", f"|- {H} e. _V"),
        ("hv", "a1i", "hvi", f"|- ( ph -> {H} e. _V )"),
        ("eqm", "eqid", "", f"|- {H} = {H}"),
        ("s1", "fveq2", "", "|- ( n = k -> ( F ` n ) = ( F ` k ) )"),
        ("s2", "oveq1d", "s1",
         f"|- ( n = k -> ( ( F ` n ) - A ) = ( {FK} - A ) )"),
        ("kz", "simpr", "", f"|- ( {P} -> k e. Z )"),
        ad("a3", "3", P, "A e. CC"),
        ("vk", "subcld", "6 a3"),
        ("hk", "fvmptd3", "eqm s2 kz vk",
         f"|- ( {P} -> ( {H} ` k ) = ( {FK} - A ) )"),
        ("hc", "eqeltrd", "hk vk"),
        ("b1", "climsub0b", "1 2 3 4 hv 6 hk"),
        ("ga", "fveq2d", "hk",
         f"|- ( {P} -> ( abs ` ( {H} ` k ) ) = ( abs ` ( {FK} - A ) ) )"),
        ("ge", "eqtr4d", "7 ga"),
        ("b2", "climabs0", "1 2 hv 5 hc ge"),
        ("qed", "bitr3d", "b1 b2"),
    ],
    dvlines=["$d k n A $.", "$d k n F $.", "$d k n Z $.", "$d k n M $.",
             "$d k n G $.", "$d k n ph $."],
)

climconstb = dict(
    label="climconstb", lean="tendsto__const__nhds__iff", module=SEP,
    text="A sequence which is eventually constant with value ` A ` "
    "converges to ` B ` iff ` A = B ` .  Compare ~ climconst .",
    hyps=[HZ, HM, ("3", "|- ( ph -> F e. V )"),
          ("4", "|- ( ph -> A e. CC )"),
          ("5", f"|- ( {P} -> {FK} = A )")],
    concl="|- ( ph -> ( F ~~> B <-> A = B ) )",
    steps=[
        ("c", "climconst", "1 2 3 4 5"),
        ("u", "climuni", "", "|- ( ( F ~~> A /\\ F ~~> B ) -> A = B )"),
        ("f1", "sylan", "c u"),
        ("fw", "ex", "f1"),
        ("bq", "breq2", "", "|- ( A = B -> ( F ~~> A <-> F ~~> B ) )"),
        ("bi", "biimpd", "bq"),
        ("cm", "com12", "bi"),
        ("bw", "syl", "c cm"),
        ("qed", "impbid", "fw bw"),
    ],
    dvlines=dk("ph A F M Z"),
)

NG = "( n e. Z |-> ( 0 - ( F ` n ) ) )"
K1 = "( F ` ( k + 1 ) )"
climlb = dict(
    label="climlb", lean="Antitone.le__of__tendsto", module=MONO,
    text="The limit of a nonincreasing sequence is a lower bound.  "
    "Compare ~ climub .",
    hyps=[HZ, ("2", "|- ( ph -> N e. Z )"), ("3", HFA), ("4", FRR),
          ("5", f"|- ( {P} -> {K1} <_ {FK} )")],
    concl="|- ( ph -> A <_ ( F ` N ) )",
    steps=[
        ("nm", "eleqtrdi", "2 1"),
        ("mzi", "eluzel2", "", "|- ( N e. ( ZZ>= ` M ) -> M e. ZZ )"),
        ("mz", "syl", "nm mzi"),
        ("zv0", "fvex", "", "|- ( ZZ>= ` M ) e. _V"),
        ("zv", "eqeltri", "1 zv0"),
        ("gvi", "mptex", "zv", f"|- {NG} e. _V"),
        ("gv", "a1i", "gvi", f"|- ( ph -> {NG} e. _V )"),
        ("eqm", "eqid", "", f"|- {NG} = {NG}"),
        ("c0", "0cnd", "", "|- ( ph -> 0 e. CC )"),
        ("z0", "0red", "", "|- ( ph -> 0 e. RR )"),
        ("c0p", "0cnd", "", f"|- ( {P} -> 0 e. CC )"),
        ("z0p", "0red", "", f"|- ( {P} -> 0 e. RR )"),
        ("fc", "recnd", "4"),
        ("kz", "simpr", "", f"|- ( {P} -> k e. Z )"),
        ("s1", "fveq2", "", "|- ( n = k -> ( F ` n ) = ( F ` k ) )"),
        ("s2", "oveq2d", "s1",
         f"|- ( n = k -> ( 0 - ( F ` n ) ) = ( 0 - {FK} ) )"),
        ("vk", "subcld", "c0p fc"),
        ("gk", "fvmptd3", "eqm s2 kz vk",
         f"|- ( {P} -> ( {NG} ` k ) = ( 0 - {FK} ) )"),
        ("cs", "climsubc2", "1 mz 3 c0 gv fc gk"),
        ("vr", "resubcld", "z0p 4"),
        ("gkr", "eqeltrd", "gk vr"),
        ("k1i", "peano2uzs", "1", "|- ( k e. Z -> ( k + 1 ) e. Z )"),
        ("k1", "syl", "kz k1i"),
        ("al", "ralrimiva", "4", "|- ( ph -> A. k e. Z ( F ` k ) e. RR )"),
        ("cb1", "fveq2", "", "|- ( k = n -> ( F ` k ) = ( F ` n ) )"),
        ("cb2", "eleq1d", "cb1",
         "|- ( k = n -> ( ( F ` k ) e. RR <-> ( F ` n ) e. RR ) )"),
        ("cb", "cbvralvw", "cb2",
         "|- ( A. k e. Z ( F ` k ) e. RR <-> A. n e. Z ( F ` n ) e. RR )"),
        ("aln", "sylib", "al cb"),
        ad("alp", "aln", P, "A. n e. Z ( F ` n ) e. RR"),
        ("t1", "fveq2", "", f"|- ( n = ( k + 1 ) -> ( F ` n ) = {K1} )"),
        ("t2", "eleq1d", "t1",
         f"|- ( n = ( k + 1 ) -> ( ( F ` n ) e. RR <-> {K1} e. RR ) )"),
        ("f1r", "rspcdva", "t2 alp k1"),
        ("u2", "oveq2d", "t1",
         f"|- ( n = ( k + 1 ) -> ( 0 - ( F ` n ) ) = ( 0 - {K1} ) )"),
        ("f1c", "recnd", "f1r"),
        ("v1", "subcld", "c0p f1c"),
        ("gk1", "fvmptd3", "eqm u2 k1 v1",
         f"|- ( {P} -> ( {NG} ` ( k + 1 ) ) = ( 0 - {K1} ) )"),
        ("lb", "lesub2d", "f1r 4 z0p"),
        ("lm", "mpbid", "5 lb"),
        ("gle", "3brtr4d", "lm gk gk1"),
        ("ub", "climub", "1 2 cs gkr gle"),
        ("w1", "fveq2", "", "|- ( n = N -> ( F ` n ) = ( F ` N ) )"),
        ("w2", "oveq2d", "w1",
         "|- ( n = N -> ( 0 - ( F ` n ) ) = ( 0 - ( F ` N ) ) )"),
        ("x1", "eleq1d", "w1",
         "|- ( n = N -> ( ( F ` n ) e. RR <-> ( F ` N ) e. RR ) )"),
        ("fnr", "rspcdva", "x1 aln 2"),
        ("fnc", "recnd", "fnr"),
        ("vn", "subcld", "c0 fnc"),
        ("gn", "fvmptd3", "eqm w2 2 vn",
         f"|- ( ph -> ( {NG} ` N ) = ( 0 - ( F ` N ) ) )"),
        ("ub2", "eqbrtrrd", "gn ub"),
        ("ar", "climrecl", "1 mz 3 4"),
        ("fl", "lesub2d", "ar fnr z0"),
        ("qed", "mpbird", "ub2 fl"),
    ],
    dvlines=["$d k n A $.", "$d k n F $.", "$d k n Z $.", "$d k n M $.",
             "$d k n N $.", "$d k n ph $."],
)

AB = f"( abs ` ( {FK} - A ) )"
climgtev = dict(
    label="climgtev", lean="Filter.Tendsto.eventually__const__lt",
    module=OCL,
    text="If a sequence of reals converges to a limit greater than ` B ` , "
    "then its terms are eventually greater than ` B ` .",
    hyps=[HZ, HM, ("3", HFA), ("4", FRR), ("5", "|- ( ph -> B e. RR )"),
          ("6", "|- ( ph -> B < A )")],
    concl=f"|- ( ph -> {EV} B < {FK} )",
    steps=[
        ("ar", "climrecl", "1 2 3 4"),
        ("dpi", "difrp", "",
         "|- ( ( B e. RR /\\ A e. RR ) -> ( B < A <-> ( A - B ) e. RR+ ) )"),
        ("dp", "syl2anc", "5 ar dpi"),
        ("rp", "mpbid", "6 dp"),
        ("ei", "eqidd", "", f"|- ( {P} -> {FK} = {FK} )"),
        ("ci", "climi2", "1 2 rp ei 3",
         f"|- ( ph -> {EV} {AB} < ( A - B ) )"),
    ] + inner() + [
        ("arx", "syl", "xp ar"),
        ("brx", "syl", "xp 5"),
        ("dr", "rpred", "rp"),
        ("drx", "syl", "xp dr"),
        ("ad", "absdifltd", "fr arx drx"),
        ("acx", "recnd", "arx"),
        ("bcx", "recnd", "brx"),
        ("nn", "nncand", "acx bcx"),
        ("bi", "biimpd", "ad"),
        ("si", "simpl", "",
         f"|- ( ( ( A - ( A - B ) ) < {FK} /\\ {FK} < ( A + ( A - B ) ) ) "
         f"-> ( A - ( A - B ) ) < {FK} )"),
        ("sp", "syl6", "bi si"),
        ("bq", "breq1d", "nn",
         f"|- ( {X} -> ( ( A - ( A - B ) ) < {FK} <-> B < {FK} ) )"),
        ("in", "sylibd", "sp bq"),
        ("ra", "ralimdva", "in"),
        ("rx", "reximdva", "ra"),
        ("qed", "mpd", "ci rx"),
    ],
    dvlines=DV,
)

climltev = dict(
    label="climltev", lean="Filter.Tendsto.eventually__lt__const",
    module=OCL,
    text="If a sequence of reals converges to a limit less than ` B ` , "
    "then its terms are eventually less than ` B ` .",
    hyps=[HZ, HM, ("3", HFA), ("4", FRR), ("5", "|- ( ph -> B e. RR )"),
          ("6", "|- ( ph -> A < B )")],
    concl=f"|- ( ph -> {EV} {FK} < B )",
    steps=[
        ("ar", "climrecl", "1 2 3 4"),
        ("dpi", "difrp", "",
         "|- ( ( A e. RR /\\ B e. RR ) -> ( A < B <-> ( B - A ) e. RR+ ) )"),
        ("dp", "syl2anc", "ar 5 dpi"),
        ("rp", "mpbid", "6 dp"),
        ("ei", "eqidd", "", f"|- ( {P} -> {FK} = {FK} )"),
        ("ci", "climi2", "1 2 rp ei 3",
         f"|- ( ph -> {EV} {AB} < ( B - A ) )"),
    ] + inner() + [
        ("arx", "syl", "xp ar"),
        ("brx", "syl", "xp 5"),
        ("dr", "rpred", "rp"),
        ("drx", "syl", "xp dr"),
        ("ad", "absdifltd", "fr arx drx"),
        ("acx", "recnd", "arx"),
        ("bcx", "recnd", "brx"),
        ("nn", "pncan3d", "acx bcx"),
        ("bi", "biimpd", "ad"),
        ("si", "simpr", "",
         f"|- ( ( ( A - ( B - A ) ) < {FK} /\\ {FK} < ( A + ( B - A ) ) ) "
         f"-> {FK} < ( A + ( B - A ) ) )"),
        ("sp", "syl6", "bi si"),
        ("bq", "breq2d", "nn",
         f"|- ( {X} -> ( {FK} < ( A + ( B - A ) ) <-> {FK} < B ) )"),
        ("in", "sylibd", "sp bq"),
        ("ra", "ralimdva", "in"),
        ("rx", "reximdva", "ra"),
        ("qed", "mpd", "ci rx"),
    ],
    dvlines=DV,
)

CB = "( abs ` ( B - A ) )"
Y = f"( {X} /\\ {AB} < {CB} )"
climneev = dict(
    label="climneev", lean="Filter.Tendsto.eventually__ne", module=SEP,
    text="If a sequence converges to a limit different from ` B ` , then "
    "its terms are eventually different from ` B ` .",
    hyps=[HZ, HM, ("3", HFA), ("4", "|- ( ph -> B e. CC )"),
          ("5", "|- ( ph -> A =/= B )")],
    concl=f"|- ( ph -> {EV} {FK} =/= B )",
    steps=[
        ("aci", "climcl", "", "|- ( F ~~> A -> A e. CC )"),
        ("ac", "syl", "3 aci"),
        ("ne", "necomd", "5"),
        ("sn", "subne0d", "4 ac ne"),
        ("sc", "subcld", "4 ac"),
        ("rpi", "absrpcl", "",
         f"|- ( ( ( B - A ) e. CC /\\ ( B - A ) =/= 0 ) -> {CB} e. RR+ )"),
        ("rp", "syl2anc", "sc sn rpi"),
        ("ei", "eqidd", "", f"|- ( {P} -> {FK} = {FK} )"),
        ("ci", "climi2", "1 2 rp ei 3",
         f"|- ( ph -> {EV} {AB} < {CB} )"),
        ("e", "fvoveq1", "", f"|- ( {FK} = B -> {AB} = {CB} )"),
        ("eb", "breq1d", "e",
         f"|- ( {FK} = B -> ( {AB} < {CB} <-> {CB} < {CB} ) )"),
        ("so", "biimpcd", "eb"),
        ("lt", "simpr", "", f"|- ( {Y} -> {AB} < {CB} )"),
        ("yi", "syl", "lt so"),
        ("nb", "necon3bd", "yi"),
        ("cr", "rpred", "rp"),
    ] + [
        ("yp", "simplll", "", f"|- ( {Y} -> ph )"),
        ("cyy", "syl", "yp cr"),
        ("nl", "ltnrd", "cyy"),
        ("fn", "mpd", "nl nb"),
        ("in", "ex", "fn"),
        ("ra", "ralimdva", "in"),
        ("rx", "reximdva", "ra"),
        ("qed", "mpd", "ci rx"),
    ],
    dvlines=DV,
)

D2 = "( ( A + B ) / 2 )"
climltev2 = dict(
    label="climltev2", lean="Filter.Tendsto.eventually__lt", module=OCL,
    text="If two sequences of reals converge to limits ` A < B ` , then "
    "eventually each term of the first is less than the corresponding "
    "term of the second.",
    hyps=[HZ, HM, ("3", HFA), ("4", "|- ( ph -> G ~~> B )"), ("5", FRR),
          ("6", f"|- ( {P} -> {GK} e. RR )"), ("7", "|- ( ph -> A < B )")],
    concl=f"|- ( ph -> {EV} {FK} < {GK} )",
    steps=[
        ("ar", "climrecl", "1 2 3 5"),
        ("br", "climrecl", "1 2 4 6"),
        ("s", "readdcld", "ar br"),
        ("dr", "rehalfcld", "s"),
        ("a1i", "avglt1", "",
         f"|- ( ( A e. RR /\\ B e. RR ) -> ( A < B <-> A < {D2} ) )"),
        ("a1", "syl2anc", "ar br a1i"),
        ("ad", "mpbid", "7 a1"),
        ("a2i", "avglt2", "",
         f"|- ( ( A e. RR /\\ B e. RR ) -> ( A < B <-> {D2} < B ) )"),
        ("a2", "syl2anc", "ar br a2i"),
        ("db", "mpbid", "7 a2"),
        ("e1", "climltev", "1 2 3 5 dr ad",
         f"|- ( ph -> {EV} {FK} < {D2} )"),
        ("e2", "climgtev", "1 2 4 6 dr db",
         f"|- ( ph -> {EV} {D2} < {GK} )"),
        ("jc", "jca", "e1 e2"),
        ("rq", "rexanuz2", "1",
         f"|- ( {EV} ( {FK} < {D2} /\\ {D2} < {GK} ) <-> "
         f"( {EV} {FK} < {D2} /\\ {EV} {D2} < {GK} ) )"),
        ("both", "sylibr", "jc rq"),
    ] + inner("5") + [
        ("gr", "syl2anc", "xp kz 6"),
        ("drx", "syl", "xp dr"),
        ("lti", "lttr", "",
         f"|- ( ( {FK} e. RR /\\ {D2} e. RR /\\ {GK} e. RR ) -> "
         f"( ( {FK} < {D2} /\\ {D2} < {GK} ) -> {FK} < {GK} ) )"),
        ("in", "syl3anc", "fr drx gr lti"),
        ("ra", "ralimdva", "in"),
        ("rx", "reximdva", "ra"),
        ("qed", "mpd", "both rx"),
    ],
    dvlines=DV + ["$d j k G $."],
)

FN = "( F ` n )"
GN = "( G ` n )"
SS = f"( n e. Z |-> ( {FN} + {GN} ) )"
DD = f"( n e. Z |-> ( {FN} - {GN} ) )"
EE = f"( n e. Z |-> ( abs ` ( {FN} - {GN} ) ) )"
TT = f"( n e. Z |-> ( ( {FN} + {GN} ) + ( abs ` ( {FN} - {GN} ) ) ) )"
SK = f"( {FK} + {GK} )"
DK = f"( {FK} - {GK} )"
EK = f"( abs ` {DK} )"
TK = f"( {SK} + {EK} )"
MX = f"if ( {FK} <_ {GK} , {GK} , {FK} )"
LIM = "( ( ( A + B ) + ( abs ` ( A - B ) ) ) / 2 )"


def mval(tag, mpt, body_n, body_k, eq, cl):
    """Returns steps for a sequence given by a maps-to and its value."""
    return [
        (tag + "x", "mptex", "zv", f"|- {mpt} e. _V"),
        (tag + "v", "a1i", tag + "x", f"|- ( ph -> {mpt} e. _V )"),
        (tag + "q", "eqid", "", f"|- {mpt} = {mpt}"),
        (tag + "k", "fvmptd3", f"{tag}q {eq} kz {cl}",
         f"|- ( {P} -> ( {mpt} ` k ) = {body_k} )"),
    ]


climmax = dict(
    label="climmax", lean="Filter.Tendsto.max", module=OCL,
    text="The termwise maximum of two converging sequences of reals "
    "converges to the maximum of their limits.  The proof uses ~ absmax .",
    hyps=[HZ, HM, ("3", HFA), ("4", "|- ( ph -> G ~~> B )"),
          ("5", "|- ( ph -> H e. X )"), ("6", FRR),
          ("7", f"|- ( {P} -> {GK} e. RR )"),
          ("8", f"|- ( {P} ->\n      ( H ` k ) = {MX} )")],
    concl="|- ( ph -> H ~~> if ( A <_ B , B , A ) )",
    steps=[
        ("zv0", "fvex", "", "|- ( ZZ>= ` M ) e. _V"),
        ("zv", "eqeltri", "1 zv0"),
        ("kz", "simpr", "", f"|- ( {P} -> k e. Z )"),
        ("fc", "recnd", "6"),
        ("gc", "recnd", "7"),
        ("ef", "fveq2", "", f"|- ( n = k -> {FN} = {FK} )"),
        ("eg", "fveq2", "", f"|- ( n = k -> {GN} = {GK} )"),
        ("bs", "oveq12d", "ef eg",
         f"|- ( n = k -> ( {FN} + {GN} ) = {SK} )"),
        ("bd", "oveq12d", "ef eg",
         f"|- ( n = k -> ( {FN} - {GN} ) = {DK} )"),
        ("be", "fveq2d", "bd",
         f"|- ( n = k -> ( abs ` ( {FN} - {GN} ) ) = {EK} )"),
        ("bt", "oveq12d", "bs be",
         f"|- ( n = k -> ( ( {FN} + {GN} ) + "
         f"( abs ` ( {FN} - {GN} ) ) ) = {TK} )"),
        ("sc", "addcld", "fc gc"),
        ("dc", "subcld", "fc gc"),
        ("er", "abscld", "dc"),
        ("ec", "recnd", "er"),
        ("tc", "addcld", "sc ec"),
    ] + mval("s", SS, "", SK, "bs", "sc")
    + mval("d", DD, "", DK, "bd", "dc")
    + mval("e", EE, "", EK, "be", "ec")
    + mval("t", TT, "", TK, "bt", "tc") + [
        ("sl", "climadd", "1 2 3 sv 4 fc gc sk"),
        ("dl", "climsub", "1 2 3 dv 4 fc gc dk"),
        ("dkc", "eqeltrd", "dk dc"),
        ("ea", "fveq2d", "dk",
         f"|- ( {P} -> ( abs ` ( {DD} ` k ) ) = {EK} )"),
        ("ee", "eqtr4d", "ek ea"),
        ("el", "climabs", "1 dl ev 2 dkc ee"),
        ("skc", "eqeltrd", "sk sc"),
        ("ekc", "eqeltrd", "ek ec"),
        ("ta", "oveq12d", "sk ek",
         f"|- ( {P} -> ( ( {SS} ` k ) + ( {EE} ` k ) ) = {TK} )"),
        ("te", "eqtr4d", "tk ta"),
        ("tl", "climadd", "1 2 sl tv el skc ekc te"),
        ("c2", "2cnd", "", "|- ( ph -> 2 e. CC )"),
        ("n2i", "2ne0", ""),
        ("n2", "a1i", "n2i", "|- ( ph -> 2 =/= 0 )"),
        ("tkc", "eqeltrd", "tk tc"),
        ("ami", "absmax", "",
         f"|- ( ( {FK} e. RR /\\ {GK} e. RR ) -> "
         f"{MX} = ( {TK} / 2 ) )"),
        ("am", "syl2anc", "6 7 ami"),
        ("hm", "eqtrd", "8 am"),
        ("td", "oveq1d", "tk",
         f"|- ( {P} -> ( ( {TT} ` k ) / 2 ) = ( {TK} / 2 ) )"),
        ("hk", "eqtr4d", "hm td"),
        ("hl", "climdivc", "1 2 tl c2 n2 5 tkc hk"),
        ("ar", "climrecl", "1 2 3 6"),
        ("br", "climrecl", "1 2 4 7"),
        ("abi", "absmax", "",
         f"|- ( ( A e. RR /\\ B e. RR ) -> if ( A <_ B , B , A ) = {LIM} )"),
        ("ab", "syl2anc", "ar br abi"),
        ("qed", "breqtrrd", "hl ab"),
    ],
    dvlines=dk("ph A B F G H M Z") + [
        "$d n F $.", "$d n G $.", "$d k n $.", "$d n M $.", "$d n Z $.",
        "$d n ph $."],
)

ALL = [climmulc1, climdivc, climsubc1b, climsubc2b, climdivcb, climsub0b,
       climabssub0, climconstb, climlb, climgtev, climltev, climneev,
       climltev2, climmax]
