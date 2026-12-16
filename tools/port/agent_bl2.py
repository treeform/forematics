"""Closed balls in extended metric spaces, second pass, from Mathlib."""
AUTHOR = "opus"
PDEFS = "Mathlib.Topology.MetricSpace.Pseudo.Defs"
PLEM = "Mathlib.Topology.MetricSpace.Pseudo.Lemmas"
XM = "D e. ( *Met ` X )"
H3P = f"( {XM} /\\ P e. X /\\ Q e. X )"
CB = "{ z e. X | ( P D z ) <_ R }"
CU = "{ z e. X | ( Q D z ) <_ T }"
HS = ("1", f"|- S = {CB}")
HU = ("2", f"|- U = {CU}")
DVZ = ["$d z D $.", "$d z P $.", "$d z R $.", "$d z X $."]
DVZU = ["$d z Q $.", "$d z T $."]
PQ = "( P D Q )"
BQ = "( Q ( ball ` D ) T )"
BP = "( P ( ball ` D ) R )"


def dvx(x, others):
    """Returns distinct variable lines between x and the others."""
    return [f"$d {x} {o} $." for o in others]


def thm(label, lean, text, ante, concl, steps, hyps=(), dv=None,
        module=PDEFS):
    """Packs one closed theorem."""
    t = dict(
        label=label, lean=lean, module=module, text=text, hyps=list(hyps),
        concl=f"|- ( {ante} -> {concl} )", steps=steps,
    )
    if dv:
        t["dvlines"] = dv
    return t


def xcl(name, a, b, fd, fa, fb):
    """Returns steps proving that a distance is an extended real."""
    return [
        (name + "i", "xmetcl", "", f"|- ( ( {XM} /\\ {a} e. X /\\ {b} e. X )"
         f" -> ( {a} D {b} ) e. RR* )"),
        (name, "syl3anc", f"{fd} {fa} {fb} {name}i"),
    ]


def cblin(name, src, a="x", hyp="1", center="P", rad="R", ss="S"):
    """Returns steps unpacking a ~ cblel membership into two facts."""
    return [
        (name + "i", "cblel", hyp, f"|- ( {a} e. {ss} <-> ( {a} e. X /\\ "
         f"( {center} D {a} ) <_ {rad} ) )"),
        (name + "b", "sylib", f"{src} {name}i"),
        (name + "x", "simpld", name + "b"),
        (name + "l", "simprd", name + "b"),
    ]


def lift(ctx, names, inner):
    """Returns steps weakening earlier facts to a larger context."""
    return [(n + "2", "adantr", n, f"|- ( {ctx} -> {f} )")
            for n, f in zip(names, inner)]


def ssball(label, lean, text, rel, target, member):
    """Builds closedBall_subset_closedBall' or closedBall_subset_ball'."""
    ha = f"( {H3P} /\\ ( R e. RR* /\\ T e. RR* /\\ ( R +e {PQ} ) {rel} T ) )"
    c = f"( {ha} /\\ x e. S )"
    tr = "xrletrd" if rel == "<_" else "xrlelttrd"
    steps = [
        ("d0", "simpl1", "", f"|- ( {ha} -> {XM} )"),
        ("p0", "simpl2", "", f"|- ( {ha} -> P e. X )"),
        ("q0", "simpl3", "", f"|- ( {ha} -> Q e. X )"),
        ("r0", "simpr1", "", f"|- ( {ha} -> R e. RR* )"),
        ("t0", "simpr2", "", f"|- ( {ha} -> T e. RR* )"),
        ("h0", "simpr3", "", f"|- ( {ha} -> ( R +e {PQ} ) {rel} T )"),
    ] + lift(c, ["d0", "p0", "q0", "r0", "t0", "h0"],
             [XM, "P e. X", "Q e. X", "R e. RR*", "T e. RR*",
              f"( R +e {PQ} ) {rel} T"]) + [
        ("xs", "simpr", "", f"|- ( {c} -> x e. S )"),
    ] + cblin("s", "xs") + xcl("c1", "P", "x", "d02", "p02", "sx") \
        + xcl("c2", "x", "Q", "d02", "sx", "q02") \
        + xcl("c3", "P", "Q", "d02", "p02", "q02") + [
        ("tri", "xmettri2", "", f"|- ( ( {XM} /\\ ( P e. X /\\ x e. X /\\ "
         f"Q e. X ) ) -> ( x D Q ) <_ ( ( P D x ) +e {PQ} ) )"),
        ("tr", "syl13anc", "d02 p02 sx q02 tri"),
        ("lai", "xleadd1a", "", f"|- ( ( ( ( P D x ) e. RR* /\\ R e. RR* "
         f"/\\ {PQ} e. RR* ) /\\ ( P D x ) <_ R ) -> ( ( P D x ) +e {PQ} ) "
         f"<_ ( R +e {PQ} ) )"),
        ("la", "syl31anc", "c1 r02 c3 sl lai"),
        ("s1", "xaddcld", "c1 c3"),
        ("s2", "xaddcld", "r02 c3"),
        ("m1", "xrletrd", "c2 s1 s2 tr la"),
        ("m2", tr, "c2 s2 t02 m1 h02"),
        member,
        ("me", "ex", "mb"),
        ("qed", "ssrdv", "me"),
    ]
    hyps = [HS] + ([HU] if target == "U" else [])
    extra = ["U"] if target == "U" else []
    return thm(label, lean, text, ha, f"S C_ {target}", steps, hyps=hyps,
               dv=DVZ + (DVZU if extra else [])
               + dvx("x", ["D", "P", "Q", "R", "T", "S", "X", "z"] + extra))


cblss2 = ssball(
    "cblss2", "closedBall__subset__closedBall'",
    "A closed ball is included in another closed ball if the radius of the "
    "first plus the distance between the centers is at most the radius of "
    "the second.  Compare ~ cblss and ~ xblss2 .",
    "<_", "U",
    ("mbi", "cblel2", "2", f"|- ( ( {XM} /\\ Q e. X /\\ x e. X ) -> "
     "( x e. U <-> ( x D Q ) <_ T ) )"),
)
cblss2["steps"][-3:-2] = [
    ("mbi", "cblel2", "2", f"|- ( ( {XM} /\\ Q e. X /\\ x e. X ) -> "
     "( x e. U <-> ( x D Q ) <_ T ) )"),
    ("mbb", "syl3anc", "d02 q02 sx mbi"),
    ("mb", "mpbird", "m2 mbb"),
]

cblssbl = ssball(
    "cblssbl", "closedBall__subset__ball'",
    "A closed ball is included in a ball if the radius of the first plus "
    "the distance between the centers is less than the radius of the ball.  "
    "Compare ~ blsscls2 and ~ cblss2 .",
    "<", BQ, None,
)
cblssbl["steps"][-3:-2] = [
    ("mbi", "elbl3", "", f"|- ( ( ( {XM} /\\ T e. RR* ) /\\ ( Q e. X /\\ "
     f"x e. X ) ) -> ( x e. {BQ} <-> ( x D Q ) < T ) )"),
    ("mbb", "syl22anc", "d02 t02 q02 sx mbi"),
    ("mb", "mpbird", "m2 mbb"),
]

HC = f"( {XM} /\\ P e. X /\\ A e. X )"
cblcom = thm(
    "cblcom", "mem__closedBall__comm",
    "Commute the center and the point in closed ball membership.  Compare "
    "~ blcom .",
    HC, "( A e. S <-> P e. U )",
    [
        ("a", "cblel2", "1", f"|- ( {HC} -> ( A e. S <-> ( A D P ) <_ R ) )"),
        ("bi", "cblel2", "2", f"|- ( ( {XM} /\\ A e. X /\\ P e. X ) -> "
         "( P e. U <-> ( P D A ) <_ R ) )"),
        ("b", "3com23", "bi"),
        ("y", "xmetsym", "", f"|- ( {HC} -> ( P D A ) = ( A D P ) )"),
        ("yb", "breq1d", "y", f"|- ( {HC} -> ( ( P D A ) <_ R <-> "
         "( A D P ) <_ R ) )"),
        ("bb", "bitrd", "b yb"),
        ("qed", "bitr4d", "a bb"),
    ],
    hyps=[HS, ("2", "|- U = { z e. X | ( A D z ) <_ R }")],
    dv=DVZ + ["$d z A $."],
)

HG = f"( ( {XM} /\\ P e. X /\\ R e. RR* ) /\\ A e. S )"
cblge0 = thm(
    "cblge0", "nonneg__of__mem__closedBall",
    "A nonempty closed ball has a nonnegative radius.  Compare ~ blgt0 .",
    HG, "0 <_ R",
    [
        ("d", "simpl1", "", f"|- ( {HG} -> {XM} )"),
        ("p", "simpl2", "", f"|- ( {HG} -> P e. X )"),
        ("r", "simpl3", "", f"|- ( {HG} -> R e. RR* )"),
        ("a", "simpr", "", f"|- ( {HG} -> A e. S )"),
    ] + cblin("s", "a", a="A") + [
        ("gi", "xmetge0", "", f"|- ( ( {XM} /\\ P e. X /\\ A e. X ) -> "
         "0 <_ ( P D A ) )"),
        ("g", "syl3anc", "d p sx gi"),
    ] + xcl("c", "P", "A", "d", "p", "sx") + [
        ("z", "0xr", ""),
        ("za", "a1i", "z", f"|- ( {HG} -> 0 e. RR* )"),
        ("qed", "xrletrd", "za c r g sl"),
    ],
    hyps=[HS], dv=DVZ + ["$d z A $."],
)


def inn0(label, lean, text, rtype, ttype, second, lt, mem, core, hyps):
    """Builds a theorem: if the sets meet, the centers are close."""
    inter = f"( S i^i {second} )"
    hd = f"( {H3P} /\\ ( R e. {rtype} /\\ T e. {ttype} /\\ {inter} =/= (/) ) )"
    c = f"( {hd} /\\ x e. {inter} )"
    rel = "<" if lt else "<_"
    steps = [
        ("d0", "simpl1", "", f"|- ( {hd} -> {XM} )"),
        ("p0", "simpl2", "", f"|- ( {hd} -> P e. X )"),
        ("q0", "simpl3", "", f"|- ( {hd} -> Q e. X )"),
        ("r0", "simpr1", "", f"|- ( {hd} -> R e. {rtype} )"),
        ("t0", "simpr2", "", f"|- ( {hd} -> T e. {ttype} )"),
        ("n0", "simpr3", "", f"|- ( {hd} -> {inter} =/= (/) )"),
    ] + lift(c, ["d0", "p0", "q0", "r0", "t0"],
             [XM, "P e. X", "Q e. X", f"R e. {rtype}", f"T e. {ttype}"]) + [
        ("xi", "simpr", "", f"|- ( {c} -> x e. {inter} )"),
        ("el", "elin", "", f"|- ( x e. {inter} <-> ( x e. S /\\ "
         f"x e. {second} ) )"),
        ("e", "sylib", "xi el"),
        ("xs", "simpld", "e"),
        ("xu", "simprd", "e"),
    ] + cblin("s", "xs") + [
        mem,
        ("ub", f"{'syl22anc' if lt else 'syl3anc'}",
         "d02 t02 q02 sx ui" if lt else "d02 q02 sx ui"),
        ("lu", "mpbid", "xu ub"),
        ("tri", "xmettri", "", f"|- ( ( {XM} /\\ ( P e. X /\\ Q e. X /\\ "
         f"x e. X ) ) -> {PQ} <_ ( ( P D x ) +e ( x D Q ) ) )"),
        ("tr", "syl13anc", "d02 p02 q02 sx tri"),
    ] + xcl("c1", "P", "x", "d02", "p02", "sx") \
        + xcl("c2", "x", "Q", "d02", "sx", "q02") \
        + xcl("c3", "P", "Q", "d02", "p02", "q02") + core + [
        ("exa", "ex", "core"),
        ("exl", "exlimdv", "exa", f"|- ( {hd} -> ( E. x x e. {inter} -> "
         f"{PQ} {rel} ( R +e T ) ) )"),
        ("nn", "n0", "", f"|- ( {inter} =/= (/) <-> E. x x e. {inter} )"),
        ("ne", "sylib", "n0 nn"),
        ("qed", "mpd", "ne exl"),
    ]
    extra = ["U"] if HU in hyps else []
    return thm(label, lean, text, hd, f"{PQ} {rel} ( R +e T )", steps,
               hyps=hyps,
               dv=DVZ + (DVZU if extra else [])
               + dvx("x", ["D", "P", "Q", "R", "T", "S", "X", "z"] + extra))


cblinn0 = inn0(
    "cblinn0", "dist__le__add__of__nonempty__closedBall__inter__closedBall",
    "If two closed balls intersect, the distance between their centers is "
    "at most the sum of their radii.  Compare ~ blinn0 .",
    "RR*", "RR*", "U", False,
    ("ui", "cblel2", "2", f"|- ( ( {XM} /\\ Q e. X /\\ x e. X ) -> "
     "( x e. U <-> ( x D Q ) <_ T ) )"),
    [
        ("adi", "xle2add", "", "|- ( ( ( ( P D x ) e. RR* /\\ ( x D Q ) e. "
         "RR* ) /\\ ( R e. RR* /\\ T e. RR* ) ) -> ( ( ( P D x ) <_ R /\\ "
         "( x D Q ) <_ T ) -> ( ( P D x ) +e ( x D Q ) ) <_ ( R +e T ) ) )"),
        ("ad1", "syl22anc", "c1 c2 r02 t02 adi"),
        ("ad", "mp2and", "sl lu ad1"),
        ("s1", "xaddcld", "c1 c2"),
        ("s2", "xaddcld", "r02 t02"),
        ("core", "xrletrd", "c3 s1 s2 tr ad"),
    ],
    [HS, HU],
)

cblblinn0 = inn0(
    "cblblinn0", "dist__lt__add__of__nonempty__closedBall__inter__ball",
    "If a closed ball with a real radius meets a ball, the distance between "
    "their centers is less than the sum of their radii.  Compare ~ blinn0 .",
    "RR", "RR*", BQ, True,
    ("ui", "elbl3", "", f"|- ( ( ( {XM} /\\ T e. RR* ) /\\ ( Q e. X /\\ "
     f"x e. X ) ) -> ( x e. {BQ} <-> ( x D Q ) < T ) )"),
    [
        ("rr", "rexrd", "r02"),
        ("lai", "xleadd1a", "", "|- ( ( ( ( P D x ) e. RR* /\\ R e. RR* /\\ "
         "( x D Q ) e. RR* ) /\\ ( P D x ) <_ R ) -> ( ( P D x ) +e "
         "( x D Q ) ) <_ ( R +e ( x D Q ) ) )"),
        ("la", "syl31anc", "c1 rr c2 sl lai"),
        ("lti", "xltadd2", "", "|- ( ( ( x D Q ) e. RR* /\\ T e. RR* /\\ "
         "R e. RR ) -> ( ( x D Q ) < T <-> ( R +e ( x D Q ) ) < "
         "( R +e T ) ) )"),
        ("lt1", "syl3anc", "c2 t02 r02 lti"),
        ("lt", "mpbid", "lu lt1"),
        ("s1", "xaddcld", "c1 c2"),
        ("s2", "xaddcld", "rr c2"),
        ("s3", "xaddcld", "rr t02"),
        ("m1", "xrletrd", "c3 s1 s2 tr la"),
        ("core", "xrlelttrd", "c3 s2 s3 m1 lt"),
    ],
    [HS],
)

BI = f"( {BP} i^i U )"
HE = f"( {H3P} /\\ ( R e. RR* /\\ T e. RR /\\ {BI} =/= (/) ) )"
blcblinn0 = thm(
    "blcblinn0", "dist__lt__add__of__nonempty__ball__inter__closedBall",
    "If a ball meets a closed ball with a real radius, the distance between "
    "their centers is less than the sum of their radii.  Compare "
    "~ cblblinn0 .",
    HE, f"{PQ} < ( R +e T )",
    [
        ("d", "simpl1", "", f"|- ( {HE} -> {XM} )"),
        ("p", "simpl2", "", f"|- ( {HE} -> P e. X )"),
        ("q", "simpl3", "", f"|- ( {HE} -> Q e. X )"),
        ("r", "simpr1", "", f"|- ( {HE} -> R e. RR* )"),
        ("t", "simpr2", "", f"|- ( {HE} -> T e. RR )"),
        ("n", "simpr3", "", f"|- ( {HE} -> {BI} =/= (/) )"),
        ("ic", "incom", "", f"|- {BI} = ( U i^i {BP} )"),
        ("in", "neeq1i", "ic", f"|- ( {BI} =/= (/) <-> ( U i^i {BP} ) =/= "
         "(/) )"),
        ("nn", "sylib", "n in"),
        ("ci", "cblblinn0", "1", f"|- ( ( ( {XM} /\\ Q e. X /\\ P e. X ) "
         f"/\\ ( T e. RR /\\ R e. RR* /\\ ( U i^i {BP} ) =/= (/) ) ) -> "
         "( Q D P ) < ( T +e R ) )"),
        ("c", "syl33anc", "d q p t r nn ci"),
        ("yi", "xmetsym", "", f"|- ( ( {XM} /\\ Q e. X /\\ P e. X ) -> "
         f"( Q D P ) = {PQ} )"),
        ("y", "syl3anc", "d q p yi"),
        ("tx", "rexrd", "t"),
        ("mi", "xaddcom", "", "|- ( ( T e. RR* /\\ R e. RR* ) -> "
         "( T +e R ) = ( R +e T ) )"),
        ("m", "syl2anc", "tx r mi"),
        ("qed", "3brtr3d", "c y m"),
    ],
    hyps=[("1", f"|- U = {CU}")],
    dv=["$d z D $.", "$d z Q $.", "$d z T $.", "$d z X $."],
)


def disj(label, lean, text, rtype, ttype, inter, lt, base, hyps, dv):
    """Builds the disjointness theorem from a nonempty intersection one."""
    rel = "<" if lt else "<_"
    nrel = "<_" if lt else "<"
    hj = f"( {H3P} /\\ ( R e. {rtype} /\\ T e. {ttype} /\\ ( R +e T ) {rel} "\
        f"{PQ} ) )"
    k = f"( {hj} /\\ {inter} =/= (/) )"
    hd = f"( ( {H3P} /\\ ( R e. {rtype} /\\ T e. {ttype} /\\ {inter} =/= "\
        f"(/) ) ) -> {PQ} {nrel} ( R +e T ) )"
    steps = [
        ("d0", "simpl1", "", f"|- ( {hj} -> {XM} )"),
        ("p0", "simpl2", "", f"|- ( {hj} -> P e. X )"),
        ("q0", "simpl3", "", f"|- ( {hj} -> Q e. X )"),
        ("r0", "simpr1", "", f"|- ( {hj} -> R e. {rtype} )"),
        ("t0", "simpr2", "", f"|- ( {hj} -> T e. {ttype} )"),
        ("l0", "simpr3", "", f"|- ( {hj} -> ( R +e T ) {rel} {PQ} )"),
    ] + lift(k, ["d0", "p0", "q0", "r0", "t0"],
             [XM, "P e. X", "Q e. X", f"R e. {rtype}", f"T e. {ttype}"]) + [
        ("n", "simpr", "", f"|- ( {k} -> {inter} =/= (/) )"),
        ("ji", base, " ".join(h[0] for h in hyps), f"|- {hd}"),
        ("j", "syl33anc", "d02 p02 q02 r02 t02 n ji"),
        ("je", "ex", "j"),
        ("jn", "necon1bd", "je"),
    ] + xcl("c", "P", "Q", "d0", "p0", "q0")
    rx = "r0"
    tx = "t0"
    if rtype == "RR":
        steps.append(("rx", "rexrd", "r0"))
        rx = "rx"
    if ttype == "RR":
        steps.append(("tx", "rexrd", "t0"))
        tx = "tx"
    steps += [
        ("rt", "xaddcld", f"{rx} {tx}"),
        ("ni", "xrltnle" if lt else "xrlenlt", "",
         f"|- ( ( ( R +e T ) e. RR* /\\ {PQ} e. RR* ) -> ( ( R +e T ) {rel} "
         f"{PQ} <-> -. {PQ} {nrel} ( R +e T ) ) )"),
        ("nl", "syl2anc", "rt c ni"),
        ("nm", "mpbid", "l0 nl"),
        ("qed", "mpd", "nm jn"),
    ]
    return thm(label, lean, text, hj, f"{inter} = (/)", steps, hyps=hyps,
               dv=dv)


cbldisj = disj(
    "cbldisj", "closedBall__disjoint__closedBall",
    "Two closed balls are disjoint if the sum of their radii is less than "
    "the distance between their centers.  Compare ~ bldisj .",
    "RR*", "RR*", "( S i^i U )", True, "cblinn0", [HS, HU], DVZ + DVZU,
)

cblbldisj = disj(
    "cblbldisj", "closedBall__disjoint__ball",
    "A closed ball with a real radius and a ball are disjoint if the sum of "
    "their radii is at most the distance between their centers.  Compare "
    "~ bldisj .",
    "RR", "RR*", f"( S i^i {BQ} )", False, "cblblinn0", [HS], DVZ,
)

blcbldisj = disj(
    "blcbldisj", "ball__disjoint__closedBall",
    "A ball and a closed ball with a real radius are disjoint if the sum of "
    "their radii is at most the distance between their centers.  Compare "
    "~ bldisj .",
    "RR*", "RR", BI, False, "blcblinn0", [("1", f"|- U = {CU}")],
    ["$d z D $.", "$d z Q $.", "$d z T $.", "$d z X $."],
)

# Topological facts.  J is the metric topology, S a closed ball.
HJ = ("1", "|- J = ( MetOpen ` D )")
HS2 = ("2", f"|- S = {CB}")
H3 = f"( {XM} /\\ P e. X /\\ R e. RR* )"

cblcls = thm(
    "cblcls", "closure__closedBall",
    "A closed ball is equal to its closure.  Compare ~ blcld .",
    H3, "( ( cls ` J ) ` S ) = S",
    [
        ("c", "blcld", "1 2", f"|- ( {H3} -> S e. ( Clsd ` J ) )"),
        ("ci", "cldcls", "", "|- ( S e. ( Clsd ` J ) -> "
         "( ( cls ` J ) ` S ) = S )"),
        ("qed", "syl", "c ci"),
    ],
    hyps=[HJ, HS2], dv=DVZ, module=PLEM,
)


def topsteps(ctx, fd):
    """Returns steps for J e. Top and S C_ U. J in a context."""
    return [
        ("tpi", "mopntop", "1", f"|- ( {XM} -> J e. Top )"),
        ("tp", "syl", f"{fd} tpi"),
        ("sr", "ssrab2", "", f"|- {CB} C_ X"),
        ("ss", "eqsstri", "2 sr"),
        ("ssa", "a1i", "ss", f"|- ( {ctx} -> S C_ X )"),
        ("uni", "mopnuni", "1", f"|- ( {XM} -> X = U. J )"),
        ("un", "syl", f"{fd} uni"),
        ("su", "sseqtrd", "ssa un"),
        ("e", "eqid", "", "|- U. J = U. J"),
    ]


blssntrcbl = thm(
    "blssntrcbl", "ball__subset__interior__closedBall",
    "A ball is included in the interior of the closed ball with the same "
    "center and radius.  Compare ~ blsscbl .",
    H3, f"{BP} C_ ( ( int ` J ) ` S )",
    [
        ("d", "simp1", "", f"|- ( {H3} -> {XM} )"),
    ] + topsteps(H3, "d") + [
        ("o", "blopn", "1", f"|- ( {H3} -> {BP} e. J )"),
        ("bs", "blsscbl", "2", f"|- ( {H3} -> {BP} C_ S )"),
        ("ni", "ssntr", "e", f"|- ( ( ( J e. Top /\\ S C_ U. J ) /\\ "
         f"( {BP} e. J /\\ {BP} C_ S ) ) -> {BP} C_ ( ( int ` J ) ` S ) )"),
        ("qed", "syl22anc", "tp su o bs ni"),
    ],
    hyps=[HJ, HS2], dv=DVZ,
)

HN = f"( {H3} /\\ A e. {BP} )"
NA = "( ( nei ` J ) ` { A } )"
cblnei2 = thm(
    "cblnei2", "closedBall__mem__nhds__of__mem",
    "A closed ball is a neighborhood of every point of the ball with the "
    "same center and radius.  Compare ~ blnei .",
    HN, f"S e. {NA}",
    [
        ("d", "simpl1", "", f"|- ( {HN} -> {XM} )"),
        ("p", "simpl2", "", f"|- ( {HN} -> P e. X )"),
        ("r", "simpl3", "", f"|- ( {HN} -> R e. RR* )"),
        ("a", "simpr", "", f"|- ( {HN} -> A e. {BP} )"),
    ] + topsteps(HN, "d") + [
        ("oi", "blopn", "1", f"|- ( {H3} -> {BP} e. J )"),
        ("o", "syl3anc", "d p r oi"),
        ("nbi", "opnneip", "", f"|- ( ( J e. Top /\\ {BP} e. J /\\ "
         f"A e. {BP} ) -> {BP} e. {NA} )"),
        ("nb", "syl3anc", "tp o a nbi"),
        ("bsi", "blsscbl", "2", f"|- ( {H3} -> {BP} C_ S )"),
        ("bs", "syl3anc", "d p r bsi"),
        ("ni", "ssnei2", "e", f"|- ( ( ( J e. Top /\\ {BP} e. {NA} ) /\\ "
         f"( {BP} C_ S /\\ S C_ U. J ) ) -> S e. {NA} )"),
        ("qed", "syl22anc", "tp nb bs su ni"),
    ],
    hyps=[HJ, HS2], dv=DVZ,
)

H3R = f"( {XM} /\\ P e. X /\\ R e. RR+ )"
cblnei = thm(
    "cblnei", "closedBall__mem__nhds",
    "A closed ball with a positive radius is a neighborhood of its center.  "
    "Compare ~ blnei .",
    H3R, "S e. ( ( nei ` J ) ` { P } )",
    [
        ("d", "simp1", "", f"|- ( {H3R} -> {XM} )"),
        ("p", "simp2", "", f"|- ( {H3R} -> P e. X )"),
        ("r", "simp3", "", f"|- ( {H3R} -> R e. RR+ )"),
        ("rx", "rpxrd", "r"),
        ("c", "blcntr", "", f"|- ( {H3R} -> P e. {BP} )"),
        ("ci", "cblnei2", "1 2", f"|- ( ( {H3} /\\ P e. {BP} ) -> "
         "S e. ( ( nei ` J ) ` { P } ) )"),
        ("qed", "syl31anc", "d p rx c ci"),
    ],
    hyps=[HJ, HS2], dv=DVZ,
)

# Metric.mem_closure_iff.
HM = f"( {XM} /\\ S C_ X /\\ P e. X )"
CL = "( ( cls ` J ) ` S )"
BX = "( P ( ball ` D ) x )"
SB = f"( S i^i {BX} )"
K1 = f"( {HM} /\\ x e. RR+ )"
K2 = f"( {K1} /\\ y e. S )"
F = f"( ( {HM} /\\ P e. {CL} ) /\\ x e. RR+ )"
ALLX = f"A. x e. RR+ {SB} =/= (/)"
G = f"( {HM} /\\ {ALLX} )"
W = f"( ( {G} /\\ u e. J ) /\\ P e. u )"
BV = "( P ( ball ` D ) v )"
SBV = f"( S i^i {BV} )"
V1 = f"( {W} /\\ v e. RR+ )"
V = f"( {V1} /\\ {BV} C_ u )"
metelcls2 = thm(
    "metelcls2", "Metric.mem__closure__iff",
    "A point belongs to the closure of a subset of an extended metric space "
    "iff the subset has points arbitrarily close to it.  Compare "
    "~ metelcls .",
    HM, f"( P e. {CL} <-> A. x e. RR+ E. y e. S ( P D y ) < x )",
    [
        # The ball of radius x meets S iff S has a point within x.
        ("i1", "inn0", "", f"|- ( {SB} =/= (/) <-> E. y e. S y e. {BX} )"),
        ("kd", "simpl1", "", f"|- ( {K1} -> {XM} )"),
        ("ks", "simpl2", "", f"|- ( {K1} -> S C_ X )"),
        ("kp", "simpl3", "", f"|- ( {K1} -> P e. X )"),
        ("kx", "simpr", "", f"|- ( {K1} -> x e. RR+ )"),
        ("kxr", "rpxrd", "kx"),
        ("kd2", "adantr", "kd", f"|- ( {K2} -> {XM} )"),
        ("kp2", "adantr", "kp", f"|- ( {K2} -> P e. X )"),
        ("kxr2", "adantr", "kxr", f"|- ( {K2} -> x e. RR* )"),
        ("ky", "sselda", "ks", f"|- ( {K2} -> y e. X )"),
        ("ebi", "elbl2", "", f"|- ( ( ( {XM} /\\ x e. RR* ) /\\ ( P e. X /\\ "
         f"y e. X ) ) -> ( y e. {BX} <-> ( P D y ) < x ) )"),
        ("eb", "syl22anc", "kd2 kxr2 kp2 ky ebi"),
        ("rb", "rexbidva", "eb"),
        ("lx", "bitrid", "i1 rb"),
        ("all", "ralbidva", "lx"),
        # Forward direction.
        ("fd", "simpll1", "", f"|- ( {F} -> {XM} )"),
        ("fs", "simpll2", "", f"|- ( {F} -> S C_ X )"),
        ("fp", "simpll3", "", f"|- ( {F} -> P e. X )"),
        ("fc", "simplr", "", f"|- ( {F} -> P e. {CL} )"),
        ("fx", "simpr", "", f"|- ( {F} -> x e. RR+ )"),
        ("fxr", "rpxrd", "fx"),
        ("tpi", "mopntop", "1", f"|- ( {XM} -> J e. Top )"),
        ("ftp", "syl", "fd tpi"),
        ("uni", "mopnuni", "1", f"|- ( {XM} -> X = U. J )"),
        ("fun", "syl", "fd uni"),
        ("fsu", "sseqtrd", "fs fun"),
        ("e", "eqid", "", "|- U. J = U. J"),
        ("foi", "blopn", "1", f"|- ( ( {XM} /\\ P e. X /\\ x e. RR* ) -> "
         f"{BX} e. J )"),
        ("fo", "syl3anc", "fd fp fxr foi"),
        ("fci", "blcntr", "", f"|- ( ( {XM} /\\ P e. X /\\ x e. RR+ ) -> "
         f"P e. {BX} )"),
        ("fcn", "syl3anc", "fd fp fx fci"),
        ("fni", "clsndisj", "e", f"|- ( ( ( J e. Top /\\ S C_ U. J /\\ "
         f"P e. {CL} ) /\\ ( {BX} e. J /\\ P e. {BX} ) ) -> "
         f"( {BX} i^i S ) =/= (/) )"),
        ("fn", "syl32anc", "ftp fsu fc fo fcn fni"),
        ("fq", "incom", "", f"|- ( {BX} i^i S ) = {SB}"),
        ("fr", "neeq1i", "fq", f"|- ( ( {BX} i^i S ) =/= (/) <-> {SB} =/= "
         "(/) )"),
        ("ff", "sylib", "fn fr"),
        ("fa", "ralrimiva", "ff"),
        ("fw", "ex", "fa"),
        # Backward direction.
        ("gd", "simpl1", "", f"|- ( {G} -> {XM} )"),
        ("gs", "simpl2", "", f"|- ( {G} -> S C_ X )"),
        ("gp", "simpl3", "", f"|- ( {G} -> P e. X )"),
        ("ga", "simpr", "", f"|- ( {G} -> {ALLX} )"),
        ("wd", "ad2antrr", "gd", f"|- ( {W} -> {XM} )"),
        ("wa", "ad2antrr", "ga", f"|- ( {W} -> {ALLX} )"),
        ("wu", "simplr", "", f"|- ( {W} -> u e. J )"),
        ("wp", "simpr", "", f"|- ( {W} -> P e. u )"),
        ("mi", "mopni2", "1", f"|- ( ( {XM} /\\ u e. J /\\ P e. u ) -> "
         f"E. v e. RR+ {BV} C_ u )"),
        ("m", "syl3anc", "wd wu wp mi"),
        ("va", "adantr", "wa", f"|- ( {V1} -> {ALLX} )"),
        ("vx", "simpr", "", f"|- ( {V1} -> v e. RR+ )"),
        ("o1", "oveq2", "", f"|- ( x = v -> {BX} = {BV} )"),
        ("o2", "ineq2d", "o1", f"|- ( x = v -> {SB} = {SBV} )"),
        ("o3", "neeq1d", "o2", f"|- ( x = v -> ( {SB} =/= (/) <-> "
         f"{SBV} =/= (/) ) )"),
        ("rni", "rspcv", "o3", f"|- ( v e. RR+ -> ( {ALLX} -> "
         f"{SBV} =/= (/) ) )"),
        ("rn", "sylc", "vx va rni"),
        ("vn", "adantr", "rn", f"|- ( {V} -> {SBV} =/= (/) )"),
        ("vb", "simpr", "", f"|- ( {V} -> {BV} C_ u )"),
        ("vsi", "sslin", "", f"|- ( {BV} C_ u -> {SBV} C_ ( S i^i u ) )"),
        ("vs", "syl", "vb vsi"),
        ("vqi", "ssn0", "", f"|- ( ( {SBV} C_ ( S i^i u ) /\\ {SBV} =/= "
         "(/) ) -> ( S i^i u ) =/= (/) )"),
        ("vq", "syl2anc", "vs vn vqi"),
        ("vc", "incom", "", "|- ( S i^i u ) = ( u i^i S )"),
        ("vd", "neeq1i", "vc", "|- ( ( S i^i u ) =/= (/) <-> ( u i^i S ) "
         "=/= (/) )"),
        ("ve", "sylib", "vq vd"),
        ("vex", "ex", "ve"),
        ("vr", "rexlimdva", "vex"),
        ("w", "mpd", "m vr"),
        ("wex", "ex", "w"),
        ("wr", "ralrimiva", "wex"),
        ("gtp", "syl", "gd tpi"),
        ("gun", "syl", "gd uni"),
        ("gsu", "sseqtrd", "gs gun"),
        ("gpu", "eleqtrd", "gp gun"),
        ("eci", "elcls", "e", f"|- ( ( J e. Top /\\ S C_ U. J /\\ "
         f"P e. U. J ) -> ( P e. {CL} <-> A. u e. J ( P e. u -> "
         "( u i^i S ) =/= (/) ) ) )"),
        ("ec", "syl3anc", "gtp gsu gpu eci"),
        ("bw", "mpbird", "wr ec"),
        ("bwe", "ex", "bw"),
        ("mm", "impbid", "fw bwe"),
        ("qed", "bitrd", "mm all"),
    ],
    hyps=[HJ],
    dv=[f"$d {a} {b} $." for a, b in
        (("x", "y"), ("x", "u"), ("y", "u"), ("v", "x"), ("v", "y"),
         ("v", "u"))]
    + [f"$d {a} {b} $." for a in "xyuv" for b in ("D", "J", "P", "S", "X")],
)

ALL = [
    cblss2, cblssbl, cblcom, cblge0, cblinn0, cblblinn0, blcblinn0,
    cbldisj, cblbldisj, blcbldisj, cblcls, blssntrcbl, cblnei2, cblnei,
    metelcls2,
]
