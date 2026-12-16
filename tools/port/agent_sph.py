"""Spheres and dense sets in extended metric spaces, from Mathlib."""
AUTHOR = "opus"
PDEFS = "Mathlib.Topology.MetricSpace.Pseudo.Defs"
PLEM = "Mathlib.Topology.MetricSpace.Pseudo.Lemmas"
XM = "D e. ( *Met ` X )"
H2 = f"( {XM} /\\ P e. X )"
H3 = f"( {XM} /\\ P e. X /\\ R e. RR* )"
HC = f"( {XM} /\\ P e. X /\\ A e. X )"
BL = "( P ( ball ` D ) R )"
SP = "{ z e. X | ( P D z ) = R }"
CB = "{ z e. X | ( P D z ) <_ R }"
RL = "{ z e. X | ( P D z ) < R }"
DZ = "( P D z )"
HT = ("1", f"|- T = {SP}")
HS = ("2", f"|- S = {CB}")
HJ = ("1", "|- J = ( MetOpen ` D )")
DVZ = ["$d z D $.", "$d z P $.", "$d z R $.", "$d z X $."]
CLS = "( ( cls ` J ) ` S )"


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


def sphin(name, src, a, hyp="1"):
    """Returns steps unpacking a sphere membership into two facts."""
    return [
        (name + "i", "sphel", hyp, f"|- ( {a} e. T <-> ( {a} e. X /\\ "
         f"( P D {a} ) = R ) )"),
        (name + "b", "sylib", f"{src} {name}i"),
        (name + "x", "simpld", name + "b"),
        (name + "l", "simprd", name + "b"),
    ]


def blv(name, ctx, rad="R", fd="d", fp="p", fr="r"):
    """Returns steps writing a ball as a restricted class abstraction."""
    return [
        (name + "i", "blval", "", f"|- ( ( {XM} /\\ P e. X /\\ {rad} e. RR* )"
         f" -> ( P ( ball ` D ) {rad} ) = {{ z e. X | {DZ} < {rad} }} )"),
        (name, "syl3anc", f"{fd} {fp} {fr} {name}i"),
    ]


S3 = [
    ("d", "simp1", "", f"|- ( {H3} -> {XM} )"),
    ("p", "simp2", "", f"|- ( {H3} -> P e. X )"),
    ("r", "simp3", "", f"|- ( {H3} -> R e. RR* )"),
]


def ctx3(c):
    """Returns steps unpacking ( H3 /\\ z e. X ) into its parts."""
    return [
        ("cd", "simpl1", "", f"|- ( {c} -> {XM} )"),
        ("cp", "simpl2", "", f"|- ( {c} -> P e. X )"),
        ("cr", "simpl3", "", f"|- ( {c} -> R e. RR* )"),
        ("cz", "simpr", "", f"|- ( {c} -> z e. X )"),
        ("cci", "xmetcl", "", f"|- ( ( {XM} /\\ P e. X /\\ z e. X ) -> "
         f"{DZ} e. RR* )"),
        ("cc", "syl3anc", "cd cp cz cci"),
    ]


sphel = dict(
    label="sphel", lean="Metric.mem__sphere'", module=PDEFS,
    text="Membership in a sphere, written as the set of points whose "
    "distance from the center equals the radius.  Compare ~ cblel .",
    hyps=[HT], concl="|- ( A e. T <-> ( A e. X /\\ ( P D A ) = R ) )",
    steps=[
        ("o", "oveq2", "", f"|- ( z = A -> {DZ} = ( P D A ) )"),
        ("b", "eqeq1d", "o", f"|- ( z = A -> ( {DZ} = R <-> "
         "( P D A ) = R ) )"),
        ("qed", "elrab2", "b 1"),
    ],
    dvlines=DVZ + ["$d z A $."],
)

sphel2 = thm(
    "sphel2", "Metric.mem__sphere",
    "Membership in a sphere, with the distance written from the point to "
    "the center.  Compare ~ cblel2 .",
    HC, "( A e. T <-> ( A D P ) = R )",
    [
        ("c", "sphel", "1", "|- ( A e. T <-> ( A e. X /\\ "
         "( P D A ) = R ) )"),
        ("ca", "a1i", "c", f"|- ( {HC} -> ( A e. T <-> ( A e. X /\\ "
         "( P D A ) = R ) ) )"),
        ("a", "simp3", "", f"|- ( {HC} -> A e. X )"),
        ("b", "biantrurd", "a", f"|- ( {HC} -> ( ( P D A ) = R <-> "
         "( A e. X /\\ ( P D A ) = R ) ) )"),
        ("e", "bitr4d", "ca b"),
        ("y", "xmetsym", "", f"|- ( {HC} -> ( P D A ) = ( A D P ) )"),
        ("yb", "eqeq1d", "y", f"|- ( {HC} -> ( ( P D A ) = R <-> "
         "( A D P ) = R ) )"),
        ("qed", "bitrd", "e yb"),
    ],
    hyps=[HT], dv=DVZ + ["$d z A $."],
)

sphcom = thm(
    "sphcom", "Metric.mem__sphere__comm",
    "Commute the center and the point in sphere membership.  Compare "
    "~ cblcom .",
    HC, "( A e. T <-> P e. U )",
    [
        ("a", "sphel2", "1", f"|- ( {HC} -> ( A e. T <-> ( A D P ) = R ) )"),
        ("bi", "sphel", "2", "|- ( P e. U <-> ( P e. X /\\ "
         "( A D P ) = R ) )"),
        ("b", "a1i", "bi", f"|- ( {HC} -> ( P e. U <-> ( P e. X /\\ "
         "( A D P ) = R ) ) )"),
        ("p", "simp2", "", f"|- ( {HC} -> P e. X )"),
        ("c", "biantrurd", "p", f"|- ( {HC} -> ( ( A D P ) = R <-> "
         "( P e. X /\\ ( A D P ) = R ) ) )"),
        ("e", "bitr4d", "c b"),
        ("qed", "bitrd", "a e"),
    ],
    hyps=[HT, ("2", "|- U = { z e. X | ( A D z ) = R }")],
    dv=DVZ + ["$d z A $."],
)

HG = f"( {H2} /\\ A e. T )"
sphge0 = thm(
    "sphge0", "Metric.nonneg__of__mem__sphere",
    "A nonempty sphere has a nonnegative radius.  Compare ~ cblge0 .",
    HG, "0 <_ R",
    [
        ("d", "simpll", "", f"|- ( {HG} -> {XM} )"),
        ("p", "simplr", "", f"|- ( {HG} -> P e. X )"),
        ("a", "simpr", "", f"|- ( {HG} -> A e. T )"),
    ] + sphin("s", "a", "A") + [
        ("gi", "xmetge0", "", f"|- ( {HC} -> 0 <_ ( P D A ) )"),
        ("g", "syl3anc", "d p sx gi"),
        ("qed", "breqtrd", "g sl"),
    ],
    hyps=[HT], dv=DVZ + ["$d z A $."],
)

HN = f"( ( {XM} /\\ P e. X /\\ R =/= 0 ) /\\ A e. T )"
sphne = thm(
    "sphne", "Metric.ne__of__mem__sphere",
    "A point on a sphere of nonzero radius differs from the center.",
    HN, "A =/= P",
    [
        ("d", "simpl1", "", f"|- ( {HN} -> {XM} )"),
        ("p", "simpl2", "", f"|- ( {HN} -> P e. X )"),
        ("n", "simpl3", "", f"|- ( {HN} -> R =/= 0 )"),
        ("a", "simpr", "", f"|- ( {HN} -> A e. T )"),
    ] + sphin("s", "a", "A") + [
        ("m", "neeq1d", "sl", f"|- ( {HN} -> ( ( P D A ) =/= 0 <-> "
         "R =/= 0 ) )"),
        ("k", "mpbird", "n m"),
        ("ni", "xmetne0", "", f"|- ( {HC} -> ( ( P D A ) =/= 0 <-> "
         "P =/= A ) )"),
        ("nn", "syl3anc", "d p sx ni"),
        ("pa", "mpbid", "k nn"),
        ("qed", "necomd", "pa"),
    ],
    hyps=[HT], dv=DVZ + ["$d z A $."],
)

HE = f"( {XM} /\\ P e. X /\\ R < 0 )"
CE = f"( {HE} /\\ y e. T )"
spheq0 = thm(
    "spheq0", "Metric.sphere__eq__empty__of__neg",
    "A sphere of negative radius is empty.  Compare ~ cbleq0 .",
    HE, "T = (/)",
    [
        ("d", "simpl1", "", f"|- ( {CE} -> {XM} )"),
        ("p", "simpl2", "", f"|- ( {CE} -> P e. X )"),
        ("lt", "simpl3", "", f"|- ( {CE} -> R < 0 )"),
        ("a", "simpr", "", f"|- ( {CE} -> y e. T )"),
        ("gi", "sphge0", "1", f"|- ( ( {H2} /\\ y e. T ) -> 0 <_ R )"),
        ("g", "syl21anc", "d p a gi"),
    ] + sphin("s", "a", "y") + [
        ("ci", "xmetcl", "", f"|- ( ( {XM} /\\ P e. X /\\ y e. X ) -> "
         "( P D y ) e. RR* )"),
        ("c", "syl3anc", "d p sx ci"),
        ("r", "eqeltrrd", "sl c"),
        ("z", "0xr", ""),
        ("za", "a1i", "z", f"|- ( {CE} -> 0 e. RR* )"),
        ("ti", "xrlenlt", "", "|- ( ( 0 e. RR* /\\ R e. RR* ) -> "
         "( 0 <_ R <-> -. R < 0 ) )"),
        ("t", "syl2anc", "za r ti"),
        ("nl", "mpbid", "g t"),
        ("f", "pm2.65da", "lt nl"),
        ("qed", "eq0rdv", "f"),
    ],
    hyps=[HT], dv=DVZ + ["$d y D $.", "$d y P $.", "$d y R $.",
                         "$d y T $.", "$d y X $.", "$d y z $."],
)

C2 = f"( {H2} /\\ z e. X )"
sphsscbl = thm(
    "sphsscbl", "Metric.sphere__subset__closedBall",
    "A sphere is a subset of the closed ball with the same center and "
    "radius.",
    H2, "T C_ S",
    [
        ("d", "simpll", "", f"|- ( {C2} -> {XM} )"),
        ("p", "simplr", "", f"|- ( {C2} -> P e. X )"),
        ("w", "simpr", "", f"|- ( {C2} -> z e. X )"),
        ("ci", "xmetcl", "", f"|- ( ( {XM} /\\ P e. X /\\ z e. X ) -> "
         f"{DZ} e. RR* )"),
        ("c", "syl3anc", "d p w ci"),
        ("le", "xrleidd", "c"),
        ("bq", "breq2", "", f"|- ( {DZ} = R -> ( {DZ} <_ {DZ} <-> "
         f"{DZ} <_ R ) )"),
        ("im", "biimpd", "bq"),
        ("cm", "com12", "im"),
        ("ri", "syl", "le cm"),
        ("rs", "ss2rabdv", "ri"),
        ("qed", "3sstr4g", "rs 1 2"),
    ],
    hyps=[HT, HS], dv=DVZ,
)

HB = f"( {XM} /\\ P e. X /\\ R < S )"
CBB = f"( {HB} /\\ z e. X )"
sphssbl = thm(
    "sphssbl", "Metric.sphere__subset__ball",
    "A sphere is a subset of a concentric ball with a larger radius.",
    HB, "T C_ ( P ( ball ` D ) S )",
    [
        ("d", "simp1", "", f"|- ( {HB} -> {XM} )"),
        ("p", "simp2", "", f"|- ( {HB} -> P e. X )"),
        ("lt", "simp3", "", f"|- ( {HB} -> R < S )"),
        ("lx", "ltrelxr", ""),
        ("bi", "brel", "lx", "|- ( R < S -> ( R e. RR* /\\ S e. RR* ) )"),
        ("rs", "syl", "lt bi"),
        ("s", "simprd", "rs"),
    ] + blv("b", HB, rad="S", fr="s") + [
        ("clt", "simpl3", "", f"|- ( {CBB} -> R < S )"),
        ("bq", "breq1", "", f"|- ( {DZ} = R -> ( {DZ} < S <-> R < S ) )"),
        ("im", "biimprd", "bq"),
        ("cm", "com12", "im"),
        ("ri", "syl", "clt cm"),
        ("ss", "ss2rabdv", "ri", f"|- ( {HB} -> {SP} C_ "
         f"{{ z e. X | {DZ} < S }} )"),
        ("st", "sseqtrrd", "ss b"),
        ("qed", "eqsstrid", "1 st"),
    ],
    hyps=[HT], dv=DVZ + ["$d z S $."],
)

AN = f"( {DZ} = R /\\ {DZ} < R )"
sphbldisj = thm(
    "sphbldisj", "Metric.sphere__disjoint__ball",
    "A sphere and the open ball with the same center and radius are "
    "disjoint.",
    H3, f"( T i^i {BL} ) = (/)",
    S3 + blv("b", H3) + [
        ("e1", "ineq2d", "b", f"|- ( {H3} -> ( T i^i {BL} ) = "
         f"( T i^i {RL} ) )"),
        ("e2", "ineq1i", "1", f"|- ( T i^i {RL} ) = ( {SP} i^i {RL} )"),
        ("e3", "inrab", "", f"|- ( {SP} i^i {RL} ) = "
         f"{{ z e. X | {AN} }}"),
        ("e23", "eqtri", "e2 e3"),
        ("e4", "eqtrdi", "e1 e23"),
        ("nr", "xrltnr", "", "|- ( R e. RR* -> -. R < R )"),
        ("n", "syl", "r nr"),
        ("bq", "breq1", "", f"|- ( {DZ} = R -> ( {DZ} < R <-> R < R ) )"),
        ("ba", "biimpa", "bq"),
        ("ns", "nsyl", "n ba"),
        ("al", "ralrimivw", "ns", f"|- ( {H3} -> A. z e. X -. {AN} )"),
        ("req", "rabeq0", "", f"|- ( {{ z e. X | {AN} }} = (/) <-> "
         f"A. z e. X -. {AN} )"),
        ("e5", "sylibr", "al req"),
        ("qed", "eqtrd", "e4 e5"),
    ],
    hyps=[HT], dv=DVZ,
)

C3 = f"( {H3} /\\ z e. X )"
OR = f"( {DZ} < R \\/ {DZ} = R )"
blunsph = thm(
    "blunsph", "Metric.ball__union__sphere",
    "The union of a ball and the sphere with the same center and radius is "
    "the closed ball.",
    H3, f"( {BL} u. T ) = S",
    S3 + blv("b", H3) + [
        ("e1", "uneq1d", "b", f"|- ( {H3} -> ( {BL} u. T ) = "
         f"( {RL} u. T ) )"),
        ("e2", "uneq2i", "1", f"|- ( {RL} u. T ) = ( {RL} u. {SP} )"),
        ("e3", "unrab", "", f"|- ( {RL} u. {SP} ) = {{ z e. X | {OR} }}"),
        ("e23", "eqtri", "e2 e3"),
        ("e4", "eqtrdi", "e1 e23"),
    ] + ctx3(C3) + [
        ("lei", "xrleloe", "", f"|- ( ( {DZ} e. RR* /\\ R e. RR* ) -> "
         f"( {DZ} <_ R <-> {OR} ) )"),
        ("le", "syl2anc", "cc cr lei"),
        ("leb", "bicomd", "le"),
        ("e5", "rabbidva", "leb"),
        ("e6", "eqtrd", "e4 e5"),
        ("qed", "eqtr4di", "e6 2"),
    ],
    hyps=[HT, HS], dv=DVZ,
)

sphunbl = thm(
    "sphunbl", "Metric.sphere__union__ball",
    "The union of a sphere and the ball with the same center and radius is "
    "the closed ball.",
    H3, f"( T u. {BL} ) = S",
    [
        ("c", "uncom", "", f"|- ( T u. {BL} ) = ( {BL} u. T )"),
        ("u", "blunsph", "1 2", f"|- ( {H3} -> ( {BL} u. T ) = S )"),
        ("qed", "eqtrid", "c u"),
    ],
    hyps=[HT, HS], dv=DVZ,
)

DS = f"( {DZ} <_ R /\\ -. {DZ} = R )"
cbldifsph = thm(
    "cbldifsph", "Metric.closedBall__sdiff__sphere",
    "Removing the sphere from a closed ball leaves the open ball with the "
    "same center and radius.",
    H3, f"( S \\ T ) = {BL}",
    S3 + [
        ("e1", "difeq12i", "2 1", f"|- ( S \\ T ) = ( {CB} \\ {SP} )"),
        ("e2", "difrab", "", f"|- ( {CB} \\ {SP} ) = {{ z e. X | {DS} }}"),
        ("e12", "eqtri", "e1 e2"),
    ] + ctx3(C3) + [
        ("lti", "xrltlen", "", f"|- ( ( {DZ} e. RR* /\\ R e. RR* ) -> "
         f"( {DZ} < R <-> ( {DZ} <_ R /\\ R =/= {DZ} ) ) )"),
        ("lt", "syl2anc", "cc cr lti"),
        ("ns", "nesym", "", f"|- ( R =/= {DZ} <-> -. {DZ} = R )"),
        ("an", "anbi2i", "ns", f"|- ( ( {DZ} <_ R /\\ R =/= {DZ} ) <-> "
         f"{DS} )"),
        ("lta", "bitrdi", "lt an"),
        ("ltb", "bicomd", "lta"),
        ("e3", "rabbidva", "ltb", f"|- ( {H3} -> {{ z e. X | {DS} }} = "
         f"{RL} )"),
        ("e4", "eqtrid", "e12 e3"),
    ] + blv("b", H3) + [
        ("qed", "eqtr4d", "e4 b"),
    ],
    hyps=[HT, HS], dv=DVZ,
)

DB = f"( {DZ} <_ R /\\ -. {DZ} < R )"
cbldifbl = thm(
    "cbldifbl", "Metric.closedBall__sdiff__ball",
    "Removing the open ball from a closed ball with the same center and "
    "radius leaves the sphere.",
    H3, f"( S \\ {BL} ) = T",
    S3 + blv("b", H3) + [
        ("e1", "difeq2d", "b", f"|- ( {H3} -> ( S \\ {BL} ) = "
         f"( S \\ {RL} ) )"),
        ("e2", "difeq1i", "2", f"|- ( S \\ {RL} ) = ( {CB} \\ {RL} )"),
        ("e3", "difrab", "", f"|- ( {CB} \\ {RL} ) = {{ z e. X | {DB} }}"),
        ("e23", "eqtri", "e2 e3"),
        ("e4", "eqtrdi", "e1 e23"),
    ] + ctx3(C3) + [
        ("tri", "xrletri3", "", f"|- ( ( {DZ} e. RR* /\\ R e. RR* ) -> "
         f"( {DZ} = R <-> ( {DZ} <_ R /\\ R <_ {DZ} ) ) )"),
        ("tr", "syl2anc", "cc cr tri"),
        ("nli", "xrlenlt", "", f"|- ( ( R e. RR* /\\ {DZ} e. RR* ) -> "
         f"( R <_ {DZ} <-> -. {DZ} < R ) )"),
        ("nl", "syl2anc", "cr cc nli"),
        ("an", "anbi2d", "nl", f"|- ( {C3} -> ( ( {DZ} <_ R /\\ "
         f"R <_ {DZ} ) <-> {DB} ) )"),
        ("eq", "bitrd", "tr an"),
        ("eqb", "bicomd", "eq"),
        ("e5", "rabbidva", "eqb"),
        ("e6", "eqtrd", "e4 e5"),
        ("qed", "eqtr4di", "e6 1"),
    ],
    hyps=[HT, HS], dv=DVZ,
)

HP = f"( {XM} /\\ P e. X /\\ R <_ 0 )"
CP = f"( {HP} /\\ z e. X )"
cbleqsph = thm(
    "cbleqsph", "Metric.closedBall__eq__sphere__of__nonpos",
    "A closed ball with a nonpositive radius equals the sphere with the "
    "same center and radius.",
    HP, "S = T",
    [
        ("d", "simpl1", "", f"|- ( {CP} -> {XM} )"),
        ("p", "simpl2", "", f"|- ( {CP} -> P e. X )"),
        ("l0", "simpl3", "", f"|- ( {CP} -> R <_ 0 )"),
        ("w", "simpr", "", f"|- ( {CP} -> z e. X )"),
        ("lx", "lerelxr", ""),
        ("bi", "brel", "lx", "|- ( R <_ 0 -> ( R e. RR* /\\ 0 e. RR* ) )"),
        ("rz", "syl", "l0 bi"),
        ("r", "simpld", "rz"),
        ("z", "simprd", "rz"),
        ("ci", "xmetcl", "", f"|- ( ( {XM} /\\ P e. X /\\ z e. X ) -> "
         f"{DZ} e. RR* )"),
        ("c", "syl3anc", "d p w ci"),
        ("gi", "xmetge0", "", f"|- ( ( {XM} /\\ P e. X /\\ z e. X ) -> "
         f"0 <_ {DZ} )"),
        ("g", "syl3anc", "d p w gi"),
        ("tri", "xrletr", "", f"|- ( ( R e. RR* /\\ 0 e. RR* /\\ "
         f"{DZ} e. RR* ) -> ( ( R <_ 0 /\\ 0 <_ {DZ} ) -> R <_ {DZ} ) )"),
        ("tr", "syl3anc", "r z c tri"),
        ("rd", "mp2and", "l0 g tr"),
        ("ba", "biantrud", "rd", f"|- ( {CP} -> ( {DZ} <_ R <-> "
         f"( {DZ} <_ R /\\ R <_ {DZ} ) ) )"),
        ("t3i", "xrletri3", "", f"|- ( ( {DZ} e. RR* /\\ R e. RR* ) -> "
         f"( {DZ} = R <-> ( {DZ} <_ R /\\ R <_ {DZ} ) ) )"),
        ("t3", "syl2anc", "c r t3i"),
        ("e", "bitr4d", "ba t3"),
        ("rb", "rabbidva", "e"),
        ("qed", "3eqtr4g", "rb 2 1"),
    ],
    hyps=[HT, HS], dv=DVZ,
)

sphcld = thm(
    "sphcld", "Metric.isClosed__sphere",
    "A sphere is closed.  Compare ~ blcld .",
    H3, "T e. ( Clsd ` J )",
    [
        ("ce", "eqid", "", f"|- {CB} = {CB}"),
        ("ci", "blcld", "1 ce", f"|- ( {H3} -> {CB} e. ( Clsd ` J ) )"),
        ("oi", "blopn", "1", f"|- ( {H3} -> {BL} e. J )"),
        ("ui", "eqid", "", "|- U. J = U. J"),
        ("cdo", "clddifopn", "ui", f"|- ( ( {CB} e. ( Clsd ` J ) /\\ "
         f"{BL} e. J ) -> ( {CB} \\ {BL} ) e. ( Clsd ` J ) )"),
        ("m", "syl2anc", "ci oi cdo"),
        ("e", "cbldifbl", "2 ce", f"|- ( {H3} -> ( {CB} \\ {BL} ) = T )"),
        ("qed", "eqeltrrd", "e m"),
    ],
    hyps=[HJ, ("2", f"|- T = {SP}")], dv=DVZ, module=PLEM,
)

sphcls = thm(
    "sphcls", "Metric.closure__sphere",
    "A sphere is its own closure.  Compare ~ cblcls .",
    H3, "( ( cls ` J ) ` T ) = T",
    [
        ("c", "sphcld", "1 2", f"|- ( {H3} -> T e. ( Clsd ` J ) )"),
        ("ki", "cldcls", "", "|- ( T e. ( Clsd ` J ) -> "
         "( ( cls ` J ) ` T ) = T )"),
        ("qed", "syl", "c ki"),
    ],
    hyps=[HJ, ("2", f"|- T = {SP}")], dv=DVZ, module=PLEM,
)

HR = f"( {XM} /\\ F : A --> X /\\ P e. X )"
CR = "( ( cls ` J ) ` ran F )"
REX = "E. y e. A ( P D ( F ` y ) ) < x"
DVR = ["$d w x y A $.", "$d w x y D $.", "$d w x y F $.", "$d w x y J $.",
       "$d w x y P $.", "$d w x y X $.", "$d w x y $."]
metelclsrn = thm(
    "metelclsrn", "Metric.mem__closure__range__iff",
    "A point is in the closure of the range of a function iff it has "
    "values of the function arbitrarily close to it.  Compare "
    "~ metelcls2 .",
    HR, f"( P e. {CR} <-> A. x e. RR+ {REX} )",
    [
        ("d", "simp1", "", f"|- ( {HR} -> {XM} )"),
        ("f", "simp2", "", f"|- ( {HR} -> F : A --> X )"),
        ("p", "simp3", "", f"|- ( {HR} -> P e. X )"),
        ("r", "frnd", "f"),
        ("mi", "metelcls2", "1", f"|- ( ( {XM} /\\ ran F C_ X /\\ P e. X )"
         f" -> ( P e. {CR} <-> A. x e. RR+ E. w e. ran F ( P D w ) < x ) )"),
        ("m", "syl3anc", "d r p mi"),
        ("o", "oveq2", "", "|- ( w = ( F ` y ) -> ( P D w ) = "
         "( P D ( F ` y ) ) )"),
        ("ob", "breq1d", "o", "|- ( w = ( F ` y ) -> ( ( P D w ) < x <-> "
         "( P D ( F ` y ) ) < x ) )"),
        ("rri", "rexrn", "ob", "|- ( F Fn A -> ( E. w e. ran F ( P D w ) "
         f"< x <-> {REX} ) )"),
        ("fn", "ffnd", "f"),
        ("rr", "syl", "fn rri"),
        ("ra", "ralbidv", "rr", f"|- ( {HR} -> ( A. x e. RR+ E. w e. ran F "
         f"( P D w ) < x <-> A. x e. RR+ {REX} ) )"),
        ("qed", "bitrd", "m ra"),
    ],
    hyps=[HJ], dv=DVR, module=PDEFS,
)


def densechain(h, cl, sx, ral, fin):
    """Returns steps turning ( cls = X ) into ( A. x e. X x e. cls )."""
    return [
        ("d", "simpl", "", f"|- ( {h} -> {XM} )"),
        ("ti", "mopntop", "1", f"|- ( {XM} -> J e. Top )"),
        ("t", "syl", "d ti"),
        ("uu", "mopnuni", "1", f"|- ( {XM} -> X = U. J )"),
        ("u", "syl", "d uu"),
        ("su", "sseqtrd", f"{sx} u"),
        ("ui", "eqid", "", "|- U. J = U. J"),
        ("c0", "clsss3", "ui", f"|- ( ( J e. Top /\\ {cl[1]} C_ U. J ) -> "
         f"{cl[0]} C_ U. J )"),
        ("c1", "syl2anc", "t su c0"),
        ("c", "sseqtrrd", "c1 u"),
        ("es", "eqss", "", f"|- ( {cl[0]} = X <-> ( {cl[0]} C_ X /\\ "
         f"X C_ {cl[0]} ) )"),
        ("ba", "biantrurd", "c", f"|- ( {h} -> ( X C_ {cl[0]} <-> "
         f"( {cl[0]} C_ X /\\ X C_ {cl[0]} ) ) )"),
        ("q1", "bitr4id", "es ba"),
        ("ds", "dfss3", "", f"|- ( X C_ {cl[0]} <-> A. x e. X "
         f"x e. {cl[0]} )"),
        ("q2", "bitrdi", "q1 ds"),
        ("qed", "bitrd", f"q2 {ral}", f"|- ( {h} -> ( {cl[0]} = X <-> "
         f"{fin} ) )"),
    ]


HF = f"( {XM} /\\ F : A --> X )"
CF = f"( {HF} /\\ x e. X )"
FIN = "A. x e. X A. r e. RR+ E. y e. A ( x D ( F ` y ) ) < r"
metdensrn = thm(
    "metdensrn", "Metric.denseRange__iff",
    "A function has a dense range iff every point has values of the "
    "function arbitrarily close to it.  Compare ~ metdens .",
    HF, f"( {CR} = X <-> {FIN} )",
    [
        ("f", "simpr", "", f"|- ( {HF} -> F : A --> X )"),
        ("r", "frnd", "f"),
        ("ed", "simpll", "", f"|- ( {CF} -> {XM} )"),
        ("ef", "simplr", "", f"|- ( {CF} -> F : A --> X )"),
        ("ex", "simpr", "", f"|- ( {CF} -> x e. X )"),
        ("ei", "metelclsrn", "1", f"|- ( ( {XM} /\\ F : A --> X /\\ "
         f"x e. X ) -> ( x e. {CR} <-> A. r e. RR+ E. y e. A "
         "( x D ( F ` y ) ) < r ) )"),
        ("e", "syl3anc", "ed ef ex ei"),
        ("ra", "ralbidva", "e"),
    ] + densechain(HF, (CR, "ran F"), "r", "ra", FIN),
    hyps=[HJ],
    dv=["$d r x y A $.", "$d r x y D $.", "$d r x y F $.",
        "$d r x y J $.", "$d r x y X $.", "$d r x y $."],
    module=PDEFS,
)

HD = f"( {XM} /\\ S C_ X )"
CD = f"( {HD} /\\ x e. X )"
CD2 = f"( {CD} /\\ r e. RR+ )"
CD3 = f"( {CD2} /\\ y e. S )"
XB = "( x ( ball ` D ) r )"
FIND = f"A. x e. X A. r e. RR+ ( {XB} i^i S ) =/= (/)"
metdens = thm(
    "metdens", "Metric.dense__iff",
    "A subset of a metric space is dense iff it meets every ball.  Compare "
    "~ metelcls2 .",
    HD, f"( {CLS} = X <-> {FIND} )",
    [
        ("sx", "simpr", "", f"|- ( {HD} -> S C_ X )"),
        ("dd", "simpl", "", f"|- ( {HD} -> {XM} )"),
        ("d3", "ad3antrrr", "dd", f"|- ( {CD3} -> {XM} )"),
        ("s3", "ad3antrrr", "sx", f"|- ( {CD3} -> S C_ X )"),
        ("x3", "simpllr", "", f"|- ( {CD3} -> x e. X )"),
        ("r3", "simplr", "", f"|- ( {CD3} -> r e. RR+ )"),
        ("rx3", "rpxrd", "r3"),
        ("y3", "simpr", "", f"|- ( {CD3} -> y e. S )"),
        ("yx3", "sseldd", "s3 y3"),
        ("e3i", "elbl2", "", f"|- ( ( ( {XM} /\\ r e. RR* ) /\\ ( x e. X "
         f"/\\ y e. X ) ) -> ( y e. {XB} <-> ( x D y ) < r ) )"),
        ("e3", "syl22anc", "d3 rx3 x3 yx3 e3i"),
        ("re", "rexbidva", "e3"),
        ("in", "inn0", "", f"|- ( ( S i^i {XB} ) =/= (/) <-> "
         f"E. y e. S y e. {XB} )"),
        ("ic", "incom", "", f"|- ( {XB} i^i S ) = ( S i^i {XB} )"),
        ("icn", "neeq1i", "ic", f"|- ( ( {XB} i^i S ) =/= (/) <-> "
         f"( S i^i {XB} ) =/= (/) )"),
        ("bi", "bitri", "icn in"),
        ("e2", "bitrid", "bi re"),
        ("rr", "ralbidva", "e2"),
        ("d1", "adantr", "dd", f"|- ( {CD} -> {XM} )"),
        ("s1", "adantr", "sx", f"|- ( {CD} -> S C_ X )"),
        ("x1", "simpr", "", f"|- ( {CD} -> x e. X )"),
        ("mi", "metelcls2", "1", f"|- ( ( {XM} /\\ S C_ X /\\ x e. X ) -> "
         f"( x e. {CLS} <-> A. r e. RR+ E. y e. S ( x D y ) < r ) )"),
        ("m", "syl3anc", "d1 s1 x1 mi"),
        ("e1", "bitr4d", "m rr"),
        ("ra", "ralbidva", "e1"),
    ] + densechain(HD, (CLS, "S"), "sx", "ra", FIND),
    hyps=[HJ],
    dv=["$d r x y D $.", "$d r x y J $.", "$d r x y S $.",
        "$d r x y X $.", "$d r x y $."],
    module=PDEFS,
)

ALL = [
    sphel, sphel2, sphcom, sphge0, sphne, spheq0, sphsscbl, sphssbl,
    sphbldisj, blunsph, sphunbl, cbldifsph, cbldifbl, cbleqsph, sphcld,
    sphcls, metelclsrn, metdensrn, metdens,
]
