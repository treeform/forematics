"""Distance from a point to a set in extended metric spaces, from Mathlib."""
AUTHOR = "opus"
HD = "Mathlib.Topology.MetricSpace.HausdorffDistance"
XM = "D e. ( *Met ` X )"
H3 = f"( {XM} /\\ S C_ X /\\ A e. X )"
FA = "( F ` A )"
FS = ("F = ( x e. X |->\n      "
      "inf ( ran ( y e. S |-> ( x D y ) ) , RR* , < ) )")
GT = ("G = ( x e. X |->\n      "
      "inf ( ran ( y e. T |-> ( x D y ) ) , RR* , < ) )")
MS = "( y e. S |-> ( A D y ) )"
MT = "( y e. T |-> ( A D y ) )"
DV = ["$d x y A $.  $d x y D $.  $d x y S $.  $d x y X $."]


def frx(ctx, d, s, a, f="f", fun="F", st="S"):
    """Steps proving ( ctx -> ( fun ` A ) e. RR* ) from d, s, a."""
    v = f"( {fun} ` A )"
    return [
        ("mf", "metdsf", f),
        ("f2", "syl2anc", f"{d} {s} mf"),
        ("fv", "ffvelcdmd", f"f2 {a}"),
        ("ex", "eliccxr", "", f"|- ( {v} e. ( 0 [,] +oo ) -> {v} e. RR* )"),
        ("fr", "syl", "fv ex"),
    ]


def h3(ctx=H3, d="simp1", s="simp2", a="simp3"):
    return [
        ("d", d, "", f"|- ( {ctx} -> {XM} )"),
        ("s", s, "", f"|- ( {ctx} -> S C_ X )"),
        ("a", a, "", f"|- ( {ctx} -> A e. X )"),
    ]


metdsge0 = dict(
    label="metdsge0", lean="Metric.infDist__nonneg", module=HD,
    text="The distance from a point to a set is nonnegative.  A form of "
    "~ metdsf for a single point.",
    hyps=[("f", f"|- {FS}")],
    dvlines=DV,
    concl=f"|- ( {H3} -> 0 <_ {FA} )",
    steps=h3() + [
        ("mf", "metdsf", "f"),
        ("f2", "syl2anc", "d s mf"),
        ("fv", "ffvelcdmd", "f2 a"),
        ("el", "elxrge0", "", f"|- ( {FA} e. ( 0 [,] +oo ) <-> "
         f"( {FA} e. RR* /\\ 0 <_ {FA} ) )"),
        ("e2", "sylib", "fv el"),
        ("qed", "simprd", "e2"),
    ],
)

INFA = f"inf ( ran {MS} , RR* , < )"

metdsemp = dict(
    label="metdsemp", lean="Metric.infEDist__empty", module=HD,
    text="The distance from a point to the empty set is plus infinity.",
    hyps=[("f", f"|- {FS}")],
    dvlines=DV,
    concl=f"|- ( ( S = (/) /\\ A e. X ) -> {FA} = +oo )",
    steps=[
        ("v", "metdsval", "f", f"|- ( A e. X -> {FA} = {INFA} )"),
        ("m1", "mpteq1", "", f"|- ( S = (/) -> {MS} = "
         "( y e. (/) |-> ( A D y ) ) )"),
        ("m0", "mpt0", "", "|- ( y e. (/) |-> ( A D y ) ) = (/)"),
        ("m2", "eqtrdi", "m1 m0"),
        ("r1", "rneqd", "m2"),
        ("r0", "rn0", ""),
        ("r2", "eqtrdi", "r1 r0"),
        ("i1", "infeq1d", "r2", f"|- ( S = (/) -> {INFA} = "
         "inf ( (/) , RR* , < ) )"),
        ("i0", "xrinf0", ""),
        ("i2", "eqtrdi", "i1 i0"),
        ("qed", "sylan9eqr", "v i2"),
    ],
)

SN = "( XM /\\ A e. X /\\ B e. X )".replace("XM", XM)
MB = "( y e. { B } |-> ( A D y ) )"

metdssn = dict(
    label="metdssn", lean="Metric.infEDist__singleton", module=HD,
    text="The distance from a point to a singleton is the distance to its "
    "element.",
    hyps=[("f", "|- F = ( x e. X |->\n      inf ( ran ( y e. { B } |-> "
           "( x D y ) ) , RR* , < ) )")],
    dvlines=["$d x y A $.  $d x y B $.  $d x y D $.  $d x y X $."],
    concl=f"|- ( {SN} -> {FA} = ( A D B ) )",
    steps=[
        ("a", "simp2", "", f"|- ( {SN} -> A e. X )"),
        ("b", "simp3", "", f"|- ( {SN} -> B e. X )"),
        ("v", "metdsval", "f", f"|- ( A e. X -> {FA} = "
         f"inf ( ran {MB} , RR* , < ) )"),
        ("v2", "syl", "a v"),
        ("o", "oveq2", "", "|- ( y = B -> ( A D y ) = ( A D B ) )"),
        ("o2", "adantl", "o", f"|- ( ( {SN} /\\ y = B ) -> "
         "( A D y ) = ( A D B ) )"),
        ("ov", "ovex", "", "|- ( A D B ) e. _V"),
        ("ov2", "a1i", "ov", f"|- ( {SN} -> ( A D B ) e. _V )"),
        ("fs", "fmptsnd", "o2 b ov2"),
        ("rs", "rneqd", "fs"),
        ("rg", "rnsnopg", "", "|- ( B e. X -> "
         "ran { <. B , ( A D B ) >. } = { ( A D B ) } )"),
        ("rg2", "syl", "b rg"),
        ("re", "eqtr3d", "rs rg2"),
        ("ie", "infeq1d", "re", f"|- ( {SN} -> inf ( ran {MB} , RR* , < ) "
         "= inf ( { ( A D B ) } , RR* , < ) )"),
        ("so", "xrltso", ""),
        ("cl", "xmetcl", "", f"|- ( {SN} -> ( A D B ) e. RR* )"),
        ("isn", "infsn", "", "|- ( ( < Or RR* /\\ ( A D B ) e. RR* ) -> "
         "inf ( { ( A D B ) } , RR* , < ) = ( A D B ) )"),
        ("i2", "sylancr", "so cl isn"),
        ("e1", "eqtrd", "v2 ie"),
        ("qed", "eqtrd", "e1 i2"),
    ],
)

P4 = f"( ( {XM} /\\ S C_ T /\\ T C_ X ) /\\ A e. X )"
Q4 = f"( {P4} /\\ y e. T )"

metdsss = dict(
    label="metdsss", lean="Metric.infEDist__anti", module=HD,
    text="The distance from a point to a set is antitone in the set: the "
    "distance to a larger set is smaller.",
    hyps=[("f", f"|- {FS}"), ("g", f"|- {GT}")],
    dvlines=["$d x y A $.  $d x y D $.  $d x y S $.  $d x y T $.  "
             "$d x y X $."],
    concl=f"|- ( {P4} -> ( G ` A ) <_ {FA} )",
    steps=[
        ("a", "simpr", "", f"|- ( {P4} -> A e. X )"),
        ("vf", "metdsval", "f", f"|- ( A e. X -> {FA} = {INFA} )"),
        ("vg", "metdsval", "g", f"|- ( A e. X -> ( G ` A ) = "
         f"inf ( ran {MT} , RR* , < ) )"),
        ("vf2", "syl", "a vf"),
        ("vg2", "syl", "a vg"),
        ("st", "simpl2", "", f"|- ( {P4} -> S C_ T )"),
        ("ms", "mptss", "", f"|- ( S C_ T -> {MS} C_ {MT} )"),
        ("ms2", "syl", "st ms"),
        ("rs", "rnss", "", f"|- ( {MS} C_ {MT} -> ran {MS} C_ ran {MT} )"),
        ("rs2", "syl", "ms2 rs"),
        ("dq", "simpll1", "", f"|- ( {Q4} -> {XM} )"),
        ("tq", "simpll3", "", f"|- ( {Q4} -> T C_ X )"),
        ("aq", "simplr", "", f"|- ( {Q4} -> A e. X )"),
        ("yq", "simpr", "", f"|- ( {Q4} -> y e. T )"),
        ("yx", "sseldd", "tq yq"),
        ("cl", "xmetcl", "", f"|- ( ( {XM} /\\ A e. X /\\ y e. X ) -> "
         "( A D y ) e. RR* )"),
        ("c2", "syl3anc", "dq aq yx cl"),
        ("ra", "ralrimiva", "c2"),
        ("eid", "eqid", "", f"|- {MT} = {MT}"),
        ("rm", "rnmptss", "eid", f"|- ( A. y e. T ( A D y ) e. RR* -> "
         f"ran {MT} C_ RR* )"),
        ("rm2", "syl", "ra rm"),
        ("ix", "infxrss", "", f"|- ( ( ran {MS} C_ ran {MT} /\\ "
         f"ran {MT} C_ RR* ) -> inf ( ran {MT} , RR* , < ) <_ {INFA} )"),
        ("i2", "syl2anc", "rs2 rm2 ix"),
        ("qed", "3brtr4d", "i2 vg2 vf2"),
    ],
)

P5 = f"( {H3} /\\ R e. RR* )"
Q5 = f"( {P5} /\\ y e. S )"
BL = "( A ( ball ` D ) R )"

metdslt = dict(
    label="metdslt", lean="Metric.infEDist__lt__iff", module=HD,
    text="The distance from a point to a set is less than ` R ` iff some "
    "point of the set is at distance less than ` R ` .  Compare ~ metdsge .",
    hyps=[("f", f"|- {FS}")],
    dvlines=["$d x y A $.  $d x y D $.  $d x y R $.  $d x y S $.  "
             "$d x y X $."],
    concl=f"|- ( {P5} -> ( {FA} < R <-> E. y e. S ( A D y ) < R ) )",
    steps=h3(P5, "simpl1", "simpl2", "simpl3") + frx(P5, "d", "s", "a") + [
        ("r", "simpr", "", f"|- ( {P5} -> R e. RR* )"),
        ("ge", "metdsge", "f", f"|- ( {P5} -> ( R <_ {FA} <-> "
         f"( S i^i {BL} ) = (/) ) )"),
        ("ng", "notbid", "ge"),
        ("lt", "xrltnle", "", f"|- ( ( {FA} e. RR* /\\ R e. RR* ) -> "
         f"( {FA} < R <-> -. R <_ {FA} ) )"),
        ("lt2", "syl2anc", "fr r lt"),
        ("b1", "bitrd", "lt2 ng"),
        ("dn", "df-ne", "", f"|- ( ( S i^i {BL} ) =/= (/) <-> "
         f"-. ( S i^i {BL} ) = (/) )"),
        ("b2", "bitr4di", "b1 dn"),
        ("in", "inn0", "", f"|- ( ( S i^i {BL} ) =/= (/) <-> "
         f"E. y e. S y e. {BL} )"),
        ("b3", "bitrdi", "b2 in"),
        ("dq", "simpll1", "", f"|- ( {Q5} -> {XM} )"),
        ("sq", "simpll2", "", f"|- ( {Q5} -> S C_ X )"),
        ("aq", "simpll3", "", f"|- ( {Q5} -> A e. X )"),
        ("rq", "simplr", "", f"|- ( {Q5} -> R e. RR* )"),
        ("yq", "simpr", "", f"|- ( {Q5} -> y e. S )"),
        ("yx", "sseldd", "sq yq"),
        ("eb", "elbl2", "", f"|- ( ( ( {XM} /\\ R e. RR* ) /\\ "
         f"( A e. X /\\ y e. X ) ) -> ( y e. {BL} <-> ( A D y ) < R ) )"),
        ("e2", "syl22anc", "dq rq aq yx eb"),
        ("rb", "rexbidva", "e2"),
        ("qed", "bitrd", "b3 rb"),
    ],
)

P6 = f"( {XM} /\\ S e. ( Clsd ` J ) /\\ A e. X )"
CLS = "( ( cls ` J ) ` S )"

metdscld = dict(
    label="metdscld", lean="Metric.mem__iff__infEDist__zero__of__closed",
    module=HD,
    text="A point is in a closed set iff its distance to the set is zero.  "
    "Compare ~ metdseq0 .",
    hyps=[("f", f"|- {FS}"), ("j", "|- J = ( MetOpen ` D )")],
    dvlines=["$d x y A $.  $d x y D $.  $d x y J $.  $d x y S $.  "
             "$d x y X $."],
    concl=f"|- ( {P6} -> ( A e. S <-> {FA} = 0 ) )",
    steps=[
        ("d", "simp1", "", f"|- ( {P6} -> {XM} )"),
        ("c", "simp2", "", f"|- ( {P6} -> S e. ( Clsd ` J ) )"),
        ("a", "simp3", "", f"|- ( {P6} -> A e. X )"),
        ("un", "mopnuni", "j", f"|- ( {XM} -> X = U. J )"),
        ("u2", "syl", "d un"),
        ("eu", "eqid", "", "|- U. J = U. J"),
        ("cs", "cldss", "eu", "|- ( S e. ( Clsd ` J ) -> S C_ U. J )"),
        ("cs2", "syl", "c cs"),
        ("sx", "sseqtrrd", "cs2 u2"),
        ("e0", "metdseq0", "f j", f"|- ( {H3} -> ( {FA} = 0 <-> "
         f"A e. {CLS} ) )"),
        ("e1", "syl3anc", "d sx a e0"),
        ("cc", "cldcls", "", f"|- ( S e. ( Clsd ` J ) -> {CLS} = S )"),
        ("cc2", "syl", "c cc"),
        ("el", "eleq2d", "cc2", f"|- ( {P6} -> ( A e. {CLS} <-> "
         "A e. S ) )"),
        ("b", "bitrd", "e1 el"),
        ("qed", "bicomd", "b"),
    ],
)

metdsgt0 = dict(
    label="metdsgt0", lean="Metric.infEDist__pos__iff__notMem__closure",
    module=HD,
    text="The distance from a point to a set is positive iff the point is "
    "not in the closure of the set.",
    hyps=[("f", f"|- {FS}"), ("j", "|- J = ( MetOpen ` D )")],
    dvlines=["$d x y A $.  $d x y D $.  $d x y J $.  $d x y S $.  "
             "$d x y X $."],
    concl=f"|- ( {H3} -> ( 0 < {FA} <-> -. A e. {CLS} ) )",
    steps=h3() + frx(H3, "d", "s", "a") + [
        ("g0", "metdsge0", "f", f"|- ( {H3} -> 0 <_ {FA} )"),
        ("z", "0xr", ""),
        ("z2", "a1i", "z", f"|- ( {H3} -> 0 e. RR* )"),
        ("le", "xrleltne", "", f"|- ( ( 0 e. RR* /\\ {FA} e. RR* /\\ "
         f"0 <_ {FA} ) -> ( 0 < {FA} <-> {FA} =/= 0 ) )"),
        ("l2", "syl3anc", "z2 fr g0 le"),
        ("e0", "metdseq0", "f j", f"|- ( {H3} -> ( {FA} = 0 <-> "
         f"A e. {CLS} ) )"),
        ("ne", "necon3abid", "e0"),
        ("qed", "bitrd", "l2 ne"),
    ],
)

BF = f"( A ( ball ` D ) {FA} )"

metdsbldisj = dict(
    label="metdsbldisj", lean="Metric.disjoint__ball__infDist", module=HD,
    text="The ball around a point whose radius is the distance to a set is "
    "disjoint from the set.  Stated for the extended distance.",
    hyps=[("f", f"|- {FS}")],
    dvlines=DV,
    concl=f"|- ( {H3} -> ( {BF} i^i S ) = (/) )",
    steps=h3() + frx(H3, "d", "s", "a") + [
        ("le", "xrleidd", "fr"),
        ("ge", "metdsge", "f", f"|- ( ( {H3} /\\ {FA} e. RR* ) -> "
         f"( {FA} <_ {FA} <-> ( S i^i {BF} ) = (/) ) )"),
        ("ge2", "mpdan", "fr ge"),
        ("m", "mpbid", "le ge2"),
        ("ic", "incom", "", f"|- ( S i^i {BF} ) = ( {BF} i^i S )"),
        ("qed", "eqtr3id", "ic m"),
    ],
)

Q9 = f"( {H3} /\\ B e. S )"

metdsltnel = dict(
    label="metdsltnel", lean="Metric.notMem__of__dist__lt__infDist", module=HD,
    text="A point whose distance from ` A ` is less than the distance from "
    "` A ` to a set is not in the set.  Stated for the extended distance.",
    hyps=[("f", f"|- {FS}")],
    dvlines=["$d x y A $.  $d x y B $.  $d x y D $.  $d x y S $.  "
             "$d x y X $."],
    concl=f"|- ( {H3} -> ( ( A D B ) < {FA} -> -. B e. S ) )",
    steps=h3() + frx(H3, "d", "s", "a") + [
        ("dq", "simpl1", "", f"|- ( {Q9} -> {XM} )"),
        ("sq", "simpl2", "", f"|- ( {Q9} -> S C_ X )"),
        ("aq", "simpl3", "", f"|- ( {Q9} -> A e. X )"),
        ("bq", "simpr", "", f"|- ( {Q9} -> B e. S )"),
        ("bx", "sseldd", "sq bq"),
        ("ml", "metdsle", "f", f"|- ( ( ( {XM} /\\ S C_ X ) /\\ "
         f"( B e. S /\\ A e. X ) ) -> {FA} <_ ( B D A ) )"),
        ("m2", "syl22anc", "dq sq bq aq ml"),
        ("sy", "xmetsym", "", f"|- ( ( {XM} /\\ B e. X /\\ A e. X ) -> "
         "( B D A ) = ( A D B ) )"),
        ("s2", "syl3anc", "dq bx aq sy"),
        ("m3", "breqtrd", "m2 s2"),
        ("frq", "adantr", "fr", f"|- ( {Q9} -> {FA} e. RR* )"),
        ("cl", "xmetcl", "", f"|- ( ( {XM} /\\ A e. X /\\ B e. X ) -> "
         "( A D B ) e. RR* )"),
        ("c2", "syl3anc", "dq aq bx cl"),
        ("xl", "xrlenlt", "", f"|- ( ( {FA} e. RR* /\\ ( A D B ) e. RR* ) "
         f"-> ( {FA} <_ ( A D B ) <-> -. ( A D B ) < {FA} ) )"),
        ("x2", "syl2anc", "frq c2 xl"),
        ("m4", "mpbid", "m3 x2"),
        ("m5", "ex", "m4"),
        ("qed", "con2d", "m5"),
    ],
)

P10 = f"( ( {H3} /\\ R e. RR* ) /\\ R < {FA} )"
Q10 = f"( {P10} /\\ z e. T )"
CB = "{ z e. X | ( A D z ) <_ R }"

metdscbldisj = dict(
    label="metdscbldisj",
    lean="Metric.disjoint__closedEBall__of__lt__infEDist",
    module=HD,
    text="A closed ball around a point whose radius is less than the "
    "distance from the point to a set is disjoint from the set.",
    hyps=[("f", f"|- {FS}"), ("t", f"|- T = {CB}")],
    dvlines=["$d x y A $.  $d x y D $.  $d x y S $.  $d x y X $.",
             "$d x y z $.  $d z A $.  $d z D $.  $d z F $.  $d z R $.",
             "$d z S $.  $d z T $.  $d z X $."],
    concl=f"|- ( {P10} -> ( T i^i S ) = (/) )",
    steps=h3() + frx(H3, "d", "s", "a") + [
        ("hq", "simplll", "", f"|- ( {Q10} -> {H3} )"),
        ("dq", "syl", "hq d"),
        ("aq", "syl", "hq a"),
        ("frq", "syl", "hq fr"),
        ("rq", "simpllr", "", f"|- ( {Q10} -> R e. RR* )"),
        ("lq", "simplr", "", f"|- ( {Q10} -> R < {FA} )"),
        ("zq", "simpr", "", f"|- ( {Q10} -> z e. T )"),
        ("te", "eleq2i", "t", f"|- ( z e. T <-> z e. {CB} )"),
        ("rb", "rabid", "", f"|- ( z e. {CB} <-> "
         "( z e. X /\\ ( A D z ) <_ R ) )"),
        ("tb", "bitri", "te rb"),
        ("z2", "sylib", "zq tb"),
        ("zx", "simpld", "z2"),
        ("zl", "simprd", "z2"),
        ("cl", "xmetcl", "", f"|- ( ( {XM} /\\ A e. X /\\ z e. X ) -> "
         "( A D z ) e. RR* )"),
        ("c2", "syl3anc", "dq aq zx cl"),
        ("lt", "xrlelttrd", "c2 rq frq zl lq"),
        ("nl", "metdsltnel", "f", f"|- ( {H3} -> ( ( A D z ) < {FA} -> "
         "-. z e. S ) )"),
        ("n2", "syl", "hq nl"),
        ("n3", "mpd", "lt n2"),
        ("ra", "ralrimiva", "n3"),
        ("dj", "disj", "", "|- ( ( T i^i S ) = (/) <-> "
         "A. z e. T -. z e. S )"),
        ("qed", "sylibr", "ra dj"),
    ],
)

M11 = "D e. ( Met ` X )"
P11 = f"( {M11} /\\ S C_ X /\\ A e. X )"
Q11 = f"( {P11} /\\ S =/= (/) )"

metdspnf = dict(
    label="metdspnf", lean="Metric.infEDist__eq__top__iff", module=HD,
    text="In a metric space, the distance from a point to a set is plus "
    "infinity iff the set is empty.",
    hyps=[("f", f"|- {FS}")],
    dvlines=DV,
    concl=f"|- ( {P11} -> ( {FA} = +oo <-> S = (/) ) )",
    steps=[
        ("m", "simpl1", "", f"|- ( {Q11} -> {M11} )"),
        ("s", "simpl2", "", f"|- ( {Q11} -> S C_ X )"),
        ("n", "simpr", "", f"|- ( {Q11} -> S =/= (/) )"),
        ("a", "simpl3", "", f"|- ( {Q11} -> A e. X )"),
        ("re", "metdsre", "f"),
        ("r2", "syl3anc", "m s n re"),
        ("fv", "ffvelcdmd", "r2 a"),
        ("pn", "renepnfd", "fv"),
        ("e", "ex", "pn"),
        ("n4", "necon4d", "e"),
        ("em", "metdsemp", "f", f"|- ( ( S = (/) /\\ A e. X ) -> "
         f"{FA} = +oo )"),
        ("ec", "expcom", "em"),
        ("a0", "simp3", "", f"|- ( {P11} -> A e. X )"),
        ("e2", "syl", "a0 ec"),
        ("qed", "impbid", "n4 e2"),
    ],
)

GC = ("G = ( x e. X |->\n      inf ( ran ( y e. ( X \\ S ) |-> "
      "( x D y ) ) , RR* , < ) )")
BG = "( A ( ball ` D ) ( G ` A ) )"

metdsblss = dict(
    label="metdsblss", lean="Metric.ball__infDist__compl__subset", module=HD,
    text="The ball around a point whose radius is the distance to the "
    "complement of a set is a subset of the set.  Stated for the extended "
    "distance.",
    hyps=[("g", f"|- {GC}")],
    dvlines=DV,
    concl=f"|- ( {H3} -> {BG} C_ S )",
    steps=h3() + [
        ("ds", "difss", "", "|- ( X \\ S ) C_ X"),
        ("ds2", "a1i", "ds", f"|- ( {H3} -> ( X \\ S ) C_ X )"),
        ("mf", "metdsf", "g"),
        ("f2", "syl2anc", "d ds2 mf"),
        ("fv", "ffvelcdmd", "f2 a"),
        ("ex", "eliccxr", "", "|- ( ( G ` A ) e. ( 0 [,] +oo ) -> "
         "( G ` A ) e. RR* )"),
        ("gr", "syl", "fv ex"),
        ("mb", "metdsbldisj", "g", f"|- ( ( {XM} /\\ ( X \\ S ) C_ X /\\ "
         f"A e. X ) -> ( {BG} i^i ( X \\ S ) ) = (/) )"),
        ("bd", "syl3anc", "d ds2 a mb"),
        ("bm", "blssm", "", f"|- ( ( {XM} /\\ A e. X /\\ ( G ` A ) e. RR* )"
         f" -> {BG} C_ X )"),
        ("bs", "syl3anc", "d a gr bm"),
        ("rd", "reldisj", "", f"|- ( {BG} C_ X -> ( ( {BG} i^i "
         f"( X \\ S ) ) = (/) <-> {BG} C_ ( X \\ ( X \\ S ) ) ) )"),
        ("rd2", "syl", "bs rd"),
        ("m", "mpbid", "bd rd2"),
        ("d4", "dfss4", "", "|- ( S C_ X <-> ( X \\ ( X \\ S ) ) = S )"),
        ("d42", "sylib", "s d4"),
        ("qed", "sseqtrd", "m d42"),
    ],
)

ALL = [metdsge0, metdsemp, metdssn, metdsss, metdslt, metdscld, metdsgt0,
       metdsbldisj, metdsltnel, metdscbldisj, metdspnf, metdsblss]
