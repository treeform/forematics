"""Open and closed balls in extended metric spaces, from Mathlib."""
AUTHOR = "opus"
PDEFS = "Mathlib.Topology.MetricSpace.Pseudo.Defs"
MDEFS = "Mathlib.Topology.MetricSpace.Defs"
XM = "D e. ( *Met ` X )"
H3 = f"( {XM} /\\ P e. X /\\ R e. RR* )"
H2 = f"( {XM} /\\ P e. X )"
BL = "( P ( ball ` D ) R )"
CB = "{ z e. X | ( P D z ) <_ R }"
HS = ("1", f"|- S = {CB}")
DVZ = ["$d z D $.", "$d z P $.", "$d z R $.", "$d z X $."]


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


S3 = [
    ("d", "simp1", "", f"|- ( {H3} -> {XM} )"),
    ("p", "simp2", "", f"|- ( {H3} -> P e. X )"),
    ("r", "simp3", "", f"|- ( {H3} -> R e. RR* )"),
    ("z", "0xr", ""),
    ("za", "a1i", "z", f"|- ( {H3} -> 0 e. RR* )"),
]

bleq0 = thm(
    "bleq0", "ball__eq__empty",
    "A ball is empty iff its radius is at most zero.  Compare ~ xbln0 .",
    H3, f"( {BL} = (/) <-> R <_ 0 )",
    S3 + [
        ("n", "xbln0", "", f"|- ( {H3} -> ( {BL} =/= (/) <-> 0 < R ) )"),
        ("nn", "notbid", "n"),
        ("e", "nne", "", f"|- ( -. {BL} =/= (/) <-> {BL} = (/) )"),
        ("f", "bitr3id", "e nn"),
        ("li", "xrlenlt", "", "|- ( ( R e. RR* /\\ 0 e. RR* ) -> "
         "( R <_ 0 <-> -. 0 < R ) )"),
        ("l", "syl2anc", "r za li"),
        ("qed", "bitr4d", "f l"),
    ],
)

B0 = "( P ( ball ` D ) 0 )"
bl0 = thm(
    "bl0", "ball__zero",
    "A ball of radius zero is empty.  Compare ~ bleq0 .",
    H2, f"{B0} = (/)",
    [
        ("d", "simpl", "", f"|- ( {H2} -> {XM} )"),
        ("p", "simpr", "", f"|- ( {H2} -> P e. X )"),
        ("z", "0xr", ""),
        ("za", "a1i", "z", f"|- ( {H2} -> 0 e. RR* )"),
        ("ei", "bleq0", "", f"|- ( ( {XM} /\\ P e. X /\\ 0 e. RR* ) -> "
         f"( {B0} = (/) <-> 0 <_ 0 ) )"),
        ("e", "syl3anc", "d p za ei"),
        ("l", "0le0", ""),
        ("qed", "mpbiri", "l e"),
    ],
)

HA = f"( {XM} /\\ P e. X /\\ Q e. X )"
HD = f"( {HA} /\\ ( R e. RR* /\\ S e. RR* /\\ ( {BL} i^i " \
    "( Q ( ball ` D ) S ) ) =/= (/) ) )"
LE = "( R +e S ) <_ ( P D Q )"
IN = f"( {BL} i^i ( Q ( ball ` D ) S ) )"
blinn0 = thm(
    "blinn0", "dist__lt__add__of__nonempty__ball__inter__ball",
    "If two balls intersect, the distance between their centers is less "
    "than the sum of their radii.  Compare ~ bldisj .",
    HD, "( P D Q ) < ( R +e S )",
    [
        ("a", "simpl", "", f"|- ( {HD} -> {HA} )"),
        ("r", "simpr1", "", f"|- ( {HD} -> R e. RR* )"),
        ("s", "simpr2", "", f"|- ( {HD} -> S e. RR* )"),
        ("n", "simpr3", "", f"|- ( {HD} -> {IN} =/= (/) )"),
        ("a1", "adantr", "a", f"|- ( ( {HD} /\\ {LE} ) -> {HA} )"),
        ("r1", "adantr", "r", f"|- ( ( {HD} /\\ {LE} ) -> R e. RR* )"),
        ("s1", "adantr", "s", f"|- ( ( {HD} /\\ {LE} ) -> S e. RR* )"),
        ("l1", "simpr", "", f"|- ( ( {HD} /\\ {LE} ) -> {LE} )"),
        ("ji", "bldisj", "", f"|- ( ( {HA} /\\ ( R e. RR* /\\ S e. RR* /\\ "
         f"{LE} ) ) -> {IN} = (/) )"),
        ("j", "syl13anc", "a1 r1 s1 l1 ji"),
        ("je", "ex", "j"),
        ("jn", "necon3ad", "je"),
        ("nl", "mpd", "n jn"),
        ("ci", "xmetcl", "", f"|- ( {HA} -> ( P D Q ) e. RR* )"),
        ("c", "syl", "a ci"),
        ("rs", "xaddcld", "r s"),
        ("ti", "xrltnle", "", "|- ( ( ( P D Q ) e. RR* /\\ "
         "( R +e S ) e. RR* ) -> ( ( P D Q ) < ( R +e S ) <-> -. "
         f"{LE} ) )"),
        ("t", "syl2anc", "c rs ti"),
        ("qed", "mpbird", "nl t"),
    ],
    module=PDEFS,
)


def cblel_inst(name, a):
    """Returns a step applying cblel to a point."""
    return (name, "cblel", "1", f"|- ( {a} e. S <-> ( {a} e. X /\\ "
            f"( P D {a} ) <_ R ) )")


cblel = dict(
    label="cblel", lean="mem__closedBall'", module=PDEFS,
    text="Membership in a closed ball, written as the set of points whose "
    "distance from the center is at most the radius.  Compare ~ elbl .",
    hyps=[HS], concl="|- ( A e. S <-> ( A e. X /\\ ( P D A ) <_ R ) )",
    steps=[
        ("o", "oveq2", "", "|- ( z = A -> ( P D z ) = ( P D A ) )"),
        ("b", "breq1d", "o", "|- ( z = A -> ( ( P D z ) <_ R <-> "
         "( P D A ) <_ R ) )"),
        ("qed", "elrab2", "b 1"),
    ],
    dvlines=DVZ + ["$d z A $."],
)

HC = f"( {XM} /\\ P e. X /\\ A e. X )"
cblel2 = thm(
    "cblel2", "mem__closedBall",
    "Membership in a closed ball, with the distance written from the point "
    "to the center.  Compare ~ elbl3 .",
    HC, "( A e. S <-> ( A D P ) <_ R )",
    [
        cblel_inst("c", "A"),
        ("ca", "a1i", "c", f"|- ( {HC} -> ( A e. S <-> ( A e. X /\\ "
         "( P D A ) <_ R ) ) )"),
        ("a", "simp3", "", f"|- ( {HC} -> A e. X )"),
        ("b", "biantrurd", "a", f"|- ( {HC} -> ( ( P D A ) <_ R <-> "
         "( A e. X /\\ ( P D A ) <_ R ) ) )"),
        ("e", "bitr4d", "ca b"),
        ("y", "xmetsym", "", f"|- ( {HC} -> ( P D A ) = ( A D P ) )"),
        ("yb", "breq1d", "y", f"|- ( {HC} -> ( ( P D A ) <_ R <-> "
         "( A D P ) <_ R ) )"),
        ("qed", "bitrd", "e yb"),
    ],
    hyps=[HS], dv=DVZ + ["$d z A $."],
)

HN = f"( {XM} /\\ P e. X /\\ 0 <_ R )"
cblcntr = thm(
    "cblcntr", "mem__closedBall__self",
    "The center of a closed ball with nonnegative radius belongs to it.  "
    "Compare ~ xblcntr .",
    HN, "P e. S",
    [
        ("d", "simp1", "", f"|- ( {HN} -> {XM} )"),
        ("p", "simp2", "", f"|- ( {HN} -> P e. X )"),
        ("l", "simp3", "", f"|- ( {HN} -> 0 <_ R )"),
        ("zi", "xmet0", "", f"|- ( {H2} -> ( P D P ) = 0 )"),
        ("z", "syl2anc", "d p zi"),
        ("le", "eqbrtrd", "z l"),
        cblel_inst("c", "P"),
        ("ca", "a1i", "c", f"|- ( {HN} -> ( P e. S <-> ( P e. X /\\ "
         "( P D P ) <_ R ) ) )"),
        ("qed", "mpbir2and", "p le ca"),
    ],
    hyps=[HS], dv=DVZ,
)

C1 = f"( {H3} /\\ z e. X )"
C2 = f"( {H3} /\\ 0 <_ R )"
cbln0 = thm(
    "cbln0", "nonempty__closedBall",
    "A closed ball is nonempty iff its radius is nonnegative.  Compare "
    "~ xbln0 .",
    H3, "( S =/= (/) <-> 0 <_ R )",
    [
        ("n1", "neeq1i", "1", f"|- ( S =/= (/) <-> {CB} =/= (/) )"),
        ("n2", "rabn0", "", f"|- ( {CB} =/= (/) <-> "
         "E. z e. X ( P D z ) <_ R )"),
        ("n", "bitri", "n1 n2"),
        ("d", "simpl1", "", f"|- ( {C1} -> {XM} )"),
        ("p", "simpl2", "", f"|- ( {C1} -> P e. X )"),
        ("r", "simpl3", "", f"|- ( {C1} -> R e. RR* )"),
        ("w", "simpr", "", f"|- ( {C1} -> z e. X )"),
        ("gi", "xmetge0", "", f"|- ( ( {XM} /\\ P e. X /\\ z e. X ) -> "
         "0 <_ ( P D z ) )"),
        ("g", "syl3anc", "d p w gi"),
        ("ci", "xmetcl", "", f"|- ( ( {XM} /\\ P e. X /\\ z e. X ) -> "
         "( P D z ) e. RR* )"),
        ("c", "syl3anc", "d p w ci"),
        ("z", "0xr", ""),
        ("za", "a1i", "z", f"|- ( {C1} -> 0 e. RR* )"),
        ("ti", "xrletr", "", "|- ( ( 0 e. RR* /\\ ( P D z ) e. RR* /\\ "
         "R e. RR* ) -> ( ( 0 <_ ( P D z ) /\\ ( P D z ) <_ R ) -> "
         "0 <_ R ) )"),
        ("t", "syl3anc", "za c r ti"),
        ("u", "mpand", "g t"),
        ("v", "rexlimdva", "u"),
        ("fw", "biimtrid", "n v"),
        ("d2", "simpl1", "", f"|- ( {C2} -> {XM} )"),
        ("p2", "simpl2", "", f"|- ( {C2} -> P e. X )"),
        ("l2", "simpr", "", f"|- ( {C2} -> 0 <_ R )"),
        ("mi", "cblcntr", "1", f"|- ( ( {XM} /\\ P e. X /\\ 0 <_ R ) -> "
         "P e. S )"),
        ("m", "syl3anc", "d2 p2 l2 mi"),
        ("m0", "ne0d", "m"),
        ("bw", "ex", "m0"),
        ("qed", "impbid", "fw bw"),
    ],
    hyps=[HS], dv=DVZ,
)

cbleq0 = thm(
    "cbleq0", "closedBall__eq__empty",
    "A closed ball is empty iff its radius is negative.  Compare "
    "~ cbln0 .",
    H3, "( S = (/) <-> R < 0 )",
    S3 + [
        ("n", "cbln0", "1", f"|- ( {H3} -> ( S =/= (/) <-> 0 <_ R ) )"),
        ("nn", "notbid", "n"),
        ("e", "nne", "", "|- ( -. S =/= (/) <-> S = (/) )"),
        ("f", "bitr3id", "e nn"),
        ("li", "xrltnle", "", "|- ( ( R e. RR* /\\ 0 e. RR* ) -> "
         "( R < 0 <-> -. 0 <_ R ) )"),
        ("l", "syl2anc", "r za li"),
        ("qed", "bitr4d", "f l"),
    ],
    hyps=[HS], dv=DVZ,
)

CB0 = "{ z e. X | ( P D z ) <_ 0 }"
C3 = f"( {H2} /\\ z e. X )"
PZ = "( P D z )"
cbl0 = thm(
    "cbl0", "closedBall__zero",
    "A closed ball of radius zero in an extended metric space is the "
    "singleton of its center.  Compare ~ bl0 .",
    H2, "S = { P }",
    [
        ("dl", "simpl", "", f"|- ( {H2} -> {XM} )"),
        ("p", "simplr", "", f"|- ( {C3} -> P e. X )"),
        ("w", "simpr", "", f"|- ( {C3} -> z e. X )"),
        ("d1", "simpl", "", f"|- ( {C3} -> {H2} )"),
        ("d2", "syl", "d1 dl"),
        ("ci", "xmetcl", "", f"|- ( ( {XM} /\\ P e. X /\\ z e. X ) -> "
         f"{PZ} e. RR* )"),
        ("c", "syl3anc", "d2 p w ci"),
        ("gi", "xmetge0", "", f"|- ( ( {XM} /\\ P e. X /\\ z e. X ) -> "
         f"0 <_ {PZ} )"),
        ("g", "syl3anc", "d2 p w gi"),
        ("qi", "xmeteq0", "", f"|- ( ( {XM} /\\ P e. X /\\ z e. X ) -> "
         f"( {PZ} = 0 <-> P = z ) )"),
        ("q", "syl3anc", "d2 p w qi"),
        ("z", "0xr", ""),
        ("za", "a1i", "z", f"|- ( {C3} -> 0 e. RR* )"),
        ("ti", "xrletri3", "", f"|- ( ( {PZ} e. RR* /\\ 0 e. RR* ) -> "
         f"( {PZ} = 0 <-> ( {PZ} <_ 0 /\\ 0 <_ {PZ} ) ) )"),
        ("t", "syl2anc", "c za ti"),
        ("b", "biantrud", "g", f"|- ( {C3} -> ( {PZ} <_ 0 <-> "
         f"( {PZ} <_ 0 /\\ 0 <_ {PZ} ) ) )"),
        ("u", "bitr4d", "b t"),
        ("v", "bitrd", "u q"),
        ("ec", "eqcom", "", "|- ( P = z <-> z = P )"),
        ("x", "bitrdi", "v ec"),
        ("y", "rabbidva", "x", f"|- ( {H2} -> {CB0} = "
         "{ z e. X | z = P } )"),
        ("pp", "simpr", "", f"|- ( {H2} -> P e. X )"),
        ("si", "rabsn", "", "|- ( P e. X -> { z e. X | z = P } = { P } )"),
        ("s", "syl", "pp si"),
        ("e", "eqtrd", "y s"),
        ("qed", "eqtrid", "1 e"),
    ],
    hyps=[("1", f"|- S = {CB0}")], dv=["$d z D $.", "$d z P $.",
                                         "$d z X $."],
    module=MDEFS,
)

HB = f"( {H3} /\\ x e. {BL} )"
blsscbl = thm(
    "blsscbl", "ball__subset__closedBall",
    "A ball is included in the closed ball with the same center and "
    "radius.  Compare ~ blsscls2 .",
    H3, f"{BL} C_ S",
    [
        ("d", "simpl1", "", f"|- ( {HB} -> {XM} )"),
        ("p", "simpl2", "", f"|- ( {HB} -> P e. X )"),
        ("r", "simpl3", "", f"|- ( {HB} -> R e. RR* )"),
        ("h", "simpr", "", f"|- ( {HB} -> x e. {BL} )"),
        ("ei", "elbl", "", f"|- ( {H3} -> ( x e. {BL} <-> ( x e. X /\\ "
         "( P D x ) < R ) ) )"),
        ("e", "adantr", "ei", f"|- ( {HB} -> ( x e. {BL} <-> ( x e. X /\\ "
         "( P D x ) < R ) ) )"),
        ("f", "mpbid", "h e"),
        ("xx", "simpld", "f"),
        ("lt", "simprd", "f"),
        ("ci", "xmetcl", "", f"|- ( ( {XM} /\\ P e. X /\\ x e. X ) -> "
         "( P D x ) e. RR* )"),
        ("c", "syl3anc", "d p xx ci"),
        ("li", "xrltle", "", "|- ( ( ( P D x ) e. RR* /\\ R e. RR* ) -> "
         "( ( P D x ) < R -> ( P D x ) <_ R ) )"),
        ("l", "syl2anc", "c r li"),
        ("le", "mpd", "lt l"),
        cblel_inst("s", "x"),
        ("sa", "a1i", "s", f"|- ( {HB} -> ( x e. S <-> ( x e. X /\\ "
         "( P D x ) <_ R ) ) )"),
        ("m", "mpbir2and", "xx le sa"),
        ("me", "ex", "m"),
        ("qed", "ssrdv", "me"),
    ],
    hyps=[HS], dv=["$d x D $.", "$d x P $.", "$d x R $.", "$d x S $.",
                   "$d x X $.", "$d x z $."] + DVZ,
)

HT = f"( {H2} /\\ ( R e. RR* /\\ T e. RR* /\\ R <_ T ) )"
CT = "{ z e. X | ( P D z ) <_ T }"
C4 = f"( {HT} /\\ z e. X )"
cblss = thm(
    "cblss", "closedBall__subset__closedBall",
    "A closed ball is included in a closed ball with the same center and a "
    "larger radius.  Compare ~ ssbl .",
    HT, "S C_ U",
    [
        ("d", "simpll", "", f"|- ( {HT} -> {XM} )"),
        ("p", "simplr", "", f"|- ( {HT} -> P e. X )"),
        ("r", "simpr1", "", f"|- ( {HT} -> R e. RR* )"),
        ("t", "simpr2", "", f"|- ( {HT} -> T e. RR* )"),
        ("rt", "simpr3", "", f"|- ( {HT} -> R <_ T )"),
        ("d4", "adantr", "d", f"|- ( {C4} -> {XM} )"),
        ("p4", "adantr", "p", f"|- ( {C4} -> P e. X )"),
        ("r4", "adantr", "r", f"|- ( {C4} -> R e. RR* )"),
        ("t4", "adantr", "t", f"|- ( {C4} -> T e. RR* )"),
        ("rt4", "adantr", "rt", f"|- ( {C4} -> R <_ T )"),
        ("w", "simpr", "", f"|- ( {C4} -> z e. X )"),
        ("ci", "xmetcl", "", f"|- ( ( {XM} /\\ P e. X /\\ z e. X ) -> "
         f"{PZ} e. RR* )"),
        ("c", "syl3anc", "d4 p4 w ci"),
        ("li", "xrletr", "", f"|- ( ( {PZ} e. RR* /\\ R e. RR* /\\ "
         f"T e. RR* ) -> ( ( {PZ} <_ R /\\ R <_ T ) -> {PZ} <_ T ) )"),
        ("l", "syl3anc", "c r4 t4 li"),
        ("m", "mpan2d", "rt4 l"),
        ("s", "ss2rabdv", "m", f"|- ( {HT} -> {CB} C_ {CT} )"),
        ("su", "sseqtrrdi", "s 2"),
        ("qed", "eqsstrid", "1 su"),
    ],
    hyps=[HS, ("2", f"|- U = {CT}")],
    dv=DVZ + ["$d z T $."],
)

ALL = [
    bleq0, bl0, blinn0, cblel, cblel2, cblcntr, cbln0, cbleq0, cbl0,
    blsscbl, cblss,
]
