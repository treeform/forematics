"""Worksheets for lattice theorems ported from Lean's Mathlib."""

P = "( K e. Lat /\\ X e. B /\\ Y e. B )"
D = "( K e. DLat /\\ ( X e. B /\\ Y e. B /\\ Z e. B ) )"
L = "( le ` K )"
J = "( X .\\/ Y )"
M = "( X ./\\ Y )"
R = f"( {P} /\\ {J} .<_ {M} )"
HB = "|- B = ( Base ` K )"
HL = "|- .<_ = ( le ` K )"
HJ = "|- .\\/ = ( join ` K )"
HM = "|- ./\\ = ( meet ` K )"

latjeqm = dict(
    label="latjeqm",
    lean="sup__eq__iff__inf__eq",
    text="In a lattice, the join of two elements equals the second "
    "element iff their meet equals the first.  Both sides express "
    "that the first element is less than or equal to the second, see "
    "~ latleeqj1 and ~ latleeqm1 .",
    hyps=[("b", HB), ("j", HJ), ("m", HM)],
    concl=f"|- ( {P} -> ( {J} = Y <-> {M} = X ) )",
    steps=[
        ("e", "eqid", "", f"|- {L} = {L}"),
        ("1", "latleeqj1", "b e j", f"|- ( {P} -> ( X {L} Y <-> {J} = Y ) )"),
        ("2", "latleeqm1", "b e m", f"|- ( {P} -> ( X {L} Y <-> {M} = X ) )"),
        ("3", "bitr3d", "1 2"),
    ],
)

latjlemeq = dict(
    label="latjlemeq",
    lean="sup__le__inf",
    text="In a lattice, the join of two elements is less than or equal "
    "to their meet iff the elements are equal.",
    hyps=[("b", HB), ("l", HL), ("j", HJ), ("m", HM)],
    concl=f"|- ( {P} -> ( {J} .<_ {M} <-> X = Y ) )",
    steps=[
        ("fk", "simpl1", "", f"|- ( {R} -> K e. Lat )"),
        ("fx", "simpl2", "", f"|- ( {R} -> X e. B )"),
        ("fy", "simpl3", "", f"|- ( {R} -> Y e. B )"),
        ("jc", "latjcl", "b j", f"|- ( {P} -> {J} e. B )"),
        ("fjc", "adantr", "jc", f"|- ( {R} -> {J} e. B )"),
        ("mc", "latmcl", "b m", f"|- ( {P} -> {M} e. B )"),
        ("fmc", "adantr", "mc", f"|- ( {R} -> {M} e. B )"),
        ("h", "simpr", "", f"|- ( {R} -> {J} .<_ {M} )"),
        ("a1", "latlej1", "b l j", f"|- ( {P} -> X .<_ {J} )"),
        ("fa1", "adantr", "a1", f"|- ( {R} -> X .<_ {J} )"),
        ("a2", "latlej2", "b l j", f"|- ( {P} -> Y .<_ {J} )"),
        ("fa2", "adantr", "a2", f"|- ( {R} -> Y .<_ {J} )"),
        ("a3", "latmle1", "b l m", f"|- ( {P} -> {M} .<_ X )"),
        ("fa3", "adantr", "a3", f"|- ( {R} -> {M} .<_ X )"),
        ("a4", "latmle2", "b l m", f"|- ( {P} -> {M} .<_ Y )"),
        ("fa4", "adantr", "a4", f"|- ( {R} -> {M} .<_ Y )"),
        ("t1", "lattrd", "b l fk fx fjc fmc fa1 h"),
        ("t2", "lattrd", "b l fk fx fmc fy t1 fa4"),
        ("t3", "lattrd", "b l fk fy fjc fmc fa2 h"),
        ("t4", "lattrd", "b l fk fy fmc fx t3 fa3"),
        ("t5", "latasymd", "b l fk fx fy t2 t4"),
        ("t6", "ex", "t5"),
        ("i1", "latjidm", "b j", "|- ( ( K e. Lat /\\ X e. B ) -> "
         "( X .\\/ X ) = X )"),
        ("i2", "3adant3", "i1", f"|- ( {P} -> ( X .\\/ X ) = X )"),
        ("i3", "latmidm", "b m", "|- ( ( K e. Lat /\\ X e. B ) -> "
         "( X ./\\ X ) = X )"),
        ("i4", "3adant3", "i3", f"|- ( {P} -> ( X ./\\ X ) = X )"),
        ("i5", "latref", "b l", "|- ( ( K e. Lat /\\ X e. B ) -> X .<_ X )"),
        ("i6", "3adant3", "i5", f"|- ( {P} -> X .<_ X )"),
        ("i7", "eqbrtrd", "i2 i6"),
        ("i8", "breqtrrd", "i7 i4"),
        ("q1", "oveq2", "", f"|- ( X = Y -> ( X .\\/ X ) = {J} )"),
        ("q2", "oveq2", "", f"|- ( X = Y -> ( X ./\\ X ) = {M} )"),
        ("q3", "breq12d", "q1 q2", "|- ( X = Y -> ( ( X .\\/ X ) .<_ "
         f"( X ./\\ X ) <-> {J} .<_ {M} ) )"),
        ("q4", "biimpcd", "q3"),
        ("q5", "syl", "i8 q4"),
        ("qed", "impbid", "t6 q5"),
    ],
)

latmeqj = dict(
    label="latmeqj",
    lean="inf__eq__sup",
    module="Mathlib.Order.Lattice",
    text="In a lattice, the meet of two elements equals their join iff "
    "the elements are equal.",
    hyps=[("b", HB), ("j", HJ), ("m", HM)],
    concl=f"|- ( {P} -> ( {M} = {J} <-> X = Y ) )",
    steps=[
        ("e", "eqid", "", f"|- {L} = {L}"),
        ("k", "simp1", "", f"|- ( {P} -> K e. Lat )"),
        ("x", "simp2", "", f"|- ( {P} -> X e. B )"),
        ("jc", "latjcl", "b j", f"|- ( {P} -> {J} e. B )"),
        ("mc", "latmcl", "b m", f"|- ( {P} -> {M} e. B )"),
        ("s1", "latasymb", "b e", f"|- ( ( K e. Lat /\\ {M} e. B /\\ "
         f"{J} e. B ) -> ( ( {M} {L} {J} /\\ {J} {L} {M} ) <-> "
         f"{M} = {J} ) )"),
        ("s2", "syl3anc", "k mc jc s1"),
        ("a3", "latmle1", "b e m", f"|- ( {P} -> {M} {L} X )"),
        ("a1", "latlej1", "b e j", f"|- ( {P} -> X {L} {J} )"),
        ("s3", "lattrd", "b e k mc x jc a3 a1"),
        ("s4", "biantrurd", "s3", f"|- ( {P} -> ( {J} {L} {M} <-> "
         f"( {M} {L} {J} /\\ {J} {L} {M} ) ) )"),
        ("s5", "bitrd", "s4 s2"),
        ("s6", "latjlemeq", "b e j m",
         f"|- ( {P} -> ( {J} {L} {M} <-> X = Y ) )"),
        ("qed", "bitr3d", "s5 s6"),
    ],
)


def closure(name, ref, hyp, k, a, b, left, right, op):
    """Returns the two steps closing a join or meet under ph."""
    return [
        (name + "i", ref, hyp, f"|- ( ( K e. Lat /\\ {left} e. B /\\ "
         f"{right} e. B ) -> ( {left} {op} {right} ) e. B )"),
        (name, "syl3anc", f"{k} {a} {b} {name}i"),
    ]


DSTART = [
    ("d", "simpl", "", f"|- ( {D} -> K e. DLat )"),
    ("dl", "dlatl", "", "|- ( K e. DLat -> K e. Lat )"),
    ("k", "syl", "d dl"),
    ("x", "simpr1", "", f"|- ( {D} -> X e. B )"),
    ("y", "simpr2", "", f"|- ( {D} -> Y e. B )"),
    ("z", "simpr3", "", f"|- ( {D} -> Z e. B )"),
]


def right(label, lean, text, outer, inner, lemma, com, cl, hcom, hcl):
    """Builds a right distributive law from the left one."""
    o, i = outer, inner
    xy = f"( X {i} Y )"
    return dict(
        label=label,
        lean=lean,
        text=text,
        hyps=[("b", HB), ("j", HJ), ("m", HM)],
        concl=f"|- ( {D} -> ( {xy} {o} Z ) = "
        f"( ( X {o} Z ) {i} ( Y {o} Z ) ) )",
        steps=DSTART + closure("c", cl, hcl, "k", "x", "y", "X", "Y", i) + [
            ("c1", com, hcom, f"|- ( ( K e. Lat /\\ {xy} e. B /\\ Z e. B ) "
             f"-> ( {xy} {o} Z ) = ( Z {o} {xy} ) )"),
            ("c1s", "syl3anc", "k c z c1"),
            ("di", lemma, "b j m", "|- ( ( K e. DLat /\\ ( Z e. B /\\ "
             f"X e. B /\\ Y e. B ) ) -> ( Z {o} {xy} ) = "
             f"( ( Z {o} X ) {i} ( Z {o} Y ) ) )"),
            ("dis", "syl13anc", "d z x y di"),
            ("c2", com, hcom, "|- ( ( K e. Lat /\\ Z e. B /\\ X e. B ) -> "
             f"( Z {o} X ) = ( X {o} Z ) )"),
            ("c2s", "syl3anc", "k z x c2"),
            ("c3", com, hcom, "|- ( ( K e. Lat /\\ Z e. B /\\ Y e. B ) -> "
             f"( Z {o} Y ) = ( Y {o} Z ) )"),
            ("c3s", "syl3anc", "k z y c3"),
            ("o", "oveq12d", "c2s c3s", f"|- ( {D} -> ( ( Z {o} X ) {i} "
             f"( Z {o} Y ) ) = ( ( X {o} Z ) {i} ( Y {o} Z ) ) )"),
            ("qed", "3eqtrd", "c1s dis o"),
        ],
    )


dlatmjdir = right(
    "dlatmjdir", "inf__sup__right",
    "In a distributive lattice, meets distribute over joins from the "
    "right.  Right-hand version of ~ dlatmjdi .",
    "./\\", ".\\/", "dlatmjdi", "latmcom", "latjcl", "b m", "b j",
)

dlatjmdir = right(
    "dlatjmdir", "sup__inf__right",
    "In a distributive lattice, joins distribute over meets from the "
    "right.  Right-hand version of ~ dlatjmdi .",
    ".\\/", "./\\", "dlatjmdi", "latjcom", "latmcl", "b j", "b m",
)

XZJ = "( X .\\/ Z )"
YZJ = "( Y .\\/ Z )"
XYM = "( X ./\\ Y )"
XZM = "( X ./\\ Z )"
YZM = "( Y ./\\ Z )"
U = f"( {XYM} .\\/ {XZM} )"
V = f"( {XYM} .\\/ {YZM} )"

dlatlecand = dict(
    label="dlatlecand",
    lean="le__of__inf__le__sup__le",
    text="Cancellation law for the ordering of a distributive lattice "
    "(deduction form): an element is less than or equal to another if "
    "this holds for both their meets and their joins with a third "
    "element.  Ordering version of ~ dlatcand .",
    hyps=[
        ("b", HB), ("l", HL), ("j", HJ), ("m", HM),
        ("1", "|- ( ph -> K e. DLat )"),
        ("2", "|- ( ph -> X e. B )"),
        ("3", "|- ( ph -> Y e. B )"),
        ("4", "|- ( ph -> Z e. B )"),
        ("5", f"|- ( ph -> {XZM} .<_ {YZM} )"),
        ("6", f"|- ( ph -> {XZJ} .<_ {YZJ} )"),
    ],
    concl="|- ( ph -> X .<_ Y )",
    steps=[
        ("dl", "dlatl", "", "|- ( K e. DLat -> K e. Lat )"),
        ("k", "syl", "1 dl"),
    ]
    + closure("xzj", "latjcl", "b j", "k", "2", "4", "X", "Z", ".\\/")
    + closure("yzj", "latjcl", "b j", "k", "3", "4", "Y", "Z", ".\\/")
    + closure("xym", "latmcl", "b m", "k", "2", "3", "X", "Y", "./\\")
    + closure("xzm", "latmcl", "b m", "k", "2", "4", "X", "Z", "./\\")
    + closure("yzm", "latmcl", "b m", "k", "3", "4", "Y", "Z", "./\\")
    + closure("uc", "latjcl", "b j", "k", "xym", "xzm", XYM, XZM, ".\\/")
    + closure("vc", "latjcl", "b j", "k", "xym", "yzm", XYM, YZM, ".\\/")
    + [
        ("a", "latabs2", "b j m", "|- ( ( K e. Lat /\\ X e. B /\\ Z e. B ) "
         f"-> ( X ./\\ {XZJ} ) = X )"),
        ("as", "syl3anc", "k 2 4 a"),
        ("m1", "latmlem2", "b l m", f"|- ( ( K e. Lat /\\ ( {XZJ} e. B /\\ "
         f"{YZJ} e. B /\\ X e. B ) ) -> ( {XZJ} .<_ {YZJ} -> "
         f"( X ./\\ {XZJ} ) .<_ ( X ./\\ {YZJ} ) ) )"),
        ("m1s", "syl13anc", "k xzj yzj 2 m1"),
        ("m1m", "mpd", "6 m1s"),
        ("e1", "eqbrtrrd", "as m1m"),
        ("di", "dlatmjdi", "b j m", "|- ( ( K e. DLat /\\ ( X e. B /\\ "
         f"Y e. B /\\ Z e. B ) ) -> ( X ./\\ {YZJ} ) = {U} )"),
        ("dis", "syl13anc", "1 2 3 4 di"),
        ("e2", "breqtrd", "e1 dis"),
        ("j1", "latjlej2", "b l j", f"|- ( ( K e. Lat /\\ ( {XZM} e. B /\\ "
         f"{YZM} e. B /\\ {XYM} e. B ) ) -> ( {XZM} .<_ {YZM} -> "
         f"{U} .<_ {V} ) )"),
        ("j1s", "syl13anc", "k xzm yzm xym j1"),
        ("j1m", "mpd", "5 j1s"),
        ("le1", "latmle2", "b l m", "|- ( ( K e. Lat /\\ X e. B /\\ "
         f"Y e. B ) -> {XYM} .<_ Y )"),
        ("le1s", "syl3anc", "k 2 3 le1"),
        ("le2", "latmle1", "b l m", "|- ( ( K e. Lat /\\ Y e. B /\\ "
         f"Z e. B ) -> {YZM} .<_ Y )"),
        ("le2s", "syl3anc", "k 3 4 le2"),
        ("jl", "latjle12", "b l j", f"|- ( ( K e. Lat /\\ ( {XYM} e. B /\\ "
         f"{YZM} e. B /\\ Y e. B ) ) -> ( ( {XYM} .<_ Y /\\ {YZM} .<_ Y ) "
         f"<-> {V} .<_ Y ) )"),
        ("jls", "syl13anc", "k xym yzm 3 jl"),
        ("jlm", "mpbi2and", "le1s le2s jls"),
        ("t1", "lattrd", "b l k 2 uc vc e2 j1m"),
        ("qed", "lattrd", "b l k 2 vc 3 t1 jlm"),
    ],
)

ALL = [latjeqm, latjlemeq, latmeqj, dlatmjdir, dlatjmdir, dlatlecand]
