"""Eleventh batch: existence, monotone equalities and strict orderings."""
from theorems import HB, HL, HJ, HM, closure
from theorems2 import T, JN, MT, DEFS, LAT, TSTART, use3, use13
from theorems6 import LE

HS = "|- .< = ( lt ` K )"
TL = f"( {T} /\\ X .<_ Y )"
TZ = f"( {T} /\\ z e. B )"
latleexj = dict(
    label="latleexj", lean="le__iff__exists__sup", module=LAT,
    text="An element of a lattice is less than or equal to another iff "
    "the other is its join with some element.",
    dvlines=[f"$d z {v} $." for v in ("B", "K", "X", "Y", ".<_", ".\\/")],
    hyps=[("b", HB), ("l", HL), ("j", HJ)],
    concl=f"|- ( {T} -> ( X .<_ Y <-> E. z e. B Y = ( X .\\/ z ) ) )",
    steps=[
        ("f1", "latleeqj1", "b l j",
         f"|- ( {T} -> ( X .<_ Y <-> ( X .\\/ Y ) = Y ) )"),
        ("f2", "biimpa", "f1"),
        ("f3", "eqcomd", "f2"),
        ("yb", "simpl3", "", f"|- ( {TL} -> Y e. B )"),
        ("o1", "oveq2", "", "|- ( z = Y -> ( X .\\/ z ) = ( X .\\/ Y ) )"),
        ("o2", "eqeq2d", "o1", "|- ( z = Y -> ( Y = ( X .\\/ z ) <-> "
         "Y = ( X .\\/ Y ) ) )"),
        ("rs", "rspcev", "o2", "|- ( ( Y e. B /\\ Y = ( X .\\/ Y ) ) -> "
         "E. z e. B Y = ( X .\\/ z ) )"),
        ("f4", "syl2anc", "yb f3 rs"),
        ("f5", "ex", "f4"),
        ("k", "simpl1", "", f"|- ( {TZ} -> K e. Lat )"),
        ("x", "simpl2", "", f"|- ( {TZ} -> X e. B )"),
        ("zb", "simpr", "", f"|- ( {TZ} -> z e. B )"),
        ("ai", "latlej1", "b l j", "|- ( ( K e. Lat /\\ X e. B /\\ z e. B ) "
         "-> X .<_ ( X .\\/ z ) )"),
        ("a", "syl3anc", "k x zb ai"),
        ("r1", "breq2", "", "|- ( Y = ( X .\\/ z ) -> ( X .<_ Y <-> "
         "X .<_ ( X .\\/ z ) ) )"),
        ("r2", "biimprcd", "r1"),
        ("r3", "syl", "a r2"),
        ("r4", "rexlimdva", "r3"),
        ("qed", "impbid", "f5 r4"),
    ],
)


def mono(label, lean, text, op, ass, eqlem, left, below):
    """Builds an equality of joins or meets moved to another operand."""
    def o(a, b):
        return f"( {a} {op} {b} )"

    hop = ("j", HJ) if op == JN else ("m", HM)
    hyp = f"b l {hop[0]}"
    ab = {"X": "2", "Y": "3", "Z": "4", "W": "5"}

    def assoc(n, a, b, c):
        return use13(n, ass, f"b {hop[0]}", f"1 {ab[a]} {ab[b]} {ab[c]}",
                     a, b, c, f"{o(o(a, b), c)} = {o(a, o(b, c))}")

    if left:
        h6 = f"{o('X', 'Y')} = {o('X', 'Z')}"
        small, big = ("X", "W") if below else ("W", "X")
        steps = use3("es", eqlem, hyp, f"1 {ab[small]} {ab[big]}",
                     small, big, f"( {small} .<_ {big} <-> "
                     f"{o('W', 'X')} = W )")
        steps += [("e", "mpbid", "7 es")]
        steps += assoc("a1", "W", "X", "Y") + assoc("a2", "W", "X", "Z")
        steps += [
            ("o", "oveq2d", "6", f"|- ( ph -> {o('W', o('X', 'Y'))} = "
             f"{o('W', o('X', 'Z'))} )"),
            ("c", "3eqtr4d", "o a1 a2"),
            ("p1", "oveq1d", "e", f"|- ( ph -> {o(o('W', 'X'), 'Y')} = "
             f"{o('W', 'Y')} )"),
            ("p2", "oveq1d", "e", f"|- ( ph -> {o(o('W', 'X'), 'Z')} = "
             f"{o('W', 'Z')} )"),
            ("qed", "3eqtr3d", "c p1 p2"),
        ]
        concl = f"{o('W', 'Y')} = {o('W', 'Z')}"
    else:
        h6 = f"{o('X', 'Z')} = {o('Y', 'Z')}"
        small, big = ("Z", "W") if below else ("W", "Z")
        steps = use3("es", eqlem, hyp, f"1 {ab[small]} {ab[big]}",
                     small, big, f"( {small} .<_ {big} <-> "
                     f"{o('Z', 'W')} = W )")
        steps += [("e", "mpbid", "7 es")]
        steps += assoc("a1", "X", "Z", "W") + assoc("a2", "Y", "Z", "W")
        steps += [
            ("o", "oveq1d", "6", f"|- ( ph -> {o(o('X', 'Z'), 'W')} = "
             f"{o(o('Y', 'Z'), 'W')} )"),
            ("c", "3eqtr3d", "o a1 a2"),
            ("p1", "oveq2d", "e", f"|- ( ph -> {o('X', o('Z', 'W'))} = "
             f"{o('X', 'W')} )"),
            ("p2", "oveq2d", "e", f"|- ( ph -> {o('Y', o('Z', 'W'))} = "
             f"{o('Y', 'W')} )"),
            ("qed", "3eqtr3d", "c p1 p2"),
        ]
        concl = f"{o('X', 'W')} = {o('Y', 'W')}"
    return dict(
        label=label, lean=lean, module=LAT, text=text,
        hyps=[
            ("b", HB), ("l", HL), hop,
            ("1", "|- ( ph -> K e. Lat )"),
            ("2", "|- ( ph -> X e. B )"),
            ("3", "|- ( ph -> Y e. B )"),
            ("4", "|- ( ph -> Z e. B )"),
            ("5", "|- ( ph -> W e. B )"),
            ("6", f"|- ( ph -> {h6} )"),
            ("7", f"|- ( ph -> {small} .<_ {big} )"),
        ],
        concl=f"|- ( ph -> {concl} )",
        steps=steps,
    )


latjeqjmonold = mono(
    "latjeqjmonold", "sup__eq__sup__mono__left",
    "An equality of two joins with the same left operand still holds "
    "when that operand is replaced by a greater element (deduction "
    "form).",
    JN, "latjass", "latleeqj2", True, True)
latjeqjmonord = mono(
    "latjeqjmonord", "sup__eq__sup__mono__right",
    "An equality of two joins with the same right operand still holds "
    "when that operand is replaced by a greater element (deduction "
    "form).",
    JN, "latjass", "latleeqj1", False, True)
latmeqmmonold = mono(
    "latmeqmmonold", "inf__eq__inf__mono__left",
    "An equality of two meets with the same left operand still holds "
    "when that operand is replaced by a lesser element (deduction "
    "form).",
    MT, "latmass", "latleeqm1", True, False)
latmeqmmonord = mono(
    "latmeqmmonord", "inf__eq__inf__mono__right",
    "An equality of two meets with the same right operand still holds "
    "when that operand is replaced by a lesser element (deduction "
    "form).",
    MT, "latmass", "latleeqm2", False, False)

M = "( X ./\\ Y )"
J = "( X .\\/ Y )"
latmltj = dict(
    label="latmltj", lean="inf__lt__sup", module=LAT,
    text="In a lattice, the meet of two elements is strictly less than "
    "their join iff the elements are different.",
    hyps=[("b", HB), ("s", HS), ("j", HJ), ("m", HM)],
    concl=f"|- ( {T} -> ( {M} .< {J} <-> X =/= Y ) )",
    steps=[("e", "eqid", "", f"|- {LE} = {LE}")] + TSTART
    + closure("mc", "latmcl", "b m", "k", "x", "y", "X", "Y", MT)
    + closure("jc", "latjcl", "b j", "k", "x", "y", "X", "Y", JN)
    + [
        ("pvi", "pltval", "e s", f"|- ( ( K e. Lat /\\ {M} e. B /\\ "
         f"{J} e. B ) -> ( {M} .< {J} <-> ( {M} {LE} {J} /\\ "
         f"{M} =/= {J} ) ) )"),
        ("pv", "syl3anc", "k mc jc pvi"),
        ("le", "latmlej", "b e j m", f"|- ( {T} -> {M} {LE} {J} )"),
        ("ba", "biantrurd", "le", f"|- ( {T} -> ( {M} =/= {J} <-> "
         f"( {M} {LE} {J} /\\ {M} =/= {J} ) ) )"),
        ("b1", "bitr4d", "pv ba"),
        ("ne", "latmeqj", "b j m",
         f"|- ( {T} -> ( {M} = {J} <-> X = Y ) )"),
        ("nn", "necon3bid", "ne"),
        ("qed", "bitrd", "b1 nn"),
    ],
)


def strict(label, lean, text, op, cl, bound, first):
    """Builds a strict ordering weakened by a join or meet."""
    hop = ("j", HJ) if op == JN else ("m", HM)
    xy = f"( X {op} Y )"
    side = "X" if first else "Y"
    ref = "2" if first else "3"
    steps = [
        ("pos", "latpos", "", "|- ( K e. Lat -> K e. Poset )"),
        ("kp", "syl", "1 pos"),
    ]
    steps += closure("c", cl, f"b {hop[0]}", "1", "2", "3", "X", "Y", op)
    if op == JN:
        steps += use3("a", bound, f"b l {hop[0]}", "1 2 3", "X", "Y",
                      f"{side} .<_ {xy}")
        steps += [
            ("ti", "pltletr", "b l s", f"|- ( ( K e. Poset /\\ ( Z e. B /\\ "
             f"{side} e. B /\\ {xy} e. B ) ) -> ( ( Z .< {side} /\\ "
             f"{side} .<_ {xy} ) -> Z .< {xy} ) )"),
            ("t", "syl13anc", f"kp 4 {ref} c ti"),
            ("qed", "mp2and", "5 a t"),
        ]
        given, concl = f"Z .< {side}", f"Z .< {xy}"
    else:
        steps += use3("a", bound, f"b l {hop[0]}", "1 2 3", "X", "Y",
                      f"{xy} .<_ {side}")
        steps += [
            ("ti", "plelttr", "b l s", f"|- ( ( K e. Poset /\\ ( {xy} e. B "
             f"/\\ {side} e. B /\\ Z e. B ) ) -> ( ( {xy} .<_ {side} /\\ "
             f"{side} .< Z ) -> {xy} .< Z ) )"),
            ("t", "syl13anc", f"kp c {ref} 4 ti"),
            ("qed", "mp2and", "a 5 t"),
        ]
        given, concl = f"{side} .< Z", f"{xy} .< Z"
    return dict(
        label=label, lean=lean, module=DEFS, text=text,
        hyps=[
            ("b", HB), ("l", HL), ("s", HS), hop,
            ("1", "|- ( ph -> K e. Lat )"),
            ("2", "|- ( ph -> X e. B )"),
            ("3", "|- ( ph -> Y e. B )"),
            ("4", "|- ( ph -> Z e. B )"),
            ("5", f"|- ( ph -> {given} )"),
        ],
        concl=f"|- ( ph -> {concl} )",
        steps=steps,
    )


latltlej1d = strict(
    "latltlej1d", "lt__sup__of__lt__left",
    "An element strictly less than the first operand of a join is "
    "strictly less than the join (deduction form).",
    JN, "latjcl", "latlej1", True)
latltlej2d = strict(
    "latltlej2d", "lt__sup__of__lt__right",
    "An element strictly less than the second operand of a join is "
    "strictly less than the join (deduction form).",
    JN, "latjcl", "latlej2", False)
latmltle1d = strict(
    "latmltle1d", "inf__lt__of__left__lt",
    "A meet is strictly less than any element that its first operand "
    "is strictly less than (deduction form).",
    MT, "latmcl", "latmle1", True)
latmltle2d = strict(
    "latmltle2d", "inf__lt__of__right__lt",
    "A meet is strictly less than any element that its second operand "
    "is strictly less than (deduction form).",
    MT, "latmcl", "latmle2", False)

ALL = [
    latleexj, latjeqjmonold, latjeqjmonord, latmeqmmonold,
    latmeqmmonord, latmltj, latltlej1d, latltlej2d, latmltle1d,
    latmltle2d,
]
