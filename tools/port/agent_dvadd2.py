"""Division by commuting units and halving, from Mathlib's Field.Basic."""
AUTHOR = "opus"
FIELD = "Mathlib.Algebra.Field.Basic"
HYPS = {
    "b": "|- B = ( Base ` R )",
    "t": "|- .x. = ( .r ` R )",
    "o": "|- .1. = ( 1r ` R )",
    "u": "|- U = ( Unit ` R )",
    "p": "|- .+ = ( +g ` R )",
    "m": "|- .- = ( -g ` R )",
    "n": "|- N = ( invg ` R )",
    "i": "|- I = ( invr ` R )",
    "d": "|- ./ = ( /r ` R )",
    "r": "|- ( ph -> R e. Ring )",
    "a": "|- ( ph -> A e. B )",
    "c": "|- ( ph -> C e. B )",
    "x": "|- ( ph -> X e. B )",
    "xu": "|- ( ph -> X e. U )",
    "yu": "|- ( ph -> Y e. U )",
    "xc": "|- ( ph -> ( X .x. C ) = ( C .x. X ) )",
    "xy": "|- ( ph -> ( X .x. Y ) = ( Y .x. X ) )",
    "h": "|- ( ph -> ( .1. .+ .1. ) e. U )",
}
P = "( X .x. Y )"
T = "( .1. .+ .1. )"


def thm(label, name, text, hyps, concl, steps):
    """Packs one theorem in deduction form."""
    return dict(
        label=label, lean=name.replace("_", "__"), module=FIELD, text=text,
        hyps=[(h, HYPS[h]) for h in hyps.split()],
        concl=f"|- ( ph -> {concl} )", steps=steps,
    )


def units():
    """Returns steps for the base set facts about ` X ` and ` Y ` ."""
    return [
        ("xbi", "unitcl", "b u", "|- ( X e. U -> X e. B )"),
        ("xb", "syl", "xu xbi"),
        ("ybi", "unitcl", "b u", "|- ( Y e. U -> Y e. B )"),
        ("yb", "syl", "yu ybi"),
        ("pb", "ringcld", "b t r xb yb"),
        ("pui", "unitmulcl", "u t",
         f"|- ( ( R e. Ring /\\ X e. U /\\ Y e. U ) -> {P} e. U )"),
        ("pu", "syl3anc", "r xu yu pui"),
    ]


def divop(label, name, text, op, dist, opcl, opgrp):
    """Returns ` ( A ./ X ) op ( C ./ Y ) ` over ` ( X .x. Y ) ` ."""
    s = f"( ( A ./ X ) {op} ( C ./ Y ) )"
    q = f"( ( A .x. Y ) {op} ( X .x. C ) )"
    return thm(
        label, name, text, f"b t {op_h(op)} u d r a c xu yu xc xy",
        f"{s} = ( {q} ./ {P} )",
        units() + [
            ("axi", "dvrcl", "b u d",
             "|- ( ( R e. Ring /\\ A e. B /\\ X e. U ) -> ( A ./ X ) e. B )"),
            ("ax", "syl3anc", "r a xu axi"),
            ("cyi", "dvrcl", "b u d",
             "|- ( ( R e. Ring /\\ C e. B /\\ Y e. U ) -> ( C ./ Y ) e. B )"),
            ("cy", "syl3anc", "r c yu cyi"),
            ("d1", dist,
             "b p t r ax cy pb" if op == ".+" else "b t m r ax cy pb",
             f"|- ( ph -> ( {s} .x. {P} ) = "
             f"( ( ( A ./ X ) .x. {P} ) {op} ( ( C ./ Y ) .x. {P} ) ) )"),
            ("a1", "ringassd", "b t r ax xb yb",
             f"|- ( ph -> ( ( ( A ./ X ) .x. X ) .x. Y ) = "
             f"( ( A ./ X ) .x. {P} ) )"),
            ("c1i", "dvrcan1", "b u d t",
             "|- ( ( R e. Ring /\\ A e. B /\\ X e. U ) -> "
             "( ( A ./ X ) .x. X ) = A )"),
            ("c1", "syl3anc", "r a xu c1i"),
            ("a2", "oveq1d", "c1",
             "|- ( ph -> ( ( ( A ./ X ) .x. X ) .x. Y ) = ( A .x. Y ) )"),
            ("a3", "eqtr3d", "a1 a2"),
            ("b0", "oveq2d", "xy",
             f"|- ( ph -> ( ( C ./ Y ) .x. {P} ) = "
             "( ( C ./ Y ) .x. ( Y .x. X ) ) )"),
            ("b1", "ringassd", "b t r cy yb xb",
             "|- ( ph -> ( ( ( C ./ Y ) .x. Y ) .x. X ) = "
             "( ( C ./ Y ) .x. ( Y .x. X ) ) )"),
            ("c2i", "dvrcan1", "b u d t",
             "|- ( ( R e. Ring /\\ C e. B /\\ Y e. U ) -> "
             "( ( C ./ Y ) .x. Y ) = C )"),
            ("c2", "syl3anc", "r c yu c2i"),
            ("b2", "oveq1d", "c2",
             "|- ( ph -> ( ( ( C ./ Y ) .x. Y ) .x. X ) = ( C .x. X ) )"),
            ("b3", "eqtr3d", "b1 b2"),
            ("b4", "eqtrd", "b0 b3"),
            ("b5", "eqtr4d", "b4 xc"),
            ("d2", "oveq12d", "a3 b5",
             f"|- ( ph -> ( ( ( A ./ X ) .x. {P} ) {op} "
             f"( ( C ./ Y ) .x. {P} ) ) = {q} )"),
            ("d3", "eqtrd", "d1 d2"),
        ] + opgrp + [
            ("sbi", opcl, f"b {op_h(op)}",
             f"|- ( ( R {opring(op)} /\\ ( A ./ X ) e. B /\\ "
             f"( C ./ Y ) e. B ) -> {s} e. B )"),
            ("sb", "syl3anc", f"{'gr' if op == '.-' else 'r'} ax cy sbi"),
            ("cni", "dvrcan3", "b u d t",
             f"|- ( ( R e. Ring /\\ {s} e. B /\\ {P} e. U ) -> "
             f"( ( {s} .x. {P} ) ./ {P} ) = {s} )"),
            ("cn", "syl3anc", "r sb pu cni"),
            ("e1", "oveq1d", "d3",
             f"|- ( ph -> ( ( {s} .x. {P} ) ./ {P} ) = ( {q} ./ {P} ) )"),
            ("qed", "eqtr3d", "cn e1"),
        ],
    )


def op_h(op):
    """Returns the hypothesis name of an additive operation."""
    return "p" if op == ".+" else "m"


def opring(op):
    """Returns the structure membership used for closure under ` op ` ."""
    return "e. Ring" if op == ".+" else "e. Grp"


GRP = [
    ("gri", "ringgrp", "", "|- ( R e. Ring -> R e. Grp )"),
    ("gr", "syl", "r gri"),
]

dvrcomadd = divop(
    "dvrcomadd", "Commute.div_add_div",
    "The sum of two quotients by units, when the first divisor commutes "
    "with the second divisor and the second numerator.  Compare "
    "~ flddvadd .",
    ".+", "ringdird", "ringacl", [])

dvrcomsub = divop(
    "dvrcomsub", "Commute.div_sub_div",
    "The difference of two quotients by units, when the first divisor "
    "commutes with the second divisor and the second numerator.  Compare "
    "~ dvrcomadd .",
    ".-", "ringsubdir", "grpsubcl", GRP)


def onesteps(ref, refh):
    """Returns steps applying ` ref ` with both numerators equal to one."""
    return [
        ("one", "ringidcld", "b o r"),
        ("xbi", "unitcl", "b u", "|- ( X e. U -> X e. B )"),
        ("xb", "syl", "xu xbi"),
        ("ybi", "unitcl", "b u", "|- ( Y e. U -> Y e. B )"),
        ("yb", "syl", "yu ybi"),
        ("x1", "ringridmd", "b t o r xb"),
        ("x2", "ringlidmd", "b t o r xb"),
        ("x3", "eqtr4d", "x1 x2"),
        ("a", ref, refh),
        ("y1", "ringlidmd", "b t o r yb"),
    ]


ON = "( ( .1. ./ X ) .+ ( .1. ./ Y ) )"
dvrcom1add = thm(
    "dvrcom1add", "Commute.one_div_add_one_div",
    "The sum of the reciprocals of two commuting units.  Compare "
    "~ fld1dvadd and ~ dvr1dvadd .",
    "b t o u p d r xu yu xy",
    f"{ON} = ( ( X .+ Y ) ./ {P} )",
    onesteps("dvrcomadd", "b t p u d r one one xu yu x3 xy") + [
        ("e1", "oveq12d", "y1 x1",
         "|- ( ph -> ( ( .1. .x. Y ) .+ ( X .x. .1. ) ) = ( Y .+ X ) )"),
        ("c0", "ringcom", "b p",
         "|- ( ( R e. Ring /\\ Y e. B /\\ X e. B ) -> "
         "( Y .+ X ) = ( X .+ Y ) )"),
        ("c", "syl3anc", "r yb xb c0"),
        ("e2", "eqtrd", "e1 c"),
        ("e3", "oveq1d", "e2",
         "|- ( ph -> ( ( ( .1. .x. Y ) .+ ( X .x. .1. ) ) ./ "
         f"{P} ) = ( ( X .+ Y ) ./ {P} ) )"),
        ("qed", "eqtrd", "a e3"),
    ],
)


def recip():
    """Returns steps rewriting both inverses as reciprocals."""
    return [
        ("ixi", "ringinvdv", "b u d o i",
         "|- ( ( R e. Ring /\\ X e. U ) -> ( I ` X ) = ( .1. ./ X ) )"),
        ("ix", "syl2anc", "r xu ixi"),
        ("iyi", "ringinvdv", "b u d o i",
         "|- ( ( R e. Ring /\\ Y e. U ) -> ( I ` Y ) = ( .1. ./ Y ) )"),
        ("iy", "syl2anc", "r yu iyi"),
    ]


unitcominvadd = thm(
    "unitcominvadd", "Commute.inv_add_inv",
    "The sum of the inverses of two commuting units.  Compare "
    "~ fldinvadd and ~ unitinvadd .",
    "b t o u p i d r xu yu xy",
    f"( ( I ` X ) .+ ( I ` Y ) ) = ( ( X .+ Y ) ./ {P} )",
    recip() + [
        ("e", "oveq12d", "ix iy",
         f"|- ( ph -> ( ( I ` X ) .+ ( I ` Y ) ) = {ON} )"),
        ("a", "dvrcom1add", "b t o u p d r xu yu xy"),
        ("qed", "eqtrd", "e a"),
    ],
)

unitcominvsub = thm(
    "unitcominvsub", "Commute.inv_sub_inv",
    "The difference of the inverses of two commuting units.  Compare "
    "~ fldinvsub and ~ unitinvsub .",
    "b t o u m i d r xu yu xy",
    f"( ( I ` X ) .- ( I ` Y ) ) = ( ( Y .- X ) ./ {P} )",
    recip() + onesteps("dvrcomsub", "b t m u d r one one xu yu x3 xy") + [
        ("e", "oveq12d", "ix iy",
         "|- ( ph -> ( ( I ` X ) .- ( I ` Y ) ) = "
         "( ( .1. ./ X ) .- ( .1. ./ Y ) ) )"),
        ("e1", "oveq12d", "y1 x1",
         "|- ( ph -> ( ( .1. .x. Y ) .- ( X .x. .1. ) ) = ( Y .- X ) )"),
        ("e3", "oveq1d", "e1",
         "|- ( ph -> ( ( ( .1. .x. Y ) .- ( X .x. .1. ) ) ./ "
         f"{P} ) = ( ( Y .- X ) ./ {P} ) )"),
        ("qed", "3eqtrd", "e a e3"),
    ],
)

TR = "( .r ` R )"
H = f"( X ./ {T} )"
dvr2self = thm(
    "dvr2self", "add_self_div_two",
    "An element added to itself and divided by two is the element, when "
    "two is a unit.",
    "b o u p d r x h",
    f"( ( X .+ X ) ./ {T} ) = X",
    [
        ("t", "eqid", "", f"|- {TR} = {TR}"),
        ("one", "ringidcld", "b o r"),
        ("di", "ringdid", "b p t r x one one",
         f"|- ( ph -> ( X {TR} {T} ) = "
         f"( ( X {TR} .1. ) .+ ( X {TR} .1. ) ) )"),
        ("r1", "ringridmd", "b t o r x"),
        ("r2", "oveq12d", "r1 r1",
         f"|- ( ph -> ( ( X {TR} .1. ) .+ ( X {TR} .1. ) ) = ( X .+ X ) )"),
        ("e1", "eqtrd", "di r2"),
        ("e2", "oveq1d", "e1",
         f"|- ( ph -> ( ( X {TR} {T} ) ./ {T} ) = ( ( X .+ X ) ./ {T} ) )"),
        ("cni", "dvrcan3", "b u d t",
         f"|- ( ( R e. Ring /\\ X e. B /\\ {T} e. U ) -> "
         f"( ( X {TR} {T} ) ./ {T} ) = X )"),
        ("cn", "syl3anc", "r x h cni"),
        ("qed", "eqtr3d", "e2 cn"),
    ],
)

dvrhalves = thm(
    "dvrhalves", "add_halves",
    "The two halves of an element add up to the element, when two is a "
    "unit.",
    "b o u p d r x h",
    f"( {H} .+ {H} ) = X",
    [
        ("ddi", "dvrdir", "b u p d",
         f"|- ( ( R e. Ring /\\ ( X e. B /\\ X e. B /\\ {T} e. U ) ) -> "
         f"( ( X .+ X ) ./ {T} ) = ( {H} .+ {H} ) )"),
        ("dd", "syl13anc", "r x x h ddi"),
        ("a", "dvr2self", "b o u p d r x h"),
        ("qed", "eqtr3d", "dd a"),
    ],
)

dvrsubhalf = thm(
    "dvrsubhalf", "sub_half",
    "An element minus its half is its half, when two is a unit.",
    "b o u p m d r x h",
    f"( X .- {H} ) = {H}",
    GRP + [
        ("hci", "dvrcl", "b u d",
         f"|- ( ( R e. Ring /\\ X e. B /\\ {T} e. U ) -> {H} e. B )"),
        ("hc", "syl3anc", "r x h hci"),
        ("sai", "grpsubadd", "b p m",
         f"|- ( ( R e. Grp /\\ ( X e. B /\\ {H} e. B /\\ {H} e. B ) ) -> "
         f"( ( X .- {H} ) = {H} <-> ( {H} .+ {H} ) = X ) )"),
        ("sa", "syl13anc", "gr x hc hc sai"),
        ("a", "dvrhalves", "b o u p d r x h"),
        ("qed", "mpbird", "a sa"),
    ],
)

dvrhalfsub = thm(
    "dvrhalfsub", "half_sub",
    "Half of an element minus the element is minus its half, when two is "
    "a unit.",
    "b o u p m n d r x h",
    f"( {H} .- X ) = ( N ` {H} )",
    GRP + [
        ("hci", "dvrcl", "b u d",
         f"|- ( ( R e. Ring /\\ X e. B /\\ {T} e. U ) -> {H} e. B )"),
        ("hc", "syl3anc", "r x h hci"),
        ("isi", "grpinvsub", "b m n",
         f"|- ( ( R e. Grp /\\ X e. B /\\ {H} e. B ) -> "
         f"( N ` ( X .- {H} ) ) = ( {H} .- X ) )"),
        ("is", "syl3anc", "gr x hc isi"),
        ("a", "dvrsubhalf", "b o u p m d r x h"),
        ("f", "fveq2d", "a",
         f"|- ( ph -> ( N ` ( X .- {H} ) ) = ( N ` {H} ) )"),
        ("qed", "eqtr3d", "is f"),
    ],
)



def dropone(th):
    """Replaces the unused hypothesis for ` .1. ` by an internal step."""
    one = "( 1r ` R )"
    th["hyps"] = [h for h in th["hyps"] if h[0] != "o"]
    th["steps"] = [("o", "eqid", "", f"|- {one} = {one}")] + [
        st[:3] + tuple(f.replace(".1.", one) for f in st[3:])
        for st in th["steps"]
    ]


dropone(unitcominvadd)
dropone(unitcominvsub)

ALL = [dvrcomadd, dvrcomsub, dvrcom1add, unitcominvadd, unitcominvsub,
       dvr2self, dvrhalves, dvrsubhalf, dvrhalfsub]
