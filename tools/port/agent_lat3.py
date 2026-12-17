"""Lattices: strict order with joins and meets, disjoint and complementary
elements written with meets equal to zero and joins equal to one."""
AUTHOR = "opus"
LAT = "Mathlib.Order.Lattice"
DIS = "Mathlib.Order.Disjoint"
NAMES = {
    "b": "|- B = ( Base ` K )",
    "l": "|- .<_ = ( le ` K )",
    "s": "|- .< = ( lt ` K )",
    "j": "|- .\\/ = ( join ` K )",
    "m": "|- ./\\ = ( meet ` K )",
    "z": "|- .0. = ( 0. ` K )",
    "t": "|- .1. = ( 1. ` K )",
}
PH = {
    "kd": "|- ( ph -> K e. DLat )",
    "kc": "|- ( ph -> K e. CLat )",
    "xb": "|- ( ph -> X e. B )",
    "yb": "|- ( ph -> Y e. B )",
    "zb": "|- ( ph -> Z e. B )",
    "wc": "|- ( ph -> W e. B )",
}


def thm(label, lean, module, text, hyps, concl, steps, extra=()):
    """Packs one theorem; `hyps` is a string of short names."""
    hs = []
    for c in hyps.split():
        hs.append((c, NAMES[c] if c in NAMES else PH[c]))
    hs += list(extra)
    if len(steps[-1]) == 3:
        steps = steps[:-1] + [steps[-1] + (concl,)]
    return dict(
        label=label, lean=lean, module=module, text=text,
        hyps=hs, concl=concl, steps=steps,
    )


A2 = "( K e. Lat /\\ X e. B /\\ Y e. B )"
J = "( X .\\/ Y )"
M = "( X ./\\ Y )"
KL0 = ("kl0", "clatl", "", "|- ( K e. CLat -> K e. Lat )")
KL = ("kl", "syl", "kc kl0")
KLD0 = ("kl0", "dlatl", "", "|- ( K e. DLat -> K e. Lat )")
KLD = ("kl", "syl", "kd kl0")

# right_lt_sup.
latnle2 = thm(
    "latnle2", "right__lt__sup", LAT,
    "An element is strictly less than its join with another element iff the "
    "other element is not less than or equal to it.  Compare ~ latnle .",
    "b l s j",
    f"|- ( {A2} -> ( -. X .<_ Y <-> Y .< {J} ) )",
    [
        ("n1", "latnle", "b l s j", "|- ( ( K e. Lat /\\ Y e. B /\\ "
         "X e. B ) -> ( -. X .<_ Y <-> Y .< ( Y .\\/ X ) ) )"),
        ("n2", "3com23", "n1"),
        ("c1", "latjcom", "b j", f"|- ( {A2} -> {J} = ( Y .\\/ X ) )"),
        ("c2", "breq2d", "c1", f"|- ( {A2} -> ( Y .< {J} <-> "
         "Y .< ( Y .\\/ X ) ) )"),
        ("qed", "bitr4d", "n2 c2"),
    ],
)

# inf_lt_right.
latnlemlt2 = thm(
    "latnlemlt2", "inf__lt__right", LAT,
    "The meet of two elements is strictly less than the second one iff the "
    "second one is not less than or equal to the first.  Compare "
    "~ latnlemlt .",
    "b l s m",
    f"|- ( {A2} -> ( -. Y .<_ X <-> {M} .< Y ) )",
    [
        ("n1", "latnlemlt", "b l s m", "|- ( ( K e. Lat /\\ Y e. B /\\ "
         "X e. B ) -> ( -. Y .<_ X <-> ( Y ./\\ X ) .< Y ) )"),
        ("n2", "3com23", "n1"),
        ("c1", "latmcom", "b m", f"|- ( {A2} -> {M} = ( Y ./\\ X ) )"),
        ("c2", "breq1d", "c1", f"|- ( {A2} -> ( {M} .< Y <-> "
         "( Y ./\\ X ) .< Y ) )"),
        ("qed", "bitr4d", "n2 c2"),
    ],
)

NE = [
    ("a1", "latasymb", "b l", f"|- ( {A2} -> ( ( X .<_ Y /\\ Y .<_ X ) "
     "<-> X = Y ) )"),
    ("a2", "necon3bbid", "a1"),
    ("a3", "ianor", "", "|- ( -. ( X .<_ Y /\\ Y .<_ X ) <-> "
     "( -. X .<_ Y \\/ -. Y .<_ X ) )"),
    ("a4", "bitr3di", "a2 a3"),
]

# Ne.lt_sup_or_lt_sup, left_or_right_lt_sup.
latltjorb = thm(
    "latltjorb", "Ne.lt__sup__or__lt__sup", LAT,
    "Two elements are different iff one of them is strictly less than their "
    "join.  Mathlib states the forward direction, also as "
    "left__or__right__lt__sup .",
    "b l s j",
    f"|- ( {A2} -> ( X =/= Y <-> ( X .< {J} \\/ Y .< {J} ) ) )",
    NE + [
        ("b1", "latnle2", "b l s j", f"|- ( {A2} -> ( -. X .<_ Y <-> "
         f"Y .< {J} ) )"),
        ("b2", "latnle", "b l s j", f"|- ( {A2} -> ( -. Y .<_ X <-> "
         f"X .< {J} ) )"),
        ("b3", "orbi12d", "b1 b2"),
        ("b4", "bitrd", "a4 b3"),
        ("b5", "orcom", "", f"|- ( ( Y .< {J} \\/ X .< {J} ) <-> "
         f"( X .< {J} \\/ Y .< {J} ) )"),
        ("qed", "bitrdi", "b4 b5"),
    ],
)

# inf_lt_or_inf_lt, inf_lt_left_or_right.
latmltorb = thm(
    "latmltorb", "inf__lt__or__inf__lt", LAT,
    "Two elements are different iff their meet is strictly less than one of "
    "them.  Mathlib states the forward direction, also as "
    "inf__lt__left__or__right .  This is the dual of ~ latltjorb .",
    "b l s m",
    f"|- ( {A2} -> ( X =/= Y <-> ( {M} .< X \\/ {M} .< Y ) ) )",
    NE + [
        ("b1", "latnlemlt", "b l s m", f"|- ( {A2} -> ( -. X .<_ Y <-> "
         f"{M} .< X ) )"),
        ("b2", "latnlemlt2", "b l s m", f"|- ( {A2} -> ( -. Y .<_ X <-> "
         f"{M} .< Y ) )"),
        ("b3", "orbi12d", "b1 b2"),
        ("qed", "bitrd", "a4 b3"),
    ],
)

C1 = "( K e. CLat /\\ X e. B )"
CB = [
    ("c0", "simpl", "", f"|- ( {C1} -> K e. CLat )"),
    ("cx", "simpr", "", f"|- ( {C1} -> X e. B )"),
    ("cl0", "clatl", "", "|- ( K e. CLat -> K e. Lat )"),
    ("cl", "syl", "c0 cl0"),
]

# disjoint_self.
clatdisjself = thm(
    "clatdisjself", "disjoint__self", DIS,
    "In a complete lattice, an element is disjoint from itself (its meet with "
    "itself is the least element) iff it is the least element.",
    "b m z",
    f"|- ( {C1} -> ( ( X ./\\ X ) = .0. <-> X = .0. ) )",
    CB + [
        ("e1", "latmidm", "b m", f"|- ( ( K e. Lat /\\ X e. B ) -> "
         "( X ./\\ X ) = X )"),
        ("e2", "syl2anc", "cl cx e1"),
        ("qed", "eqeq1d", "e2"),
    ],
)

# codisjoint_self.
clatcodisjself = thm(
    "clatcodisjself", "codisjoint__self", DIS,
    "In a complete lattice, the join of an element with itself is the "
    "greatest element iff the element is the greatest element.  This is the "
    "dual of ~ clatdisjself .",
    "b j t",
    f"|- ( {C1} -> ( ( X .\\/ X ) = .1. <-> X = .1. ) )",
    CB + [
        ("e1", "latjidm", "b j", f"|- ( ( K e. Lat /\\ X e. B ) -> "
         "( X .\\/ X ) = X )"),
        ("e2", "syl2anc", "cl cx e1"),
        ("qed", "eqeq1d", "e2"),
    ],
)

# disjoint_top.
clatdisjm1 = thm(
    "clatdisjm1", "disjoint__top", DIS,
    "In a complete lattice, an element is disjoint from the greatest element "
    "iff it is the least element.",
    "b m z t",
    f"|- ( {C1} -> ( ( X ./\\ .1. ) = .0. <-> X = .0. ) )",
    [
        ("e1", "clatm11", "b m t", f"|- ( {C1} -> ( X ./\\ .1. ) = X )"),
        ("qed", "eqeq1d", "e1"),
    ],
)

# codisjoint_bot.
clatcodisjj0 = thm(
    "clatcodisjj0", "codisjoint__bot", DIS,
    "In a complete lattice, the join of an element with the least element is "
    "the greatest element iff the element is the greatest element.  This is "
    "the dual of ~ clatdisjm1 .",
    "b j z t",
    f"|- ( {C1} -> ( ( X .\\/ .0. ) = .1. <-> X = .1. ) )",
    [
        ("e1", "clatj01", "b j z", f"|- ( {C1} -> ( X .\\/ .0. ) = X )"),
        ("qed", "eqeq1d", "e1"),
    ],
)

# Disjoint.mono.
clatdisjmono = thm(
    "clatdisjmono", "Disjoint.mono", DIS,
    "In a complete lattice, elements below two disjoint elements are "
    "disjoint, where disjoint means that the meet is the least element.",
    "b l m z kc xb yb zb wc",
    "|- ( ph -> ( X ./\\ Z ) = .0. )",
    [
        KL0, KL,
        ("c1", "jca", "xb yb"),
        ("c2", "jca", "zb wc"),
        ("c3", "latmlem12", "b l m", "|- ( ( K e. Lat /\\ ( X e. B /\\ "
         "Y e. B ) /\\ ( Z e. B /\\ W e. B ) ) -> ( ( X .<_ Y /\\ "
         "Z .<_ W ) -> ( X ./\\ Z ) .<_ ( Y ./\\ W ) ) )"),
        ("c4", "syl3anc", "kl c1 c2 c3"),
        ("c5", "mp2and", "h1 h2 c4"),
        ("c6", "breqtrd", "c5 h3"),
        ("c7", "latmcl", "b m", "|- ( ( K e. Lat /\\ X e. B /\\ Z e. B ) "
         "-> ( X ./\\ Z ) e. B )"),
        ("c8", "syl3anc", "kl xb zb c7"),
        ("c9", "clatle0", "b l z", "|- ( ( K e. CLat /\\ ( X ./\\ Z ) e. B "
         ") -> ( ( X ./\\ Z ) .<_ .0. <-> ( X ./\\ Z ) = .0. ) )"),
        ("c10", "syl2anc", "kc c8 c9"),
        ("qed", "mpbid", "c6 c10"),
    ],
    extra=[
        ("h1", "|- ( ph -> X .<_ Y )"),
        ("h2", "|- ( ph -> Z .<_ W )"),
        ("h3", "|- ( ph -> ( Y ./\\ W ) = .0. )"),
    ],
)

# Disjoint.eq_bot_of_le.
clatdisjle0 = thm(
    "clatdisjle0", "Disjoint.eq__bot__of__le", DIS,
    "In a complete lattice, an element that is disjoint from an element "
    "above it is the least element.",
    "b l m z kc xb yb",
    "|- ( ph -> X = .0. )",
    [
        KL0, KL,
        ("c1", "latleeqm1", "b l m", f"|- ( {A2} -> ( X .<_ Y <-> "
         f"{M} = X ) )"),
        ("c2", "syl3anc", "kl xb yb c1"),
        ("c3", "mpbid", "h2 c2"),
        ("qed", "eqtr3d", "c3 h1"),
    ],
    extra=[
        ("h1", f"|- ( ph -> {M} = .0. )"),
        ("h2", "|- ( ph -> X .<_ Y )"),
    ],
)

# Codisjoint.eq_top_of_le.
clatcodisjle1 = thm(
    "clatcodisjle1", "Codisjoint.eq__top__of__le", DIS,
    "In a complete lattice, an element whose join with an element below it "
    "is the greatest element is the greatest element.  This is the dual of "
    "~ clatdisjle0 .",
    "b l j t kc xb yb",
    "|- ( ph -> X = .1. )",
    [
        KL0, KL,
        ("c1", "latleeqj2", "b l j", "|- ( ( K e. Lat /\\ Y e. B /\\ "
         f"X e. B ) -> ( Y .<_ X <-> {J} = X ) )"),
        ("c2", "syl3anc", "kl yb xb c1"),
        ("c3", "mpbid", "h2 c2"),
        ("qed", "eqtr3d", "c3 h1"),
    ],
    extra=[
        ("h1", f"|- ( ph -> {J} = .1. )"),
        ("h2", "|- ( ph -> Y .<_ X )"),
    ],
)

# Disjoint.ne.
clatdisjne = thm(
    "clatdisjne", "Disjoint.ne", DIS,
    "In a complete lattice, an element other than the least element is "
    "different from every element disjoint from it.",
    "b m z kc xb",
    "|- ( ph -> X =/= Y )",
    [
        ("c1", "oveq2", "", "|- ( X = Y -> ( X ./\\ X ) = ( X ./\\ Y ) )"),
        ("c2", "eqeq1d", "c1", "|- ( X = Y -> ( ( X ./\\ X ) = .0. <-> "
         f"{M} = .0. ) )"),
        ("c3", "adantl", "c2", "|- ( ( ph /\\ X = Y ) -> ( ( X ./\\ X ) "
         f"= .0. <-> {M} = .0. ) )"),
        ("c4", "adantr", "h2", f"|- ( ( ph /\\ X = Y ) -> {M} = .0. )"),
        ("c5", "mpbird", "c4 c3"),
        ("c6", "clatdisjself", "b m z", f"|- ( {C1} -> ( ( X ./\\ X ) = "
         ".0. <-> X = .0. ) )"),
        ("c7", "syl2anc", "kc xb c6"),
        ("c8", "adantr", "c7", "|- ( ( ph /\\ X = Y ) -> ( ( X ./\\ X ) = "
         ".0. <-> X = .0. ) )"),
        ("c9", "mpbid", "c5 c8"),
        ("c10", "ex", "c9"),
        ("c11", "necon3d", "c10"),
        ("qed", "mpd", "h1 c11"),
    ],
    extra=[
        ("h1", "|- ( ph -> X =/= .0. )"),
        ("h2", f"|- ( ph -> {M} = .0. )"),
    ],
)

T3 = ("t3", "3jca", "xb yb zb")


def disjj(label, lean, text, lhs, p, q, dref, pv, qv):
    """Disjointness from a join in a distributive lattice."""
    return thm(
        label, lean, DIS, text,
        "b j m z kd kc xb yb zb",
        f"|- ( ph -> ( {lhs} = .0. <-> ( {p} = .0. /\\ {q} = .0. ) ) )",
        [
            KLD0, KLD, T3,
            ("c1", dref, "b j m", "|- ( ( K e. DLat /\\ ( X e. B /\\ "
             f"Y e. B /\\ Z e. B ) ) -> {lhs} = ( {p} .\\/ {q} ) )"),
            ("c2", "syl2anc", "kd t3 c1"),
            ("c3", "eqeq1d", "c2", f"|- ( ph -> ( {lhs} = .0. <-> "
             f"( {p} .\\/ {q} ) = .0. ) )"),
            ("p0", "latmcl", "b m", f"|- ( ( K e. Lat /\\ {pv[0]} e. B /\\ "
             f"{pv[1]} e. B ) -> {p} e. B )"),
            ("p1", "syl3anc", f"kl {pv[0].lower()}b {pv[1].lower()}b p0"),
            ("q0", "latmcl", "b m", f"|- ( ( K e. Lat /\\ {qv[0]} e. B /\\ "
             f"{qv[1]} e. B ) -> {q} e. B )"),
            ("q1", "syl3anc", f"kl {qv[0].lower()}b {qv[1].lower()}b q0"),
            ("c4", "clatjeq0", "b j z", f"|- ( ( K e. CLat /\\ {p} e. B /\\ "
             f"{q} e. B ) -> ( ( {p} .\\/ {q} ) = .0. <-> ( {p} = .0. /\\ "
             f"{q} = .0. ) ) )"),
            ("c5", "syl3anc", "kc p1 q1 c4"),
            ("qed", "bitrd", "c3 c5"),
        ],
    )


DTXT = ("  Here a complete distributive lattice stands in for the bounded "
        "distributive lattice of Mathlib.")
# disjoint_sup_left.
dlatdisjjl = disjj(
    "dlatdisjjl", "disjoint__sup__left",
    "A join is disjoint from an element iff both joined elements are."
    + DTXT,
    "( ( X .\\/ Y ) ./\\ Z )", "( X ./\\ Z )", "( Y ./\\ Z )", "dlatmjdir",
    "XZ", "YZ",
)
# disjoint_sup_right.
dlatdisjjr = disjj(
    "dlatdisjjr", "disjoint__sup__right",
    "An element is disjoint from a join iff it is disjoint from both joined "
    "elements." + DTXT,
    "( X ./\\ ( Y .\\/ Z ) )", "( X ./\\ Y )", "( X ./\\ Z )", "dlatmjdi",
    "XY", "XZ",
)

# Disjoint.left_le_of_le_sup_right.
P = "( X ./\\ Y )"
Q = "( X ./\\ Z )"
JYZ = "( Y .\\/ Z )"
dlatdisjlej = thm(
    "dlatdisjlej", "Disjoint.left__le__of__le__sup__right", DIS,
    "An element below a join and disjoint from the second joined element is "
    "below the first one." + DTXT,
    "b l j m z kd kc xb yb zb",
    "|- ( ph -> X .<_ Y )",
    [
        KLD0, KLD, T3,
        ("j0", "latjcl", "b j", f"|- ( ( K e. Lat /\\ Y e. B /\\ Z e. B ) "
         f"-> {JYZ} e. B )"),
        ("j1", "syl3anc", "kl yb zb j0"),
        ("e0", "latleeqm1", "b l m", f"|- ( ( K e. Lat /\\ X e. B /\\ "
         f"{JYZ} e. B ) -> ( X .<_ {JYZ} <-> ( X ./\\ {JYZ} ) = X ) )"),
        ("e1", "syl3anc", "kl xb j1 e0"),
        ("e2", "mpbid", "h1 e1"),
        ("e3", "dlatmjdi", "b j m", "|- ( ( K e. DLat /\\ ( X e. B /\\ "
         f"Y e. B /\\ Z e. B ) ) -> ( X ./\\ {JYZ} ) = ( {P} .\\/ {Q} ) )"),
        ("e4", "syl2anc", "kd t3 e3"),
        ("e5", "eqtr3d", "e2 e4"),
        ("e6", "oveq2d", "h2", f"|- ( ph -> ( {P} .\\/ {Q} ) = "
         f"( {P} .\\/ .0. ) )"),
        ("p0", "latmcl", "b m", f"|- ( {A2} -> {P} e. B )"),
        ("p1", "syl3anc", "kl xb yb p0"),
        ("e7", "clatj01", "b j z", f"|- ( ( K e. CLat /\\ {P} e. B ) -> "
         f"( {P} .\\/ .0. ) = {P} )"),
        ("e8", "syl2anc", "kc p1 e7"),
        ("e9", "3eqtrd", "e5 e6 e8"),
        ("f0", "latmle2", "b l m", f"|- ( {A2} -> {P} .<_ Y )"),
        ("f1", "syl3anc", "kl xb yb f0"),
        ("qed", "eqbrtrd", "e9 f1"),
    ],
    extra=[
        ("h1", f"|- ( ph -> X .<_ {JYZ} )"),
        ("h2", f"|- ( ph -> {Q} = .0. )"),
    ],
)

# Codisjoint.left_le_of_le_inf_right.
dlatcodisjle = thm(
    "dlatcodisjle", "Codisjoint.left__le__of__le__inf__right", DIS,
    "An element whose meet with a second element is below a third element, "
    "where the second and third elements join to the greatest element, is "
    "below the third element." + DTXT,
    "b l j m t kd kc xb yb zb",
    "|- ( ph -> X .<_ Z )",
    [
        KLD0, KLD, T3,
        ("e1", "clatm11", "b m t", f"|- ( ( K e. CLat /\\ X e. B ) -> "
         "( X ./\\ .1. ) = X )"),
        ("e2", "syl2anc", "kc xb e1"),
        ("e3", "oveq2d", "h2", f"|- ( ph -> ( X ./\\ {JYZ} ) = "
         "( X ./\\ .1. ) )"),
        ("e4", "eqtrd", "e3 e2"),
        ("e5", "dlatmjdi", "b j m", "|- ( ( K e. DLat /\\ ( X e. B /\\ "
         f"Y e. B /\\ Z e. B ) ) -> ( X ./\\ {JYZ} ) = ( {P} .\\/ {Q} ) )"),
        ("e6", "syl2anc", "kd t3 e5"),
        ("e7", "eqtr3d", "e4 e6"),
        ("p0", "latmcl", "b m", f"|- ( {A2} -> {P} e. B )"),
        ("p1", "syl3anc", "kl xb yb p0"),
        ("q0", "latmcl", "b m", "|- ( ( K e. Lat /\\ X e. B /\\ Z e. B ) "
         f"-> {Q} e. B )"),
        ("q1", "syl3anc", "kl xb zb q0"),
        ("f0", "latmle2", "b l m", "|- ( ( K e. Lat /\\ X e. B /\\ "
         f"Z e. B ) -> {Q} .<_ Z )"),
        ("f1", "syl3anc", "kl xb zb f0"),
        ("f2", "3jca", "p1 q1 zb"),
        ("f3", "latjle12", "b l j", f"|- ( ( K e. Lat /\\ ( {P} e. B /\\ "
         f"{Q} e. B /\\ Z e. B ) ) -> ( ( {P} .<_ Z /\\ {Q} .<_ Z ) <-> "
         f"( {P} .\\/ {Q} ) .<_ Z ) )"),
        ("f4", "syl2anc", "kl f2 f3"),
        ("f5", "jca", "h1 f1"),
        ("f6", "mpbid", "f5 f4"),
        ("qed", "eqbrtrd", "e7 f6"),
    ],
    extra=[
        ("h1", f"|- ( ph -> {P} .<_ Z )"),
        ("h2", f"|- ( ph -> {JYZ} = .1. )"),
    ],
)

# Disjoint.le_of_codisjoint.
dlatdisjcodisj = thm(
    "dlatdisjcodisj", "Disjoint.le__of__codisjoint", DIS,
    "An element disjoint from a second element is below every element whose "
    "join with the second element is the greatest element." + DTXT,
    "b l j m z t kd kc xb yb zb",
    "|- ( ph -> X .<_ Z )",
    [
        ("c1", "clat0le", "b l z", "|- ( ( K e. CLat /\\ Z e. B ) -> "
         ".0. .<_ Z )"),
        ("c2", "syl2anc", "kc zb c1"),
        ("c3", "eqbrtrd", "h1 c2"),
        ("qed", "dlatcodisjle", "b l j m t kd kc xb yb zb c3 h2"),
    ],
    extra=[
        ("h1", f"|- ( ph -> {P} = .0. )"),
        ("h2", f"|- ( ph -> {JYZ} = .1. )"),
    ],
)

# IsCompl.left_unique.
CTXT = ("  Complements are written with a meet equal to the least element "
        "and a join equal to the greatest element." + DTXT)
dlatcompluni = thm(
    "dlatcompluni", "IsCompl.left__unique", DIS,
    "Two complements of the same element are equal." + CTXT,
    "b j m z t kd xb yb zb",
    "|- ( ph -> X = Y )",
    [
        ("c1", "eqtr4d", "h1 h3", "|- ( ph -> ( X ./\\ Z ) = "
         "( Y ./\\ Z ) )"),
        ("c2", "eqtr4d", "h2 h4", "|- ( ph -> ( X .\\/ Z ) = "
         "( Y .\\/ Z ) )"),
        ("c3", "jca", "c1 c2"),
        ("t3", "3jca", "zb xb yb"),
        ("c4", "dlatcan", "b j m", "|- ( ( K e. DLat /\\ ( Z e. B /\\ "
         "X e. B /\\ Y e. B ) ) -> ( ( ( X ./\\ Z ) = ( Y ./\\ Z ) /\\ "
         "( X .\\/ Z ) = ( Y .\\/ Z ) ) -> X = Y ) )"),
        ("c5", "syl2anc", "kd t3 c4"),
        ("qed", "mpd", "c3 c5"),
    ],
    extra=[
        ("h1", "|- ( ph -> ( X ./\\ Z ) = .0. )"),
        ("h2", "|- ( ph -> ( X .\\/ Z ) = .1. )"),
        ("h3", "|- ( ph -> ( Y ./\\ Z ) = .0. )"),
        ("h4", "|- ( ph -> ( Y .\\/ Z ) = .1. )"),
    ],
)

# IsCompl.right_unique.
dlatcomplun = thm(
    "dlatcomplun", "IsCompl.right__unique", DIS,
    "An element has at most one complement." + CTXT,
    "b j m z t kd xb yb zb",
    "|- ( ph -> Y = Z )",
    [
        KLD0, KLD,
        ("m1", "latmcom", "b m", "|- ( ( K e. Lat /\\ Y e. B /\\ X e. B ) "
         f"-> ( Y ./\\ X ) = {P} )"),
        ("m2", "syl3anc", "kl yb xb m1"),
        ("m3", "latmcom", "b m", "|- ( ( K e. Lat /\\ Z e. B /\\ X e. B ) "
         f"-> ( Z ./\\ X ) = {Q} )"),
        ("m4", "syl3anc", "kl zb xb m3"),
        ("m5", "eqtr4d", "h1 h3", f"|- ( ph -> {P} = {Q} )"),
        ("m6", "3eqtr4d", "m5 m2 m4"),
        ("j1", "latjcom", "b j", "|- ( ( K e. Lat /\\ Y e. B /\\ X e. B ) "
         f"-> ( Y .\\/ X ) = {J} )"),
        ("j2", "syl3anc", "kl yb xb j1"),
        ("j3", "latjcom", "b j", "|- ( ( K e. Lat /\\ Z e. B /\\ X e. B ) "
         "-> ( Z .\\/ X ) = ( X .\\/ Z ) )"),
        ("j4", "syl3anc", "kl zb xb j3"),
        ("j5", "eqtr4d", "h2 h4", f"|- ( ph -> {J} = ( X .\\/ Z ) )"),
        ("j6", "3eqtr4d", "j5 j2 j4"),
        ("c3", "jca", "m6 j6"),
        T3,
        ("c4", "dlatcan", "b j m", "|- ( ( K e. DLat /\\ ( X e. B /\\ "
         "Y e. B /\\ Z e. B ) ) -> ( ( ( Y ./\\ X ) = ( Z ./\\ X ) /\\ "
         "( Y .\\/ X ) = ( Z .\\/ X ) ) -> Y = Z ) )"),
        ("c5", "syl2anc", "kd t3 c4"),
        ("qed", "mpd", "c3 c5"),
    ],
    extra=[
        ("h1", f"|- ( ph -> {P} = .0. )"),
        ("h2", f"|- ( ph -> {J} = .1. )"),
        ("h3", f"|- ( ph -> {Q} = .0. )"),
        ("h4", "|- ( ph -> ( X .\\/ Z ) = .1. )"),
    ],
)

# IsCompl.inf_left_eq_bot_iff.
S1 = f"( ph /\\ {P} = .0. )"
S2 = "( ph /\\ X .<_ Z )"
YZ = "( Y ./\\ Z )"
dlatcomplmeq0 = thm(
    "dlatcomplmeq0", "IsCompl.inf__left__eq__bot__iff", DIS,
    "An element is disjoint from a second element iff it is below the "
    "complement of the second element." + CTXT,
    "b l j m z t kd kc xb yb zb",
    f"|- ( ph -> ( {P} = .0. <-> X .<_ Z ) )",
    [
        ("a1", "adantr", "kd", f"|- ( {S1} -> K e. DLat )"),
        ("a2", "adantr", "kc", f"|- ( {S1} -> K e. CLat )"),
        ("a3", "adantr", "xb", f"|- ( {S1} -> X e. B )"),
        ("a4", "adantr", "yb", f"|- ( {S1} -> Y e. B )"),
        ("a5", "adantr", "zb", f"|- ( {S1} -> Z e. B )"),
        ("a6", "simpr", "", f"|- ( {S1} -> {P} = .0. )"),
        ("a7", "adantr", "h2", f"|- ( {S1} -> {JYZ} = .1. )"),
        ("a8", "dlatdisjcodisj", "b l j m z t a1 a2 a3 a4 a5 a6 a7"),
        ("a9", "ex", "a8"),
        KLD0, KLD,
        ("r1", "latmcom", "b m", "|- ( ( K e. Lat /\\ Z e. B /\\ Y e. B ) "
         f"-> ( Z ./\\ Y ) = {YZ} )"),
        ("r2", "syl3anc", "kl zb yb r1"),
        ("r3", "eqtrd", "r2 h1"),
        ("r4", "latref", "b l", "|- ( ( K e. Lat /\\ Y e. B ) -> "
         "Y .<_ Y )"),
        ("r5", "syl2anc", "kl yb r4"),
        ("b1", "adantr", "kc", f"|- ( {S2} -> K e. CLat )"),
        ("b2", "adantr", "xb", f"|- ( {S2} -> X e. B )"),
        ("b3", "adantr", "zb", f"|- ( {S2} -> Z e. B )"),
        ("b4", "adantr", "yb", f"|- ( {S2} -> Y e. B )"),
        ("b5", "simpr", "", f"|- ( {S2} -> X .<_ Z )"),
        ("b6", "adantr", "r5", f"|- ( {S2} -> Y .<_ Y )"),
        ("b7", "adantr", "r3", f"|- ( {S2} -> ( Z ./\\ Y ) = .0. )"),
        ("b8", "clatdisjmono", "b l m z b1 b2 b3 b4 b4 b5 b6 b7"),
        ("b9", "ex", "b8"),
        ("qed", "impbid", "a9 b9"),
    ],
    extra=[
        ("h1", f"|- ( ph -> {YZ} = .0. )"),
        ("h2", f"|- ( ph -> {JYZ} = .1. )"),
    ],
)

ALL = [
    latnle2, latnlemlt2, latltjorb, latmltorb, clatdisjself, clatcodisjself,
    clatdisjm1, clatcodisjj0, clatdisjmono, clatdisjle0, clatcodisjle1,
    clatdisjne, dlatdisjjl, dlatdisjjr, dlatdisjlej, dlatcodisjle,
    dlatdisjcodisj, dlatcompluni, dlatcomplun, dlatcomplmeq0,
]
