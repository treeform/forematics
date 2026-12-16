"""Second batch of lattice theorems ported from Lean's Mathlib."""
from theorems import HB, HL, HJ, HM, closure

T = "( K e. Lat /\\ X e. B /\\ Y e. B )"
E = "( K e. Lat /\\ ( X e. B /\\ Y e. B /\\ Z e. B ) )"
JN = ".\\/"
MT = "./\\"
DEFS = "Mathlib.Order.Defs.Lattice"
LAT = "Mathlib.Order.Lattice"


def use3(name, ref, hyp, facts, a, b, concl):
    """Applies a three antecedent lattice lemma to known facts."""
    return [
        (name + "i", ref, hyp,
         f"|- ( ( K e. Lat /\\ {a} e. B /\\ {b} e. B ) -> {concl} )"),
        (name, "syl3anc", f"{facts} {name}i"),
    ]


def use13(name, ref, hyp, facts, a, b, c, concl):
    """Applies a one plus three antecedent lattice lemma to known facts."""
    return [
        (name + "i", ref, hyp, f"|- ( ( K e. Lat /\\ ( {a} e. B /\\ "
         f"{b} e. B /\\ {c} e. B ) ) -> {concl} )"),
        (name, "syl13anc", f"{facts} {name}i"),
    ]


TSTART = [
    ("k", "simp1", "", f"|- ( {T} -> K e. Lat )"),
    ("x", "simp2", "", f"|- ( {T} -> X e. B )"),
    ("y", "simp3", "", f"|- ( {T} -> Y e. B )"),
]
ESTART = [
    ("k", "simpl", "", f"|- ( {E} -> K e. Lat )"),
    ("x", "simpr1", "", f"|- ( {E} -> X e. B )"),
    ("y", "simpr2", "", f"|- ( {E} -> Y e. B )"),
    ("z", "simpr3", "", f"|- ( {E} -> Z e. B )"),
]

latmlej = dict(
    label="latmlej", lean="inf__le__sup", module=DEFS,
    text="In a lattice, the meet of two elements is less than or equal "
    "to their join.",
    hyps=[("b", HB), ("l", HL), ("j", HJ), ("m", HM)],
    concl=f"|- ( {T} -> ( X ./\\ Y ) .<_ ( X .\\/ Y ) )",
    steps=TSTART
    + closure("mc", "latmcl", "b m", "k", "x", "y", "X", "Y", MT)
    + closure("jc", "latjcl", "b j", "k", "x", "y", "X", "Y", JN)
    + [
        ("a3", "latmle1", "b l m", f"|- ( {T} -> ( X ./\\ Y ) .<_ X )"),
        ("a1", "latlej1", "b l j", f"|- ( {T} -> X .<_ ( X .\\/ Y ) )"),
        ("qed", "lattrd", "b l k mc x jc a3 a1"),
    ],
)


def idem(label, lean, word, op, ass, idm, hyp, left):
    """Builds an absorption of a repeated operand."""
    if left:
        lhs = f"( X {op} ( X {op} Y ) )"
        mid = f"( ( X {op} X ) {op} Y )"
        steps = use13(
            "as", ass, hyp, "k x x y", "X", "X", "Y", f"{mid} = {lhs}"
        ) + [
            ("idi", idm, hyp,
             f"|- ( ( K e. Lat /\\ X e. B ) -> ( X {op} X ) = X )"),
            ("id", "syl2anc", "k x idi"),
            ("o", "oveq1d", "id", f"|- ( {T} -> {mid} = ( X {op} Y ) )"),
            ("qed", "eqtr3d", "as o"),
        ]
    else:
        lhs = f"( ( X {op} Y ) {op} Y )"
        mid = f"( X {op} ( Y {op} Y ) )"
        steps = use13(
            "as", ass, hyp, "k x y y", "X", "Y", "Y", f"{lhs} = {mid}"
        ) + [
            ("idi", idm, hyp,
             f"|- ( ( K e. Lat /\\ Y e. B ) -> ( Y {op} Y ) = Y )"),
            ("id", "syl2anc", "k y idi"),
            ("o", "oveq2d", "id", f"|- ( {T} -> {mid} = ( X {op} Y ) )"),
            ("qed", "eqtrd", "as o"),
        ]
    side = "left" if left else "right"
    return dict(
        label=label, lean=lean, module=DEFS,
        text=f"In a lattice, a {word} absorbs a repeated operand on the "
        f"{side}.",
        hyps=[("b", HB), (hyp.split()[1], HJ if op == JN else HM)],
        concl=f"|- ( {T} -> {lhs} = ( X {op} Y ) )",
        steps=TSTART + steps,
    )


latjlidm = idem("latjlidm", "sup__left__idem", "join", JN,
                "latjass", "latjidm", "b j", True)
latjridm = idem("latjridm", "sup__right__idem", "join", JN,
                "latjass", "latjidm", "b j", False)
latmlidm = idem("latmlidm", "inf__left__idem", "meet", MT,
                "latmass", "latmidm", "b m", True)
latmridm = idem("latmridm", "inf__right__idem", "meet", MT,
                "latmass", "latmidm", "b m", False)

YZ = "( Y ./\\ Z )"
LHS = f"( X .\\/ {YZ} )"
XY = "( X .\\/ Y )"
XZ = "( X .\\/ Z )"
latjledi = dict(
    label="latjledi", lean="sup__inf__le", module=DEFS,
    text="In a lattice, an ordering law for the join of an element with "
    "a meet.  This is the half of the distributive law ~ dlatjmdi that "
    "holds in every lattice, compare ~ latledi .",
    hyps=[("b", HB), ("l", HL), ("j", HJ), ("m", HM)],
    concl=f"|- ( {E} -> {LHS} .<_ ( {XY} ./\\ {XZ} ) )",
    steps=ESTART
    + closure("yz", "latmcl", "b m", "k", "y", "z", "Y", "Z", MT)
    + closure("xy", "latjcl", "b j", "k", "x", "y", "X", "Y", JN)
    + closure("xz", "latjcl", "b j", "k", "x", "z", "X", "Z", JN)
    + closure("lc", "latjcl", "b j", "k", "x", "yz", "X", YZ, JN)
    + use3("l1", "latmle1", "b l m", "k y z", "Y", "Z", f"{YZ} .<_ Y")
    + use3("l2", "latmle2", "b l m", "k y z", "Y", "Z", f"{YZ} .<_ Z")
    + use13("m1s", "latjlej2", "b l j", "k yz y x", YZ, "Y", "X",
            f"( {YZ} .<_ Y -> {LHS} .<_ {XY} )")
    + [("m1", "mpd", "l1 m1s")]
    + use13("m2s", "latjlej2", "b l j", "k yz z x", YZ, "Z", "X",
            f"( {YZ} .<_ Z -> {LHS} .<_ {XZ} )")
    + [("m2", "mpd", "l2 m2s")]
    + use13("cs", "latlem12", "b l m", "k lc xy xz", LHS, XY, XZ,
            f"( ( {LHS} .<_ {XY} /\\ {LHS} .<_ {XZ} ) <-> "
            f"{LHS} .<_ ( {XY} ./\\ {XZ} ) )")
    + [("qed", "mpbi2and", "m1 m2 cs")],
)


def congr(label, lean, text, op, cl, hcl, bound, hbound, glb, a, b,
          h5, h6, first):
    """Builds a congruence law from two ordering hypotheses."""
    ab = {"X": "2", "Y": "3", "Z": "4"}
    l1, l2 = a
    r1, r2 = b
    lhs = f"( {l1} {op} {l2} )"
    rhs = f"( {r1} {op} {r2} )"
    steps = closure("lc", cl, hcl, "1", ab[l1], ab[l2], l1, l2, op)
    steps += closure("rc", cl, hcl, "1", ab[r1], ab[r2], r1, r2, op)
    hyp = "b l j" if op == JN else "b l m"

    def half(name, src, dst, s1, s2, d1, d2, given):
        shared = s1 if first else s2
        if op == JN:
            fact = f"{shared} .<_ {dst}"
            other = s2 if first else s1
            parts = (f"{s1} .<_ {dst}", f"{s2} .<_ {dst}")
            out = use3(name + "a", bound, hbound, f"1 {ab[d1]} {ab[d2]}",
                       d1, d2, fact)
            out += use13(
                name + "c", glb, hyp,
                f"1 {ab[s1]} {ab[s2]} {'rc' if dst == rhs else 'lc'}",
                s1, s2, dst,
                f"( ( {parts[0]} /\\ {parts[1]} ) <-> {src} .<_ {dst} )",
            )
        else:
            fact = f"{src} .<_ {shared}"
            parts = (f"{src} .<_ {d1}", f"{src} .<_ {d2}")
            out = use3(name + "a", bound, hbound, f"1 {ab[s1]} {ab[s2]}",
                       s1, s2, fact)
            out += use13(
                name + "c", glb, hyp,
                f"{'1 lc' if src == lhs else '1 rc'} {ab[d1]} {ab[d2]}",
                src, d1, d2,
                f"( ( {parts[0]} /\\ {parts[1]} ) <-> {src} .<_ {dst} )",
            )
        order = f"{name}a {given}" if first else f"{given} {name}a"
        out.append((name, "mpbi2and", f"{order} {name}c"))
        return out

    g1, g2 = ("5", "6") if op == JN else ("6", "5")
    steps += half("p", lhs, rhs, l1, l2, r1, r2, g1)
    steps += half("q", rhs, lhs, r1, r2, l1, l2, g2)
    steps.append(("qed", "latasymd", "b l 1 lc rc p q"))
    return dict(
        label=label, lean=lean, module=LAT, text=text,
        hyps=[
            ("b", HB), ("l", HL),
            ("j", HJ) if op == JN else ("m", HM),
            ("1", "|- ( ph -> K e. Lat )"),
            ("2", "|- ( ph -> X e. B )"),
            ("3", "|- ( ph -> Y e. B )"),
            ("4", "|- ( ph -> Z e. B )"),
            ("5", f"|- ( ph -> {h5} )"),
            ("6", f"|- ( ph -> {h6} )"),
        ],
        concl=f"|- ( ph -> {lhs} = {rhs} )",
        steps=steps,
    )


latjcongld = congr(
    "latjcongld", "sup__congr__left",
    "Two joins with the same left operand are equal if each right "
    "operand is less than or equal to the other join (deduction form).",
    JN, "latjcl", "b j", "latlej1", "b l j", "latjle12",
    ("X", "Y"), ("X", "Z"),
    "Y .<_ ( X .\\/ Z )", "Z .<_ ( X .\\/ Y )", True,
)
latjcongrd = congr(
    "latjcongrd", "sup__congr__right",
    "Two joins with the same right operand are equal if each left "
    "operand is less than or equal to the other join (deduction form).",
    JN, "latjcl", "b j", "latlej2", "b l j", "latjle12",
    ("X", "Z"), ("Y", "Z"),
    "X .<_ ( Y .\\/ Z )", "Y .<_ ( X .\\/ Z )", False,
)
latmcongld = congr(
    "latmcongld", "inf__congr__left",
    "Two meets with the same left operand are equal if each meet is "
    "less than or equal to the right operand of the other (deduction "
    "form).",
    MT, "latmcl", "b m", "latmle1", "b l m", "latlem12",
    ("X", "Y"), ("X", "Z"),
    "( X ./\\ Z ) .<_ Y", "( X ./\\ Y ) .<_ Z", True,
)
latmcongrd = congr(
    "latmcongrd", "inf__congr__right",
    "Two meets with the same right operand are equal if each meet is "
    "less than or equal to the left operand of the other (deduction "
    "form).",
    MT, "latmcl", "b m", "latmle2", "b l m", "latlem12",
    ("X", "Z"), ("Y", "Z"),
    "( Y ./\\ Z ) .<_ X", "( X ./\\ Z ) .<_ Y", False,
)

M = "( X ./\\ Y )"
J = "( X .\\/ Y )"
U = f"( {T} /\\ ( X = Z /\\ Y = Z ) )"
W = f"( {T} /\\ ( {M} = Z /\\ {J} = Z ) )"
latmjeq = dict(
    label="latmjeq", lean="inf__eq__and__sup__eq__iff", module=LAT,
    text="In a lattice, the meet and the join of two elements are both "
    "equal to the same class iff both elements are equal to it.",
    hyps=[("b", HB), ("j", HJ), ("m", HM)],
    concl=f"|- ( {T} -> ( ( {M} = Z /\\ {J} = Z ) <-> "
    "( X = Z /\\ Y = Z ) ) )",
    steps=[
        ("mii", "latmidm", "b m",
         "|- ( ( K e. Lat /\\ X e. B ) -> ( X ./\\ X ) = X )"),
        ("mi", "3adant3", "mii", f"|- ( {T} -> ( X ./\\ X ) = X )"),
        ("jii", "latjidm", "b j",
         "|- ( ( K e. Lat /\\ X e. B ) -> ( X .\\/ X ) = X )"),
        ("ji", "3adant3", "jii", f"|- ( {T} -> ( X .\\/ X ) = X )"),
        ("f1", "simprl", "", f"|- ( {W} -> {M} = Z )"),
        ("f2", "simprr", "", f"|- ( {W} -> {J} = Z )"),
        ("f3", "eqtr4d", "f1 f2"),
        ("f4", "latmeqj", "b j m",
         f"|- ( {T} -> ( {M} = {J} <-> X = Y ) )"),
        ("f5", "adantr", "f4",
         f"|- ( {W} -> ( {M} = {J} <-> X = Y ) )"),
        ("f6", "mpbid", "f3 f5"),
        ("f7", "oveq2d", "f6", f"|- ( {W} -> ( X ./\\ X ) = {M} )"),
        ("f8", "adantr", "mi", f"|- ( {W} -> ( X ./\\ X ) = X )"),
        ("f9", "eqtr3d", "f8 f7"),
        ("f10", "eqtrd", "f9 f1"),
        ("f11", "eqtr3d", "f6 f10"),
        ("f12", "jca", "f10 f11"),
        ("f13", "ex", "f12"),
        ("r1", "simprl", "", f"|- ( {U} -> X = Z )"),
        ("r2", "simprr", "", f"|- ( {U} -> Y = Z )"),
        ("r3", "eqtr4d", "r1 r2"),
        ("r4", "oveq2d", "r3", f"|- ( {U} -> ( X ./\\ X ) = {M} )"),
        ("r5", "adantr", "mi", f"|- ( {U} -> ( X ./\\ X ) = X )"),
        ("r6", "eqtr3d", "r4 r5"),
        ("r7", "eqtrd", "r6 r1"),
        ("r8", "oveq2d", "r3", f"|- ( {U} -> ( X .\\/ X ) = {J} )"),
        ("r9", "adantr", "ji", f"|- ( {U} -> ( X .\\/ X ) = X )"),
        ("r10", "eqtr3d", "r8 r9"),
        ("r11", "eqtrd", "r10 r1"),
        ("r12", "jca", "r7 r11"),
        ("r13", "ex", "r12"),
        ("qed", "impbid", "f13 r13"),
    ],
)

ALL = [
    latmlej, latjlidm, latjridm, latmlidm, latmridm, latjledi,
    latjcongld, latjcongrd, latmcongld, latmcongrd, latmjeq,
]
