"""Irreducible ring elements, from Mathlib.

set.mm's ` ( Irred `` R ) ` is Mathlib's Irreducible: a non-unit whose
factorizations have a unit factor.  set.mm's ` ( ||r `` R ) ` means
` E. z e. B ( z .x. X ) = Y ` , a left multiple, which is Mathlib's RightDvd.
Each statement keeps Mathlib's form with ` .|| ` in place of the divisibility
and is stated for a ring when that holds for left multiples, and for a
commutative ring otherwise.
"""
AUTHOR = "opus"
IDEFS = "Mathlib.Algebra.Group.Irreducible.Defs"
ILEM = "Mathlib.Algebra.Group.Irreducible.Lemmas"
PDEFS = "Mathlib.Algebra.Prime.Defs"
HYPS = {
    "i": "|- I = ( Irred ` R )",
    "b": "|- B = ( Base ` R )",
    "un": "|- U = ( Unit ` R )",
    "t": "|- .x. = ( .r ` R )",
    "u": "|- .1. = ( 1r ` R )",
    "0": "|- .0. = ( 0g ` R )",
    "d": "|- .|| = ( ||r ` R )",
}

# Internal stand-ins for classes that do not occur in a statement.
UN = "( Unit ` R )"
INV = "( invr ` R )"


def thm(label, lean, module, text, hyps, concl, steps, dvlines=()):
    """Packs one theorem in closed form."""
    out = dict(
        label=label, lean=lean, module=module, text=text,
        hyps=[(h, HYPS[h]) for h in hyps.split()],
        concl=concl, steps=steps,
    )
    if dvlines:
        out["dvlines"] = list(dvlines)
    return out


def eqid(name, cls):
    """Supplies a definition hypothesis by reflexivity."""
    return [(name, "eqid", "", f"|- {cls} = {cls}")]


# not_irreducible_one.
irred1 = thm(
    "irred1", "not__irreducible__one", IDEFS,
    "The unity of a ring is not irreducible.  Compare ~ irredn1 .",
    "i u", "|- ( R e. Ring -> -. .1. e. I )",
    eqid("un", UN) + [
        ("a", "1unit", "un u", f"|- ( R e. Ring -> .1. e. {UN} )"),
        ("b0", "irrednu", "i un", f"|- ( .1. e. I -> -. .1. e. {UN} )"),
        ("b", "con2i", "b0"),
        ("qed", "syl", "a b"),
    ],
)

# not_irreducible_zero.
irred0 = thm(
    "irred0", "not__irreducible__zero", PDEFS,
    "The zero of a ring is not irreducible.  Compare ~ irredn0 .",
    "i 0", "|- ( R e. Ring -> -. .0. e. I )",
    [
        ("a0", "irredn0", "i 0",
         "|- ( ( R e. Ring /\\ .0. e. I ) -> .0. =/= .0. )"),
        ("a", "ex", "a0"),
        ("n", "neirr", "", "|- -. .0. =/= .0."),
        ("qed", "mtoi", "n a"),
    ],
)

# irreducible_isUnit_mul.
A = "( R e. Ring /\\ X e. U /\\ Y e. B )"
F = f"( {A} /\\ ( X .x. Y ) e. I )"
G = f"( {A} /\\ Y e. I )"
irredlmulb = thm(
    "irredlmulb", "irreducible__isUnit__mul", ILEM,
    "Multiplying on the left by a unit does not change irreducibility.  "
    "Compare ~ irredlmul .",
    "i b un t", f"|- ( {A} -> ( ( X .x. Y ) e. I <-> Y e. I ) )",
    eqid("iv", INV) + [
        ("fr", "simpl1", "", f"|- ( {F} -> R e. Ring )"),
        ("fu", "simpl2", "", f"|- ( {F} -> X e. U )"),
        ("fy", "simpl3", "", f"|- ( {F} -> Y e. B )"),
        ("fh", "simpr", "", f"|- ( {F} -> ( X .x. Y ) e. I )"),
        ("iu0", "unitinvcl", "un iv",
         f"|- ( ( R e. Ring /\\ X e. U ) -> ( {INV} ` X ) e. U )"),
        ("iu", "syl2anc", "fr fu iu0"),
        ("l0", "irredlmul", "i un t",
         f"|- ( ( R e. Ring /\\ ( {INV} ` X ) e. U /\\ "
         f"( X .x. Y ) e. I ) -> "
         f"( ( {INV} ` X ) .x. ( X .x. Y ) ) e. I )"),
        ("l", "syl3anc", "fr iu fh l0"),
        ("c", "unitasscan3", "b t un iv fr fu fy"),
        ("fw", "eqeltrrd", "c l"),
        ("gr", "simpl1", "", f"|- ( {G} -> R e. Ring )"),
        ("gu", "simpl2", "", f"|- ( {G} -> X e. U )"),
        ("gh", "simpr", "", f"|- ( {G} -> Y e. I )"),
        ("m0", "irredlmul", "i un t",
         "|- ( ( R e. Ring /\\ X e. U /\\ Y e. I ) -> ( X .x. Y ) e. I )"),
        ("bw", "syl3anc", "gr gu gh m0"),
        ("qed", "impbida", "fw bw"),
    ],
)

# irreducible_mul_isUnit.
F = f"( {A} /\\ ( Y .x. X ) e. I )"
irredrmulb = thm(
    "irredrmulb", "irreducible__mul__isUnit", ILEM,
    "Multiplying on the right by a unit does not change irreducibility.  "
    "Compare ~ irredrmul .",
    "i b un t", f"|- ( {A} -> ( ( Y .x. X ) e. I <-> Y e. I ) )",
    eqid("iv", INV) + [
        ("fr", "simpl1", "", f"|- ( {F} -> R e. Ring )"),
        ("fu", "simpl2", "", f"|- ( {F} -> X e. U )"),
        ("fy", "simpl3", "", f"|- ( {F} -> Y e. B )"),
        ("fh", "simpr", "", f"|- ( {F} -> ( Y .x. X ) e. I )"),
        ("iu0", "unitinvcl", "un iv",
         f"|- ( ( R e. Ring /\\ X e. U ) -> ( {INV} ` X ) e. U )"),
        ("iu", "syl2anc", "fr fu iu0"),
        ("l0", "irredrmul", "i un t",
         f"|- ( ( R e. Ring /\\ ( Y .x. X ) e. I /\\ "
         f"( {INV} ` X ) e. U ) -> "
         f"( ( Y .x. X ) .x. ( {INV} ` X ) ) e. I )"),
        ("l", "syl3anc", "fr fh iu l0"),
        ("c", "unitasscan4", "b t un iv fr fu fy"),
        ("fw", "eqeltrrd", "c l"),
        ("gr", "simpl1", "", f"|- ( {G} -> R e. Ring )"),
        ("gu", "simpl2", "", f"|- ( {G} -> X e. U )"),
        ("gh", "simpr", "", f"|- ( {G} -> Y e. I )"),
        ("m0", "irredrmul", "i un t",
         "|- ( ( R e. Ring /\\ Y e. I /\\ X e. U ) -> ( Y .x. X ) e. I )"),
        ("bw", "syl3anc", "gr gh gu m0"),
        ("qed", "impbida", "fw bw"),
    ],
)

# irreducible_mul_iff.
A = "( R e. Ring /\\ X e. B /\\ Y e. B )"
F = f"( {A} /\\ ( X .x. Y ) e. I )"
FX = f"( {F} /\\ X e. U )"
FY = f"( {F} /\\ Y e. U )"
P1 = "( X e. I /\\ Y e. U )"
P2 = "( Y e. I /\\ X e. U )"
irredmulb = thm(
    "irredmulb", "irreducible__mul__iff", ILEM,
    "A product is irreducible iff one factor is irreducible and the other "
    "is a unit.  Compare ~ irredmul .",
    "i b un t", f"|- ( {A} -> ( ( X .x. Y ) e. I <-> ( {P1} \\/ {P2} ) ) )",
    [
        ("fr", "simpl1", "", f"|- ( {F} -> R e. Ring )"),
        ("fx", "simpl2", "", f"|- ( {F} -> X e. B )"),
        ("fy", "simpl3", "", f"|- ( {F} -> Y e. B )"),
        ("fh", "simpr", "", f"|- ( {F} -> ( X .x. Y ) e. I )"),
        ("m0", "irredmul", "i b un t",
         "|- ( ( X e. B /\\ Y e. B /\\ ( X .x. Y ) e. I ) -> "
         "( X e. U \\/ Y e. U ) )"),
        ("m", "syl3anc", "fx fy fh m0"),
        ("xr", "adantr", "fr", f"|- ( {FX} -> R e. Ring )"),
        ("xy", "adantr", "fy", f"|- ( {FX} -> Y e. B )"),
        ("xh", "adantr", "fh", f"|- ( {FX} -> ( X .x. Y ) e. I )"),
        ("xu", "simpr", "", f"|- ( {FX} -> X e. U )"),
        ("xl0", "irredlmulb", "i b un t",
         "|- ( ( R e. Ring /\\ X e. U /\\ Y e. B ) -> "
         "( ( X .x. Y ) e. I <-> Y e. I ) )"),
        ("xl", "syl3anc", "xr xu xy xl0"),
        ("xi", "mpbid", "xh xl"),
        ("xj", "jca", "xi xu"),
        ("xo", "olcd", "xj", f"|- ( {FX} -> ( {P1} \\/ {P2} ) )"),
        ("yr", "adantr", "fr", f"|- ( {FY} -> R e. Ring )"),
        ("yx", "adantr", "fx", f"|- ( {FY} -> X e. B )"),
        ("yh", "adantr", "fh", f"|- ( {FY} -> ( X .x. Y ) e. I )"),
        ("yu", "simpr", "", f"|- ( {FY} -> Y e. U )"),
        ("yl0", "irredrmulb", "i b un t",
         "|- ( ( R e. Ring /\\ Y e. U /\\ X e. B ) -> "
         "( ( X .x. Y ) e. I <-> X e. I ) )"),
        ("yl", "syl3anc", "yr yu yx yl0"),
        ("yi", "mpbid", "yh yl"),
        ("yj", "jca", "yi yu"),
        ("yo", "orcd", "yj", f"|- ( {FY} -> ( {P1} \\/ {P2} ) )"),
        ("fw", "mpjaodan", "xo yo m"),
        ("a1r", "simpl1", "", f"|- ( ( {A} /\\ {P1} ) -> R e. Ring )"),
        ("a1i", "simprl", "", f"|- ( ( {A} /\\ {P1} ) -> X e. I )"),
        ("a1u", "simprr", "", f"|- ( ( {A} /\\ {P1} ) -> Y e. U )"),
        ("a10", "irredrmul", "i un t",
         "|- ( ( R e. Ring /\\ X e. I /\\ Y e. U ) -> ( X .x. Y ) e. I )"),
        ("a1", "syl3anc", "a1r a1i a1u a10"),
        ("a2r", "simpl1", "", f"|- ( ( {A} /\\ {P2} ) -> R e. Ring )"),
        ("a2i", "simprl", "", f"|- ( ( {A} /\\ {P2} ) -> Y e. I )"),
        ("a2u", "simprr", "", f"|- ( ( {A} /\\ {P2} ) -> X e. U )"),
        ("a20", "irredlmul", "i un t",
         "|- ( ( R e. Ring /\\ X e. U /\\ Y e. I ) -> ( X .x. Y ) e. I )"),
        ("a2", "syl3anc", "a2r a2u a2i a20"),
        ("bw", "jaodan", "a1 a2"),
        ("qed", "impbida", "fw bw"),
    ],
)

# IsSquare.not_irreducible.
A = "( R e. Ring /\\ X e. B )"
F = f"( {A} /\\ ( X .x. X ) e. I )"
irrednsq = thm(
    "irrednsq", "IsSquare.not__irreducible", ILEM,
    "A square is not irreducible.  The contrapositive is Mathlib's "
    "Irreducible.not__isSquare .",
    "i b t", f"|- ( {A} -> -. ( X .x. X ) e. I )",
    eqid("un", UN) + [
        ("fr", "simpll", "", f"|- ( {F} -> R e. Ring )"),
        ("fx", "simplr", "", f"|- ( {F} -> X e. B )"),
        ("fh", "simpr", "", f"|- ( {F} -> ( X .x. X ) e. I )"),
        ("m0", "irredmul", "i b un t",
         f"|- ( ( X e. B /\\ X e. B /\\ ( X .x. X ) e. I ) -> "
         f"( X e. {UN} \\/ X e. {UN} ) )"),
        ("m", "syl3anc", "fx fx fh m0"),
        ("o", "oridm", "",
         f"|- ( ( X e. {UN} \\/ X e. {UN} ) <-> X e. {UN} )"),
        ("xu", "sylib", "m o"),
        ("mu0", "unitmulcl", "un t",
         f"|- ( ( R e. Ring /\\ X e. {UN} /\\ X e. {UN} ) -> "
         f"( X .x. X ) e. {UN} )"),
        ("mu", "syl3anc", "fr xu xu mu0"),
        ("nu0", "irrednu", "i un",
         f"|- ( ( X .x. X ) e. I -> -. ( X .x. X ) e. {UN} )"),
        ("nu", "syl", "fh nu0"),
        ("qed", "pm2.65da", "mu nu"),
    ],
)

# Irreducible.dvd_symm.
A = "( R e. Ring /\\ X e. I /\\ Y e. I )"
C = f"( {A} /\\ z e. B )"
D = f"( ( {A} /\\ z e. B ) /\\ ( z .x. X ) = Y )"
irreddvdsr = thm(
    "irreddvdsr", "Irreducible.dvd__symm", PDEFS,
    "If an irreducible element divides another, the second divides the "
    "first.  With left multiples this holds in every ring.",
    "i b d t", f"|- ( {A} -> ( X .|| Y -> Y .|| X ) )",
    eqid("un", UN) + eqid("iv", INV) + [
        ("ar", "simp1", "", f"|- ( {A} -> R e. Ring )"),
        ("ax", "simp2", "", f"|- ( {A} -> X e. I )"),
        ("ay", "simp3", "", f"|- ( {A} -> Y e. I )"),
        ("cl0", "irredcl", "i b", "|- ( X e. I -> X e. B )"),
        ("axb", "syl", "ax cl0"),
        ("cl1", "irredcl", "i b", "|- ( Y e. I -> Y e. B )"),
        ("ayb", "syl", "ay cl1"),
        ("nu0", "irrednu", "i un", f"|- ( X e. I -> -. X e. {UN} )"),
        ("axn", "syl", "ax nu0"),
        ("dr", "ad2antrr", "ar", f"|- ( {D} -> R e. Ring )"),
        ("dxb", "ad2antrr", "axb", f"|- ( {D} -> X e. B )"),
        ("dyi", "ad2antrr", "ay", f"|- ( {D} -> Y e. I )"),
        ("dyb", "ad2antrr", "ayb", f"|- ( {D} -> Y e. B )"),
        ("dxn", "ad2antrr", "axn", f"|- ( {D} -> -. X e. {UN} )"),
        ("dz", "simplr", "", f"|- ( {D} -> z e. B )"),
        ("dh", "simpr", "", f"|- ( {D} -> ( z .x. X ) = Y )"),
        ("dm", "eqeltrd", "dh dyi"),
        ("or0", "irredmul", "i b un t",
         f"|- ( ( z e. B /\\ X e. B /\\ ( z .x. X ) e. I ) -> "
         f"( z e. {UN} \\/ X e. {UN} ) )"),
        ("or", "syl3anc", "dz dxb dm or0"),
        ("oc", "orcomd", "or"),
        ("od", "ord", "oc"),
        ("dzu", "mpd", "dxn od"),
        ("iz0", "ringinvcl", "un iv b",
         f"|- ( ( R e. Ring /\\ z e. {UN} ) -> ( {INV} ` z ) e. B )"),
        ("iz", "syl2anc", "dr dzu iz0"),
        ("c", "unitasscan3", "b t un iv dr dzu dxb"),
        ("o", "oveq2d", "dh",
         f"|- ( {D} -> ( ( {INV} ` z ) .x. ( z .x. X ) ) = "
         f"( ( {INV} ` z ) .x. Y ) )"),
        ("e", "eqtr3d", "o c"),
        ("dv0", "dvdsrmul", "b d t",
         f"|- ( ( Y e. B /\\ ( {INV} ` z ) e. B ) -> "
         f"Y .|| ( ( {INV} ` z ) .x. Y ) )"),
        ("dv", "syl2anc", "dyb iz dv0"),
        ("q", "breqtrd", "dv e"),
        ("im", "ex", "q", f"|- ( {C} -> ( ( z .x. X ) = Y -> Y .|| X ) )"),
        ("rx", "rexlimdva", "im"),
        ("d20", "dvdsr2", "b d t",
         "|- ( X e. B -> ( X .|| Y <-> E. z e. B ( z .x. X ) = Y ) )"),
        ("d2", "syl", "axb d20"),
        ("qed", "sylbid", "d2 rx"),
    ],
    [f"$d z {v} $." for v in ["B", "I", "R", "X", "Y", ".x.", ".||"]],
)

# Irreducible.dvd_comm.
irreddvdsrb = thm(
    "irreddvdsrb", "Irreducible.dvd__comm", PDEFS,
    "An irreducible element divides another iff the second divides the "
    "first.",
    "i b d t", f"|- ( {A} -> ( X .|| Y <-> Y .|| X ) )",
    [
        ("a", "irreddvdsr", "i b d t", f"|- ( {A} -> ( X .|| Y -> Y .|| X ) )"),
        ("b0", "irreddvdsr", "i b d t",
         "|- ( ( R e. Ring /\\ Y e. I /\\ X e. I ) -> "
         "( Y .|| X -> X .|| Y ) )"),
        ("b2", "3com23", "b0"),
        ("qed", "impbid", "a b2"),
    ],
)

# Irreducible.not_dvd_isUnit.
A = "( R e. CRing /\\ X e. I /\\ Y e. U )"
F = f"( {A} /\\ X .|| Y )"
irredndvdsunit = thm(
    "irredndvdsunit", "Irreducible.not__dvd__isUnit", PDEFS,
    "In a commutative ring, an irreducible element does not divide a "
    "unit.  Compare ~ dvdsunit .",
    "i un d", f"|- ( {A} -> -. X .|| Y )",
    [
        ("fc", "simpl1", "", f"|- ( {F} -> R e. CRing )"),
        ("fi", "simpl2", "", f"|- ( {F} -> X e. I )"),
        ("fu", "simpl3", "", f"|- ( {F} -> Y e. U )"),
        ("fh", "simpr", "", f"|- ( {F} -> X .|| Y )"),
        ("d0", "dvdsunit", "un d",
         "|- ( ( R e. CRing /\\ X .|| Y /\\ Y e. U ) -> X e. U )"),
        ("d", "syl3anc", "fc fh fu d0"),
        ("n0", "irrednu", "i un", "|- ( X e. I -> -. X e. U )"),
        ("n", "syl", "fi n0"),
        ("qed", "pm2.65da", "d n"),
    ],
)

ALL = [
    irred1, irred0, irredlmulb, irredrmulb, irredmulb, irrednsq,
    irreddvdsr, irreddvdsrb, irredndvdsunit,
]
