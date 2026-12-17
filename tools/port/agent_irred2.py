"""Units among powers and irreducible powers in commutative rings, from
Mathlib.

set.mm's ` ( Irred `` R ) ` is Mathlib's Irreducible and
` ( ||r `` R ) ` is divisibility by left multiples.  Powers are taken in the
multiplicative monoid, ` .^ = ( .g `` ( mulGrp `` R ) ) ` .
"""
AUTHOR = "opus"
CUNITS = "Mathlib.Algebra.Group.Commute.Units"
ILEM = "Mathlib.Algebra.Group.Irreducible.Lemmas"
PDEFS = "Mathlib.Algebra.Prime.Defs"
HYPS = {
    "i": "|- I = ( Irred ` R )",
    "b": "|- B = ( Base ` R )",
    "un": "|- U = ( Unit ` R )",
    "t": "|- .x. = ( .r ` R )",
    "d": "|- .|| = ( ||r ` R )",
    "p": "|- .^ = ( .g ` ( mulGrp ` R ) )",
    "r": "|- ( ph -> R e. CRing )",
    "x": "|- ( ph -> X e. B )",
    "y": "|- ( ph -> Y e. B )",
    "xi": "|- ( ph -> X e. I )",
    "dv": "|- ( ph -> ( Y .x. Y ) .|| X )",
    "n0": "|- ( ph -> N e. NN0 )",
    "n1": "|- ( ph -> N =/= 1 )",
}

# Internal stand-ins for classes that do not occur in a statement.
UN = "( Unit ` R )"
T = "( .r ` R )"
MG = "( mulGrp ` R )"
ONE = "( 1r ` R )"


def thm(label, lean, module, text, hyps, concl, steps, dvlines=()):
    """Packs one theorem."""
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


# isUnit_pow_iff.
A = "( R e. CRing /\\ X e. B /\\ N e. NN )"
M1 = "( ( N - 1 ) .^ X )"
Q = f"( {M1} {T} X )"
H = f"( {A} /\\ X e. U )"
unitexpb = thm(
    "unitexpb", "isUnit__pow__iff", CUNITS,
    "In a commutative ring, a positive power of an element is a unit iff "
    "the element is a unit.  Mathlib states it for monoids.  Compare "
    "~ unitexpne0 .",
    "b un p", f"|- ( {A} -> ( ( N .^ X ) e. U <-> X e. U ) )",
    eqid("t", T) + eqid("mg", MG) + [
        ("mb", "mgpbas", "mg b"),
        ("mp", "mgpplusg", "mg t"),
        ("r", "simp1", "", f"|- ( {A} -> R e. CRing )"),
        ("x", "simp2", "", f"|- ( {A} -> X e. B )"),
        ("n", "simp3", "", f"|- ( {A} -> N e. NN )"),
        ("rr", "crngringd", "r"),
        ("g0", "ringmgp", "mg", f"|- ( R e. Ring -> {MG} e. Mnd )"),
        ("g", "syl", "rr g0"),
        ("m0", "nnm1nn0", "", "|- ( N e. NN -> ( N - 1 ) e. NN0 )"),
        ("m", "syl", "n m0"),
        ("nc", "nncnd", "n"),
        ("e10", "npcan1", "", "|- ( N e. CC -> ( ( N - 1 ) + 1 ) = N )"),
        ("e1", "syl", "nc e10"),
        ("e20", "mulgnn0p1", "mb p mp",
         f"|- ( ( {MG} e. Mnd /\\ ( N - 1 ) e. NN0 /\\ X e. B ) -> "
         f"( ( ( N - 1 ) + 1 ) .^ X ) = {Q} )"),
        ("e2", "syl3anc", "g m x e20"),
        ("e3", "oveq1d", "e1",
         f"|- ( {A} -> ( ( ( N - 1 ) + 1 ) .^ X ) = ( N .^ X ) )"),
        ("e4", "eqtr3d", "e3 e2"),
        ("e5", "eleq1d", "e4",
         f"|- ( {A} -> ( ( N .^ X ) e. U <-> {Q} e. U ) )"),
        ("pc0", "mulgnn0cl", "mb p",
         f"|- ( ( {MG} e. Mnd /\\ ( N - 1 ) e. NN0 /\\ X e. B ) -> "
         f"{M1} e. B )"),
        ("pc", "syl3anc", "g m x pc0"),
        ("ub0", "unitmulclb", "un t b",
         f"|- ( ( R e. CRing /\\ {M1} e. B /\\ X e. B ) -> "
         f"( {Q} e. U <-> ( {M1} e. U /\\ X e. U ) ) )"),
        ("ub", "syl3anc", "r pc x ub0"),
        ("f1", "bitrd", "e5 ub"),
        ("f2", "biimpd", "f1"),
        ("sr", "simpr", "", f"|- ( ( {M1} e. U /\\ X e. U ) -> X e. U )"),
        ("f3", "syl6", "f2 sr"),
        ("su0", "unitsubm", "un mg",
         f"|- ( R e. Ring -> U e. ( SubMnd ` {MG} ) )"),
        ("su", "syl", "rr su0"),
        ("nn0", "nnnn0d", "n"),
        ("hu", "adantr", "su", f"|- ( {H} -> U e. ( SubMnd ` {MG} ) )"),
        ("hn", "adantr", "nn0", f"|- ( {H} -> N e. NN0 )"),
        ("hx", "simpr", "", f"|- ( {H} -> X e. U )"),
        ("b10", "submmulgcl", "p",
         f"|- ( ( U e. ( SubMnd ` {MG} ) /\\ N e. NN0 /\\ X e. U ) -> "
         "( N .^ X ) e. U )"),
        ("b1", "syl3anc", "hu hn hx b10"),
        ("b2", "ex", "b1"),
        ("qed", "impbid", "f3 b2"),
    ],
)

# not_irreducible_pow.
F = "( ph /\\ N = 0 )"
G = "( ph /\\ N e. NN )"
K = f"( {G} /\\ ( N .^ X ) e. I )"
irredexp = thm(
    "irredexp", "not__irreducible__pow", ILEM,
    "In a commutative ring, a power of an element with an exponent other "
    "than one is not irreducible.  Mathlib states it for monoids.  Compare "
    "~ irrednsq .",
    "i b p r x n0 n1", "|- ( ph -> -. ( N .^ X ) e. I )",
    eqid("t", T) + eqid("mg", MG) + eqid("u", ONE) + eqid("un", UN) + [
        ("mb", "mgpbas", "mg b"),
        ("mp", "mgpplusg", "mg t"),
        ("rr", "crngringd", "r"),
        # The exponent zero gives the unity.
        ("fx", "adantr", "x", f"|- ( {F} -> X e. B )"),
        ("fn", "simpr", "", f"|- ( {F} -> N = 0 )"),
        ("fo", "oveq1d", "fn", f"|- ( {F} -> ( N .^ X ) = ( 0 .^ X ) )"),
        ("iv", "ringidval", "mg u", f"|- {ONE} = ( 0g ` {MG} )"),
        ("m00", "mulg0", "mb iv p", f"|- ( X e. B -> ( 0 .^ X ) = {ONE} )"),
        ("fm", "syl", "fx m00"),
        ("f1", "eqtrd", "fo fm"),
        ("fe", "eleq1d", "f1",
         f"|- ( {F} -> ( ( N .^ X ) e. I <-> {ONE} e. I ) )"),
        ("i10", "irred1", "i u", f"|- ( R e. Ring -> -. {ONE} e. I )"),
        ("i1", "syl", "rr i10"),
        ("fi", "adantr", "i1", f"|- ( {F} -> -. {ONE} e. I )"),
        ("c0", "mtbird", "fi fe"),
        # A positive exponent other than one.
        ("gn", "simpr", "", f"|- ( {G} -> N e. NN )"),
        ("go0", "nn1m1nn", "",
         "|- ( N e. NN -> ( N = 1 \\/ ( N - 1 ) e. NN ) )"),
        ("go", "syl", "gn go0"),
        ("gne", "adantr", "n1", f"|- ( {G} -> N =/= 1 )"),
        ("gnq", "neneqd", "gne"),
        ("god", "ord", "go"),
        ("gm", "mpd", "gnq god"),
        ("gm00", "nnm1nn0", "", "|- ( N e. NN -> ( N - 1 ) e. NN0 )"),
        ("gm0", "syl", "gn gm00"),
        ("gr", "adantr", "r", f"|- ( {G} -> R e. CRing )"),
        ("grr", "adantr", "rr", f"|- ( {G} -> R e. Ring )"),
        ("gx", "adantr", "x", f"|- ( {G} -> X e. B )"),
        ("g0", "ringmgp", "mg", f"|- ( R e. Ring -> {MG} e. Mnd )"),
        ("gg", "syl", "grr g0"),
        ("nc", "nncnd", "gn"),
        ("e10", "npcan1", "", "|- ( N e. CC -> ( ( N - 1 ) + 1 ) = N )"),
        ("e1", "syl", "nc e10"),
        ("e20", "mulgnn0p1", "mb p mp",
         f"|- ( ( {MG} e. Mnd /\\ ( N - 1 ) e. NN0 /\\ X e. B ) -> "
         f"( ( ( N - 1 ) + 1 ) .^ X ) = {Q} )"),
        ("e2", "syl3anc", "gg gm0 gx e20"),
        ("e3", "oveq1d", "e1",
         f"|- ( {G} -> ( ( ( N - 1 ) + 1 ) .^ X ) = ( N .^ X ) )"),
        ("e4", "eqtr3d", "e3 e2"),
        ("pc0", "mulgnn0cl", "mb p",
         f"|- ( ( {MG} e. Mnd /\\ ( N - 1 ) e. NN0 /\\ X e. B ) -> "
         f"{M1} e. B )"),
        ("pc", "syl3anc", "gg gm0 gx pc0"),
        ("hi", "simpr", "", f"|- ( {K} -> ( N .^ X ) e. I )"),
        ("hnu0", "irrednu", "i un", f"|- ( ( N .^ X ) e. I -> "
         f"-. ( N .^ X ) e. {UN} )"),
        ("hnu", "syl", "hi hnu0"),
        ("he", "adantr", "e4", f"|- ( {K} -> ( N .^ X ) = {Q} )"),
        ("hq", "eqeltrrd", "he hi"),
        ("hp", "adantr", "pc", f"|- ( {K} -> {M1} e. B )"),
        ("hx", "adantr", "gx", f"|- ( {K} -> X e. B )"),
        ("or0", "irredmul", "i b un t",
         f"|- ( ( {M1} e. B /\\ X e. B /\\ {Q} e. I ) -> "
         f"( {M1} e. {UN} \\/ X e. {UN} ) )"),
        ("or", "syl3anc", "hp hx hq or0"),
        ("hr", "adantr", "gr", f"|- ( {K} -> R e. CRing )"),
        ("hm", "adantr", "gm", f"|- ( {K} -> ( N - 1 ) e. NN )"),
        ("hn", "adantr", "gn", f"|- ( {K} -> N e. NN )"),
        ("u10", "unitexpb", "b un p",
         f"|- ( ( R e. CRing /\\ X e. B /\\ ( N - 1 ) e. NN ) -> "
         f"( {M1} e. {UN} <-> X e. {UN} ) )"),
        ("u1", "syl3anc", "hr hx hm u10"),
        ("j1", "biimpd", "u1"),
        ("j2", "idd", "", f"|- ( {K} -> ( X e. {UN} -> X e. {UN} ) )"),
        ("jo", "jaod", "j1 j2"),
        ("xu", "mpd", "or jo"),
        ("u20", "unitexpb", "b un p",
         f"|- ( ( R e. CRing /\\ X e. B /\\ N e. NN ) -> "
         f"( ( N .^ X ) e. {UN} <-> X e. {UN} ) )"),
        ("u2", "syl3anc", "hr hx hn u20"),
        ("nu", "mpbird", "xu u2"),
        ("c1", "pm2.65da", "nu hnu"),
        ("e0", "elnn0", "", "|- ( N e. NN0 <-> ( N e. NN \\/ N = 0 ) )"),
        ("o", "sylib", "n0 e0"),
        ("qed", "mpjaodan", "c1 c0 o"),
    ],
)

# Irreducible.isUnit_of_mul_self_dvd.
D = "( ( ph /\\ z e. B ) /\\ ( z .x. ( Y .x. Y ) ) = X )"
irredsqdvds = thm(
    "irredsqdvds", "Irreducible.isUnit__of__mul__self__dvd", PDEFS,
    "In a commutative ring, an element whose square divides an irreducible "
    "element is a unit.  Compare ~ irrednsq .",
    "i b un t d r xi y dv", "|- ( ph -> Y e. U )",
    [
        ("d0", "dvdsr", "b d t",
         "|- ( ( Y .x. Y ) .|| X <-> ( ( Y .x. Y ) e. B /\\ "
         "E. z e. B ( z .x. ( Y .x. Y ) ) = X ) )"),
        ("d1", "sylib", "dv d0"),
        ("d2", "simprd", "d1"),
        ("dz", "simplr", "", f"|- ( {D} -> z e. B )"),
        ("dh", "simpr", "", f"|- ( {D} -> ( z .x. ( Y .x. Y ) ) = X )"),
        ("dr", "ad2antrr", "r", f"|- ( {D} -> R e. CRing )"),
        ("drr", "crngringd", "dr"),
        ("dy", "ad2antrr", "y", f"|- ( {D} -> Y e. B )"),
        ("dxi", "ad2antrr", "xi", f"|- ( {D} -> X e. I )"),
        ("a1", "ringassd", "b t drr dz dy dy",
         f"|- ( {D} -> ( ( z .x. Y ) .x. Y ) = ( z .x. ( Y .x. Y ) ) )"),
        ("zy", "ringcld", "b t drr dz dy",
         f"|- ( {D} -> ( z .x. Y ) e. B )"),
        ("c", "crngcomd", "b t dr zy dy",
         f"|- ( {D} -> ( ( z .x. Y ) .x. Y ) = ( Y .x. ( z .x. Y ) ) )"),
        ("e1", "eqtr3d", "c a1"),
        ("e2", "eqtrd", "e1 dh"),
        ("ei", "eqeltrd", "e2 dxi"),
        ("or0", "irredmul", "i b un t",
         "|- ( ( Y e. B /\\ ( z .x. Y ) e. B /\\ "
         "( Y .x. ( z .x. Y ) ) e. I ) -> "
         "( Y e. U \\/ ( z .x. Y ) e. U ) )"),
        ("or", "syl3anc", "dy zy ei or0"),
        ("ub0", "unitmulclb", "un t b",
         "|- ( ( R e. CRing /\\ z e. B /\\ Y e. B ) -> "
         "( ( z .x. Y ) e. U <-> ( z e. U /\\ Y e. U ) ) )"),
        ("ub", "syl3anc", "dr dz dy ub0"),
        ("j2", "biimpd", "ub"),
        ("sr", "simpr", "", "|- ( ( z e. U /\\ Y e. U ) -> Y e. U )"),
        ("j3", "syl6", "j2 sr"),
        ("j1", "idd", "", f"|- ( {D} -> ( Y e. U -> Y e. U ) )"),
        ("jo", "jaod", "j1 j3"),
        ("q", "mpd", "or jo"),
        ("im", "ex", "q"),
        ("rx", "rexlimdva", "im"),
        ("qed", "mpd", "d2 rx"),
    ],
    [f"$d z {v} $." for v in ["B", "I", "R", "U", "X", "Y", "ph", ".x.",
                               ".||"]],
)

ALL = [unitexpb, irredexp, irredsqdvds]
