"""Regular, nilpotent and idempotent ring elements, from Mathlib.

set.mm's ` ( RLReg `` R ) ` is the set of left-regular elements, those ` X `
with ` ( X .x. y ) = .0. -> y = .0. ` .  That is Mathlib's
` nonZeroDivisorsLeft ` ; in a ring it is the same as ` IsLeftRegular `
( ` X .x. ` is injective).  set.mm has no predicates for nilpotent or
idempotent elements, so those statements carry the hypotheses
` ( N .^ X ) = .0. ` and ` ( X .x. X ) = X ` , where
` .^ = ( .g `` ( mulGrp `` R ) ) ` .
"""
AUTHOR = "opus"
RBASIC = "Mathlib.Algebra.Regular.Basic"
GZREG = "Mathlib.Algebra.GroupWithZero.Regular"
GZNZD = "Mathlib.Algebra.GroupWithZero.NonZeroDivisors"
RNZD = "Mathlib.Algebra.Ring.NonZeroDivisors"
GZBASIC = "Mathlib.Algebra.GroupWithZero.Basic"
NILB = "Mathlib.RingTheory.Nilpotent.Basic"
NILD = "Mathlib.RingTheory.Nilpotent.Defs"
GIDM = "Mathlib.Algebra.Group.Idempotent"
RIDM = "Mathlib.Algebra.Ring.Idempotent"
GZIDM = "Mathlib.Algebra.GroupWithZero.Idempotent"
HYPS = {
    "e": "|- E = ( RLReg ` R )",
    "b": "|- B = ( Base ` R )",
    "t": "|- .x. = ( .r ` R )",
    "0": "|- .0. = ( 0g ` R )",
    "u": "|- .1. = ( 1r ` R )",
    "m": "|- .- = ( -g ` R )",
    "un": "|- U = ( Unit ` R )",
    "p": "|- .^ = ( .g ` ( mulGrp ` R ) )",
    "r": "|- ( ph -> R e. Ring )",
    "rn": "|- ( ph -> R e. NzRing )",
    "rd": "|- ( ph -> R e. Domn )",
    "x": "|- ( ph -> X e. B )",
    "y": "|- ( ph -> Y e. B )",
    "z": "|- ( ph -> Z e. B )",
    "xe": "|- ( ph -> X e. E )",
    "xu": "|- ( ph -> X e. U )",
    "n0": "|- ( ph -> N e. NN0 )",
    "nn": "|- ( ph -> N e. NN )",
    "xye": "|- ( ph -> ( X .x. Y ) e. E )",
    "yx1": "|- ( ph -> ( Y .x. X ) = .1. )",
    "nx0": "|- ( ph -> ( N .^ X ) = .0. )",
    "ide": "|- ( ph -> ( X .x. X ) = X )",
    # Ring homomorphisms.
    "c": "|- C = ( Base ` S )",
    "k": "|- K = ( RLReg ` S )",
    "f": "|- ( ph -> F e. ( R RingHom S ) )",
    "f1": "|- ( ph -> F : B -1-1-> C )",
    "fxk": "|- ( ph -> ( F ` X ) e. K )",
    # pow_eq_zero_of_le.
    "m0": "|- ( ph -> M e. NN0 )",
    "le": "|- ( ph -> M <_ N )",
    "mx0": "|- ( ph -> ( M .^ X ) = .0. )",
}

# Internal stand-ins for classes that do not occur in a statement.
T = "( .r ` R )"
ZG = "( 0g ` R )"
ONE = "( 1r ` R )"
MG = "( mulGrp ` R )"
BG = "( Base ` R )"
SUBG = "( -g ` R )"
RL = "( RLReg ` R )"


def thm(label, lean, module, text, hyps, concl, steps, dvlines=(),
        closed=False):
    """Packs one theorem, in deduction form unless ` closed ` ."""
    out = dict(
        label=label, lean=lean, module=module, text=text,
        hyps=[(h, HYPS[h]) for h in hyps.split()],
        concl=concl if closed else f"|- ( ph -> {concl} )", steps=steps,
    )
    if dvlines:
        out["dvlines"] = list(dvlines)
    return out


def eqid(name, cls):
    """Supplies a definition hypothesis by reflexivity."""
    return [(name, "eqid", "", f"|- {cls} = {cls}")]


def dvs(bound, names):
    """Distinct variable lines between bound variables and other names."""
    return [f"$d {' '.join(bound)} {n} $." for n in names]


def mgp(t="t", b="b"):
    """Base set and operation of the multiplicative monoid."""
    return eqid("mg", MG) + [
        ("mb", "mgpbas", f"mg {b}"),
        ("mp", "mgpplusg", f"mg {t}"),
    ]


def onee(name, e="e", r="r", u=None):
    """` ( ph -> 1r e. E ) ` from units being regular."""
    one = ".1." if u else ONE
    out = eqid(name + "u", "( Unit ` R )")
    if not u:
        u = name + "o"
        out += eqid(u, ONE)
    return out + [
        (name + "a", "1unit", f"{name}u {u}",
         f"|- ( R e. Ring -> {one} e. ( Unit ` R ) )"),
        (name + "b", "syl", f"{r} {name}a"),
        (name + "c", "unitrrg", f"{e} {name}u",
         "|- ( R e. Ring -> ( Unit ` R ) C_ E )"),
        (name + "d", "syl", f"{r} {name}c"),
        (name, "sseldd", f"{name}d {name}b"),
    ]


# mul_cancel_left_mem_nonZeroDivisorsLeft.
rrglcan = thm(
    "rrglcan", "mul__cancel__left__mem__nonZeroDivisorsLeft", RNZD,
    "A left-regular element can be cancelled on the left.  Compare "
    "~ unitlcan and ~ domnlcanb .",
    "e b t 0 r xe y z", "( ( X .x. Y ) = ( X .x. Z ) <-> Y = Z )",
    eqid("m", SUBG) + [
        ("ss", "rrgss", "e b"),
        ("xb", "sselid", "ss xe"),
        ("g", "ringgrpd", "r"),
        ("ymz", "grpsubcld", "b m g y z"),
        ("xy", "ringcld", "b t r xb y"),
        ("xz", "ringcld", "b t r xb z"),
        ("sd", "ringsubdi", "b t m r xb y z"),
        ("s1", "eqeq1d", "sd",
         f"|- ( ph -> ( ( X .x. ( Y {SUBG} Z ) ) = .0. <-> "
         f"( ( X .x. Y ) {SUBG} ( X .x. Z ) ) = .0. ) )"),
        ("e00", "rrgeq0", "e b t 0",
         f"|- ( ( R e. Ring /\\ X e. E /\\ ( Y {SUBG} Z ) e. B ) -> "
         f"( ( X .x. ( Y {SUBG} Z ) ) = .0. <-> ( Y {SUBG} Z ) = .0. ) )"),
        ("e0", "syl3anc", "r xe ymz e00"),
        ("c1", "bitr3d", "s1 e0"),
        ("l0", "grpsubeq0", "b 0 m",
         f"|- ( ( R e. Grp /\\ ( X .x. Y ) e. B /\\ ( X .x. Z ) e. B ) -> "
         f"( ( ( X .x. Y ) {SUBG} ( X .x. Z ) ) = .0. <-> "
         f"( X .x. Y ) = ( X .x. Z ) ) )"),
        ("l", "syl3anc", "g xy xz l0"),
        ("h0", "grpsubeq0", "b 0 m",
         f"|- ( ( R e. Grp /\\ Y e. B /\\ Z e. B ) -> "
         f"( ( Y {SUBG} Z ) = .0. <-> Y = Z ) )"),
        ("h", "syl3anc", "g y z h0"),
        ("qed", "3bitr3d", "c1 l h"),
    ],
)

# IsLeftRegular.mul_left_eq_self_iff.
rrgmuleql = thm(
    "rrgmuleql", "IsLeftRegular.mul__left__eq__self__iff", RBASIC,
    "A left-regular element is fixed by right multiplication only by the "
    "unity.  Compare ~ unitmuleql .",
    "e b t u r xe y", "( ( X .x. Y ) = X <-> Y = .1. )",
    eqid("z", ZG) + [
        ("ss", "rrgss", "e b"),
        ("xb", "sselid", "ss xe"),
        ("o0", "ringidcl", "b u", "|- ( R e. Ring -> .1. e. B )"),
        ("o", "syl", "r o0"),
        ("c", "rrglcan", "e b t z r xe y o",
         "|- ( ph -> ( ( X .x. Y ) = ( X .x. .1. ) <-> Y = .1. ) )"),
        ("ri", "ringridmd", "b t u r xb"),
        ("q", "eqeq2d", "ri",
         "|- ( ph -> ( ( X .x. Y ) = ( X .x. .1. ) <-> "
         "( X .x. Y ) = X ) )"),
        ("qed", "bitr3d", "q c"),
    ],
)

# IsLeftRegular.of_mul.
D = "( ( ph /\\ y e. B ) /\\ ( Y .x. y ) = .0. )"
C = "( ph /\\ y e. B )"
rrgfacr = thm(
    "rrgfacr", "IsLeftRegular.of__mul", RBASIC,
    "If a product is left-regular, so is its right factor.",
    "e b t 0 r x y xye", "Y e. E",
    [
        ("dr", "ad2antrr", "r", f"|- ( {D} -> R e. Ring )"),
        ("dx", "ad2antrr", "x", f"|- ( {D} -> X e. B )"),
        ("dy", "ad2antrr", "y", f"|- ( {D} -> Y e. B )"),
        ("de", "ad2antrr", "xye", f"|- ( {D} -> ( X .x. Y ) e. E )"),
        ("dw", "simplr", "", f"|- ( {D} -> y e. B )"),
        ("dh", "simpr", "", f"|- ( {D} -> ( Y .x. y ) = .0. )"),
        ("as", "ringassd", "b t dr dx dy dw"),
        ("o", "oveq2d", "dh",
         f"|- ( {D} -> ( X .x. ( Y .x. y ) ) = ( X .x. .0. ) )"),
        ("rz", "ringrzd", "b t 0 dr dx"),
        ("q", "3eqtrd", "as o rz"),
        ("re0", "rrgeq0", "e b t 0",
         "|- ( ( R e. Ring /\\ ( X .x. Y ) e. E /\\ y e. B ) -> "
         "( ( ( X .x. Y ) .x. y ) = .0. <-> y = .0. ) )"),
        ("re", "syl3anc", "dr de dw re0"),
        ("w0", "mpbid", "q re"),
        ("im", "ex", "w0",
         f"|- ( {C} -> ( ( Y .x. y ) = .0. -> y = .0. ) )"),
        ("al", "ralrimiva", "im"),
        ("is", "isrrg", "e b t 0",
         "|- ( Y e. E <-> ( Y e. B /\\ "
         "A. y e. B ( ( Y .x. y ) = .0. -> y = .0. ) ) )"),
        ("qed", "sylanbrc", "y al is"),
    ],
    dvs(["y"], ["B", "E", "R", "X", "Y", "ph", ".x.", ".0."]),
)

# mul_isLeftRegular_iff.
F = "( ph /\\ ( X .x. Y ) e. E )"
G = "( ph /\\ Y e. E )"
D = "( ( ( ph /\\ Y e. E ) /\\ y e. B ) /\\ ( ( X .x. Y ) .x. y ) = .0. )"
C = "( ( ph /\\ Y e. E ) /\\ y e. B )"
rrgmulb = thm(
    "rrgmulb", "mul__isLeftRegular__iff", RBASIC,
    "Multiplying on the left by a left-regular element does not change "
    "left regularity.  This includes Mathlib's IsLeftRegular.mul .",
    "e b t 0 r xe y", "( ( X .x. Y ) e. E <-> Y e. E )",
    [
        ("ss", "rrgss", "e b"),
        ("xb", "sselid", "ss xe"),
        ("fr", "adantr", "r", f"|- ( {F} -> R e. Ring )"),
        ("fx", "adantr", "xb", f"|- ( {F} -> X e. B )"),
        ("fy", "adantr", "y", f"|- ( {F} -> Y e. B )"),
        ("fe", "simpr", "", f"|- ( {F} -> ( X .x. Y ) e. E )"),
        ("fw", "rrgfacr", "e b t 0 fr fx fy fe"),
        ("dr", "ad3antrrr", "r", f"|- ( {D} -> R e. Ring )"),
        ("dx", "ad3antrrr", "xb", f"|- ( {D} -> X e. B )"),
        ("dxe", "ad3antrrr", "xe", f"|- ( {D} -> X e. E )"),
        ("dy", "ad3antrrr", "y", f"|- ( {D} -> Y e. B )"),
        ("dye", "simpllr", "", f"|- ( {D} -> Y e. E )"),
        ("dw", "simplr", "", f"|- ( {D} -> y e. B )"),
        ("dh", "simpr", "", f"|- ( {D} -> ( ( X .x. Y ) .x. y ) = .0. )"),
        ("as", "ringassd", "b t dr dx dy dw"),
        ("q1", "eqtr3d", "as dh"),
        ("yw", "ringcld", "b t dr dy dw"),
        ("a00", "rrgeq0", "e b t 0",
         "|- ( ( R e. Ring /\\ X e. E /\\ ( Y .x. y ) e. B ) -> "
         "( ( X .x. ( Y .x. y ) ) = .0. <-> ( Y .x. y ) = .0. ) )"),
        ("a0", "syl3anc", "dr dxe yw a00"),
        ("q2", "mpbid", "q1 a0"),
        ("b00", "rrgeq0", "e b t 0",
         "|- ( ( R e. Ring /\\ Y e. E /\\ y e. B ) -> "
         "( ( Y .x. y ) = .0. <-> y = .0. ) )"),
        ("b0", "syl3anc", "dr dye dw b00"),
        ("w0", "mpbid", "q2 b0"),
        ("im", "ex", "w0",
         f"|- ( {C} -> ( ( ( X .x. Y ) .x. y ) = .0. -> y = .0. ) )"),
        ("al", "ralrimiva", "im"),
        ("gr", "adantr", "r", f"|- ( {G} -> R e. Ring )"),
        ("gx", "adantr", "xb", f"|- ( {G} -> X e. B )"),
        ("gy", "adantr", "y", f"|- ( {G} -> Y e. B )"),
        ("gxy", "ringcld", "b t gr gx gy"),
        ("is", "isrrg", "e b t 0",
         "|- ( ( X .x. Y ) e. E <-> ( ( X .x. Y ) e. B /\\ "
         "A. y e. B ( ( ( X .x. Y ) .x. y ) = .0. -> y = .0. ) ) )"),
        ("bw", "sylanbrc", "gxy al is"),
        ("qed", "impbida", "fw bw"),
    ],
    dvs(["y"], ["B", "E", "R", "X", "Y", "ph", ".x.", ".0."]),
)

# isLeftRegular_of_mul_eq_one.
rrglinv = thm(
    "rrglinv", "isLeftRegular__of__mul__eq__one", RBASIC,
    "An element with a left inverse is left-regular.  Compare ~ unitrrg .",
    "e b t 0 u r x y yx1", "X e. E",
    onee("o", u="u") + [
        ("o2", "eqeltrd", "yx1 o"),
        ("qed", "rrgfacr", "e b t 0 r y x o2"),
    ],
)

# IsLeftRegular.ne_zero.
A = "( R e. NzRing /\\ X e. E )"
rrgn0 = thm(
    "rrgn0", "IsLeftRegular.ne__zero", GZREG,
    "In a nonzero ring, a left-regular element is nonzero.  Compare "
    "~ rrgnz .",
    "e 0", f"|- ( {A} -> X =/= .0. )",
    [
        ("a", "rrgnz", "e 0", "|- ( R e. NzRing -> -. .0. e. E )"),
        ("b2", "simpr", "", f"|- ( {A} -> X e. E )"),
        ("c", "adantr", "a", f"|- ( {A} -> -. .0. e. E )"),
        ("d", "nelne2", "", "|- ( ( X e. E /\\ -. .0. e. E ) -> X =/= .0. )"),
        ("qed", "syl2anc", "b2 c d"),
    ],
    closed=True,
)

# isLeftRegular_zero_iff_subsingleton.
A = "( R e. Ring /\\ .0. e. E )"
A2 = f"( R e. Ring /\\ {ONE} = .0. )"
rrg0 = thm(
    "rrg0", "isLeftRegular__zero__iff__subsingleton", GZREG,
    "The zero of a ring is left-regular iff the ring has only one "
    "element.  Compare ~ 0unit and ~ rrgnz .",
    "e b 0", "|- ( R e. Ring -> ( .0. e. E <-> B ~~ 1o ) )",
    eqid("t", T) + eqid("u", ONE) + eqid("un", "( Unit ` R )") + [
        ("o0", "ringidcl", "b u", f"|- ( R e. Ring -> {ONE} e. B )"),
        ("ar", "simpl", "", f"|- ( {A} -> R e. Ring )"),
        ("az", "simpr", "", f"|- ( {A} -> .0. e. E )"),
        ("ao", "adantr", "o0", f"|- ( {A} -> {ONE} e. B )"),
        ("f10", "rrgeq0i", "e b t 0",
         f"|- ( ( .0. e. E /\\ {ONE} e. B ) -> "
         f"( ( .0. {T} {ONE} ) = .0. -> {ONE} = .0. ) )"),
        ("f1", "syl2anc", "az ao f10"),
        ("f20", "ringlz", "b t 0",
         f"|- ( ( R e. Ring /\\ {ONE} e. B ) -> "
         f"( .0. {T} {ONE} ) = .0. )"),
        ("f2", "syl2anc", "ar ao f20"),
        ("fw", "mpd", "f2 f1"),
        ("z0", "0unit", "un 0 u",
         f"|- ( R e. Ring -> ( .0. e. ( Unit ` R ) <-> {ONE} = .0. ) )"),
        ("zu", "biimpar", "z0"),
        ("ur0", "unitrrg", "e un", "|- ( R e. Ring -> ( Unit ` R ) C_ E )"),
        ("ur", "adantr", "ur0", f"|- ( {A2} -> ( Unit ` R ) C_ E )"),
        ("bw", "sseldd", "ur zu"),
        ("ib", "impbida", "fw bw"),
        ("zr", "0ring01eqbi", "b 0 u",
         f"|- ( R e. Ring -> ( B ~~ 1o <-> {ONE} = .0. ) )"),
        ("qed", "bitr4d", "ib zr"),
    ],
    closed=True,
)

# IsLeftRegular.pow.
CX = "( ph /\\ x e. E /\\ y e. E )"
rrgexpcl = thm(
    "rrgexpcl", "IsLeftRegular.pow", RBASIC,
    "Any power of a left-regular element is left-regular.",
    "e p r xe n0", "( N .^ X ) e. E",
    eqid("b", BG) + eqid("t", T) + eqid("z", ZG) + mgp() + [
        ("g0", "ringmgp", "mg", f"|- ( R e. Ring -> {MG} e. Mnd )"),
        ("g", "syl", "r g0"),
        ("ss0", "rrgss", "e b", f"|- E C_ {BG}"),
        ("ss", "a1i", "ss0", f"|- ( ph -> E C_ {BG} )"),
        ("cr", "3ad2ant1", "r", f"|- ( {CX} -> R e. Ring )"),
        ("cx", "simp2", "", f"|- ( {CX} -> x e. E )"),
        ("cye", "simp3", "", f"|- ( {CX} -> y e. E )"),
        ("cy", "sselid", "ss0 cye"),
        ("cm", "rrgmulb", "e b t z cr cx cy",
         f"|- ( {CX} -> ( ( x {T} y ) e. E <-> y e. E ) )"),
        ("cl", "mpbird", "cye cm"),
        ("u", "eqid", "", f"|- {ONE} = {ONE}"),
        ("iv", "ringidval", "mg u", f"|- {ONE} = ( 0g ` {MG} )"),
    ] + onee("o", r="r") + [
        ("c00", "mulgnn0subcl", "mb p mp g ss cl iv o",
         "|- ( ( ph /\\ N e. NN0 /\\ X e. E ) -> ( N .^ X ) e. E )"),
        ("i", "id", "", "|- ( ph -> ph )"),
        ("qed", "syl3anc", "i n0 xe c00"),
    ],
    dvs(["x", "y"], ["E", "N", "R", "X", "ph", ".^"]),
)

# IsLeftRegular.pow_iff.
F = "( ph /\\ ( N .^ X ) e. E )"
G = "( ph /\\ X e. E )"
rrgexpb = thm(
    "rrgexpb", "IsLeftRegular.pow__iff", RBASIC,
    "A positive power of an element is left-regular iff the element is.",
    "e b p r x nn", "( ( N .^ X ) e. E <-> X e. E )",
    eqid("t", T) + eqid("z", ZG) + mgp() + [
        ("g0", "ringmgp", "mg", f"|- ( R e. Ring -> {MG} e. Mnd )"),
        ("g", "syl", "r g0"),
        ("n1", "nnm1nn0", "", "|- ( N e. NN -> ( N - 1 ) e. NN0 )"),
        ("m", "syl", "nn n1"),
        ("nc", "nncnd", "nn"),
        ("np0", "npcan1", "", "|- ( N e. CC -> ( ( N - 1 ) + 1 ) = N )"),
        ("np", "syl", "nc np0"),
        ("p10", "mulgnn0p1", "mb p mp",
         f"|- ( ( {MG} e. Mnd /\\ ( N - 1 ) e. NN0 /\\ X e. B ) -> "
         f"( ( ( N - 1 ) + 1 ) .^ X ) = "
         f"( ( ( N - 1 ) .^ X ) {T} X ) )"),
        ("p1", "syl3anc", "g m x p10"),
        ("o", "oveq1d", "np",
         "|- ( ph -> ( ( ( N - 1 ) + 1 ) .^ X ) = ( N .^ X ) )"),
        ("q", "eqtr3d", "o p1"),
        ("pc", "mulgnn0cld", "mb p g m x"),
        ("fr", "adantr", "r", f"|- ( {F} -> R e. Ring )"),
        ("fp", "adantr", "pc", f"|- ( {F} -> ( ( N - 1 ) .^ X ) e. B )"),
        ("fx", "adantr", "x", f"|- ( {F} -> X e. B )"),
        ("fq", "adantr", "q",
         f"|- ( {F} -> ( N .^ X ) = ( ( ( N - 1 ) .^ X ) {T} X ) )"),
        ("fe", "simpr", "", f"|- ( {F} -> ( N .^ X ) e. E )"),
        ("fm", "eqeltrrd", "fq fe"),
        ("fw", "rrgfacr", "e b t z fr fp fx fm"),
        ("gr", "adantr", "r", f"|- ( {G} -> R e. Ring )"),
        ("ge", "simpr", "", f"|- ( {G} -> X e. E )"),
        ("nn0", "nnnn0d", "nn"),
        ("gn", "adantr", "nn0", f"|- ( {G} -> N e. NN0 )"),
        ("bw", "rrgexpcl", "e p gr ge gn"),
        ("qed", "impbida", "fw bw"),
    ],
)

# mem_nonZeroDivisors_of_injective.
D = "( ( ph /\\ y e. B ) /\\ ( X .x. y ) = .0. )"
C = "( ph /\\ y e. B )"
TS = "( .r ` S )"
ZS = "( 0g ` S )"
rhmf1rrg = thm(
    "rhmf1rrg", "mem__nonZeroDivisors__of__injective", GZNZD,
    "An element whose image under an injective ring homomorphism is "
    "left-regular is itself left-regular.  Mathlib states it for two-sided "
    "non-zero-divisors; the same proof gives the left-sided form.",
    "e k b c t 0 f f1 x fxk", "X e. E",
    eqid("ts", TS) + eqid("zs", ZS) + [
        ("df", "ad2antrr", "f", f"|- ( {D} -> F e. ( R RingHom S ) )"),
        ("d1", "ad2antrr", "f1", f"|- ( {D} -> F : B -1-1-> C )"),
        ("dx", "ad2antrr", "x", f"|- ( {D} -> X e. B )"),
        ("dk", "ad2antrr", "fxk", f"|- ( {D} -> ( F ` X ) e. K )"),
        ("dw", "simplr", "", f"|- ( {D} -> y e. B )"),
        ("dh", "simpr", "", f"|- ( {D} -> ( X .x. y ) = .0. )"),
        ("fm0", "rhmmul", "b t ts",
         f"|- ( ( F e. ( R RingHom S ) /\\ X e. B /\\ y e. B ) -> "
         f"( F ` ( X .x. y ) ) = ( ( F ` X ) {TS} ( F ` y ) ) )"),
        ("fm", "syl3anc", "df dx dw fm0"),
        ("fh", "fveq2d", "dh",
         f"|- ( {D} -> ( F ` ( X .x. y ) ) = ( F ` .0. ) )"),
        ("f00", "rhm0", "0 zs",
         f"|- ( F e. ( R RingHom S ) -> ( F ` .0. ) = {ZS} )"),
        ("f0", "syl", "df f00"),
        ("fz", "eqtrd", "fh f0"),
        ("q", "eqtr3d", "fm fz"),
        ("rs0", "rhmrcl2", "",
         "|- ( F e. ( R RingHom S ) -> S e. Ring )"),
        ("rs", "syl", "df rs0"),
        ("rr0", "rhmrcl1", "",
         "|- ( F e. ( R RingHom S ) -> R e. Ring )"),
        ("rr", "syl", "df rr0"),
        ("ff0", "rhmf", "b c", "|- ( F e. ( R RingHom S ) -> F : B --> C )"),
        ("ff", "syl", "df ff0"),
        ("fy", "ffvelcdmd", "ff dw"),
        ("re0", "rrgeq0", "k c ts zs",
         f"|- ( ( S e. Ring /\\ ( F ` X ) e. K /\\ ( F ` y ) e. C ) -> "
         f"( ( ( F ` X ) {TS} ( F ` y ) ) = {ZS} <-> "
         f"( F ` y ) = {ZS} ) )"),
        ("re", "syl3anc", "rs dk fy re0"),
        ("fy0", "mpbid", "q re"),
        ("fe", "eqtr4d", "fy0 f0"),
        ("z0", "ring0cl", "b 0", "|- ( R e. Ring -> .0. e. B )"),
        ("zb", "syl", "rr z0"),
        ("f1v0", "f1fveq", "",
         "|- ( ( F : B -1-1-> C /\\ ( y e. B /\\ .0. e. B ) ) -> "
         "( ( F ` y ) = ( F ` .0. ) <-> y = .0. ) )"),
        ("f1v", "syl12anc", "d1 dw zb f1v0"),
        ("w0", "mpbid", "fe f1v"),
        ("im", "ex", "w0",
         f"|- ( {C} -> ( ( X .x. y ) = .0. -> y = .0. ) )"),
        ("al", "ralrimiva", "im"),
        ("is", "isrrg", "e b t 0",
         "|- ( X e. E <-> ( X e. B /\\ "
         "A. y e. B ( ( X .x. y ) = .0. -> y = .0. ) ) )"),
        ("qed", "sylanbrc", "x al is"),
    ],
    dvs(["y"], ["B", "C", "E", "F", "K", "R", "S", "X", "ph", ".x.",
                ".0."]),
)

# pow_eq_zero_of_le.
ringexpeq0le = thm(
    "ringexpeq0le", "pow__eq__zero__of__le", GZBASIC,
    "If a power of an element is zero, so is every higher power.",
    "b 0 p r x m0 n0 le mx0", "( N .^ X ) = .0.",
    eqid("t", T) + mgp() + [
        ("g0", "ringmgp", "mg", f"|- ( R e. Ring -> {MG} e. Mnd )"),
        ("g", "syl", "r g0"),
        ("k0", "nn0sub2", "",
         "|- ( ( M e. NN0 /\\ N e. NN0 /\\ M <_ N ) -> ( N - M ) e. NN0 )"),
        ("k", "syl3anc", "m0 n0 le k0"),
        ("nc", "nn0cnd", "n0"),
        ("mc", "nn0cnd", "m0"),
        ("np", "npcand", "nc mc"),
        ("dr0", "mulgnn0dir", "mb p mp",
         f"|- ( ( {MG} e. Mnd /\\ ( ( N - M ) e. NN0 /\\ M e. NN0 /\\ "
         f"X e. B ) ) -> ( ( ( N - M ) + M ) .^ X ) = "
         f"( ( ( N - M ) .^ X ) {T} ( M .^ X ) ) )"),
        ("dr", "syl13anc", "g k m0 x dr0"),
        ("o", "oveq1d", "np",
         "|- ( ph -> ( ( ( N - M ) + M ) .^ X ) = ( N .^ X ) )"),
        ("q1", "eqtr3d", "o dr"),
        ("o2", "oveq2d", "mx0",
         f"|- ( ph -> ( ( ( N - M ) .^ X ) {T} ( M .^ X ) ) = "
         f"( ( ( N - M ) .^ X ) {T} .0. ) )"),
        ("kc", "mulgnn0cld", "mb p g k x"),
        ("rz", "ringrzd", "b t 0 r kc"),
        ("qed", "3eqtrd", "q1 o2 rz"),
    ],
)

# eq_zero_of_pow_eq_zero (in a domain).
F = "( ph /\\ X =/= .0. )"
domnexpeq0 = thm(
    "domnexpeq0", "eq__zero__of__pow__eq__zero", GZBASIC,
    "In a domain, an element with a zero power is zero.  Mathlib states it "
    "for reduced monoids, and every domain is reduced.  Compare "
    "~ domnmsq0 .",
    "b 0 p rd x n0 nx0", "X = .0.",
    eqid("e", RL) + [
        ("fd", "adantr", "rd", f"|- ( {F} -> R e. Domn )"),
        ("fx", "adantr", "x", f"|- ( {F} -> X e. B )"),
        ("fn", "simpr", "", f"|- ( {F} -> X =/= .0. )"),
        ("fe0", "domnrrg", "b e 0",
         f"|- ( ( R e. Domn /\\ X e. B /\\ X =/= .0. ) -> X e. {RL} )"),
        ("fe", "syl3anc", "fd fx fn fe0"),
        ("dr0", "domnring", "", "|- ( R e. Domn -> R e. Ring )"),
        ("fr", "syl", "fd dr0"),
        ("fnn", "adantr", "n0", f"|- ( {F} -> N e. NN0 )"),
        ("pe", "rrgexpcl", "e p fr fe fnn"),
        ("dz0", "domnnzr", "", "|- ( R e. Domn -> R e. NzRing )"),
        ("fz", "syl", "fd dz0"),
        ("ne0", "rrgn0", "e 0",
         f"|- ( ( R e. NzRing /\\ ( N .^ X ) e. {RL} ) -> "
         f"( N .^ X ) =/= .0. )"),
        ("ne", "syl2anc", "fz pe ne0"),
        ("im", "ex", "ne",
         "|- ( ph -> ( X =/= .0. -> ( N .^ X ) =/= .0. ) )"),
        ("c4", "necon4d", "im"),
        ("qed", "mpd", "nx0 c4"),
    ],
)

# pow_eq_zero_iff (in a domain).
F = "( ph /\\ ( N .^ X ) = .0. )"
G = "( ph /\\ X = .0. )"
domnexpeq0b = thm(
    "domnexpeq0b", "pow__eq__zero__iff", GZBASIC,
    "In a domain, a positive power of an element is zero iff the element "
    "is zero.  Mathlib states it for reduced monoids, and every domain is "
    "reduced.",
    "b 0 p rd x nn", "( ( N .^ X ) = .0. <-> X = .0. )",
    eqid("t", T) + mgp() + [
        ("fd", "adantr", "rd", f"|- ( {F} -> R e. Domn )"),
        ("fx", "adantr", "x", f"|- ( {F} -> X e. B )"),
        ("nn0", "nnnn0d", "nn"),
        ("fn", "adantr", "nn0", f"|- ( {F} -> N e. NN0 )"),
        ("fh", "simpr", "", f"|- ( {F} -> ( N .^ X ) = .0. )"),
        ("fw", "domnexpeq0", "b 0 p fd fx fn fh"),
        ("dr0", "domnring", "", "|- ( R e. Domn -> R e. Ring )"),
        ("gr0", "adantr", "rd", f"|- ( {G} -> R e. Domn )"),
        ("gr", "syl", "gr0 dr0"),
        ("z0", "ring0cl", "b 0", "|- ( R e. Ring -> .0. e. B )"),
        ("gz", "syl", "gr z0"),
        ("o1", "1nn0", "", "|- 1 e. NN0"),
        ("go", "a1i", "o1", f"|- ( {G} -> 1 e. NN0 )"),
        ("gn", "adantr", "nn0", f"|- ( {G} -> N e. NN0 )"),
        ("le0", "nnge1", "", "|- ( N e. NN -> 1 <_ N )"),
        ("le1", "syl", "nn le0"),
        ("gle", "adantr", "le1", f"|- ( {G} -> 1 <_ N )"),
        ("m10", "mulg1", "mb p",
         "|- ( .0. e. B -> ( 1 .^ .0. ) = .0. )"),
        ("g1", "syl", "gz m10"),
        ("gp", "ringexpeq0le", "b 0 p gr gz go gn gle g1",
         "|- ( ( ph /\\ X = .0. ) -> ( N .^ .0. ) = .0. )"),
        ("gh", "simpr", "", f"|- ( {G} -> X = .0. )"),
        ("go2", "oveq2d", "gh",
         f"|- ( {G} -> ( N .^ X ) = ( N .^ .0. ) )"),
        ("bw", "eqtrd", "go2 gp"),
        ("qed", "impbida", "fw bw"),
    ],
)

# IsUnit.not_isNilpotent.
unitexpne0 = thm(
    "unitexpne0", "IsUnit.not__isNilpotent", NILB,
    "In a nonzero ring, no power of a unit is zero, that is, a unit is not "
    "nilpotent.  The contrapositive is Mathlib's IsNilpotent.not__isUnit .",
    "un p 0 rn xu n0", "( N .^ X ) =/= .0.",
    eqid("u", ONE) + eqid("mg", MG) + [
        ("r0", "nzrring", "", "|- ( R e. NzRing -> R e. Ring )"),
        ("r", "syl", "rn r0"),
        ("s0", "unitsubm", "un mg",
         f"|- ( R e. Ring -> U e. ( SubMnd ` {MG} ) )"),
        ("s", "syl", "r s0"),
        ("pu0", "submmulgcl", "p",
         f"|- ( ( U e. ( SubMnd ` {MG} ) /\\ N e. NN0 /\\ X e. U ) -> "
         f"( N .^ X ) e. U )"),
        ("pu", "syl3anc", "s n0 xu pu0"),
        ("z0", "0unit", "un 0 u",
         f"|- ( R e. Ring -> ( .0. e. U <-> {ONE} = .0. ) )"),
        ("z", "syl", "r z0"),
        ("nz0", "nzrnz", "u 0", f"|- ( R e. NzRing -> {ONE} =/= .0. )"),
        ("nz", "syl", "rn nz0"),
        ("nq", "neneqd", "nz"),
        ("nu", "mtbird", "nq z"),
        ("ne0", "nelne2", "",
         "|- ( ( ( N .^ X ) e. U /\\ -. .0. e. U ) -> "
         "( N .^ X ) =/= .0. )"),
        ("qed", "syl2anc", "pu nu ne0"),
    ],
)

# isIdempotentElem_iff_mul_one_sub_self.
ringidmmul1sub = thm(
    "ringidmmul1sub", "isIdempotentElem__iff__mul__one__sub__self", RIDM,
    "An element is idempotent iff its product with its complement "
    "` ( .1. .- X ) ` is zero.",
    "b t 0 u m r x", "( ( X .x. X ) = X <-> ( X .x. ( .1. .- X ) ) = .0. )",
    [
        ("o0", "ringidcl", "b u", "|- ( R e. Ring -> .1. e. B )"),
        ("o", "syl", "r o0"),
        ("g", "ringgrpd", "r"),
        ("sd", "ringsubdi", "b t m r x o x"),
        ("ri", "ringridmd", "b t u r x"),
        ("o2", "oveq1d", "ri",
         "|- ( ph -> ( ( X .x. .1. ) .- ( X .x. X ) ) = "
         "( X .- ( X .x. X ) ) )"),
        ("q", "eqtrd", "sd o2"),
        ("e1", "eqeq1d", "q",
         "|- ( ph -> ( ( X .x. ( .1. .- X ) ) = .0. <-> "
         "( X .- ( X .x. X ) ) = .0. ) )"),
        ("xx", "ringcld", "b t r x x"),
        ("s00", "grpsubeq0", "b 0 m",
         "|- ( ( R e. Grp /\\ X e. B /\\ ( X .x. X ) e. B ) -> "
         "( ( X .- ( X .x. X ) ) = .0. <-> X = ( X .x. X ) ) )"),
        ("s0", "syl3anc", "g x xx s00"),
        ("ec", "eqcom", "", "|- ( X = ( X .x. X ) <-> ( X .x. X ) = X )"),
        ("s1", "bitrdi", "s0 ec"),
        ("qed", "bitr2d", "e1 s1"),
    ],
)

# isIdempotentElem_iff_one_sub_mul_self.
ringidm1submul = thm(
    "ringidm1submul", "isIdempotentElem__iff__one__sub__mul__self", RIDM,
    "An element is idempotent iff the product of its complement "
    "` ( .1. .- X ) ` with it is zero.",
    "b t 0 u m r x", "( ( X .x. X ) = X <-> ( ( .1. .- X ) .x. X ) = .0. )",
    [
        ("o0", "ringidcl", "b u", "|- ( R e. Ring -> .1. e. B )"),
        ("o", "syl", "r o0"),
        ("g", "ringgrpd", "r"),
        ("sd", "ringsubdir", "b t m r o x x"),
        ("li", "ringlidmd", "b t u r x"),
        ("o2", "oveq1d", "li",
         "|- ( ph -> ( ( .1. .x. X ) .- ( X .x. X ) ) = "
         "( X .- ( X .x. X ) ) )"),
        ("q", "eqtrd", "sd o2"),
        ("e1", "eqeq1d", "q",
         "|- ( ph -> ( ( ( .1. .- X ) .x. X ) = .0. <-> "
         "( X .- ( X .x. X ) ) = .0. ) )"),
        ("xx", "ringcld", "b t r x x"),
        ("s00", "grpsubeq0", "b 0 m",
         "|- ( ( R e. Grp /\\ X e. B /\\ ( X .x. X ) e. B ) -> "
         "( ( X .- ( X .x. X ) ) = .0. <-> X = ( X .x. X ) ) )"),
        ("s0", "syl3anc", "g x xx s00"),
        ("ec", "eqcom", "", "|- ( X = ( X .x. X ) <-> ( X .x. X ) = X )"),
        ("s1", "bitrdi", "s0 ec"),
        ("qed", "bitr2d", "e1 s1"),
    ],
)

# IsIdempotentElem.one_sub_iff.
ringidm1subb = thm(
    "ringidm1subb", "IsIdempotentElem.one__sub__iff", RIDM,
    "The complement ` ( .1. .- X ) ` of an element is idempotent iff the "
    "element is.  This includes Mathlib's IsIdempotentElem.one__sub .",
    "b t u m r x",
    "( ( ( .1. .- X ) .x. ( .1. .- X ) ) = ( .1. .- X ) <-> "
    "( X .x. X ) = X )",
    eqid("z", ZG) + [
        ("o0", "ringidcl", "b u", "|- ( R e. Ring -> .1. e. B )"),
        ("o", "syl", "r o0"),
        ("g", "ringgrpd", "r"),
        ("y", "grpsubcld", "b m g o x"),
        ("a", "ringidmmul1sub", "b t z u m r y",
         "|- ( ph -> ( ( ( .1. .- X ) .x. ( .1. .- X ) ) = ( .1. .- X ) <-> "
         f"( ( .1. .- X ) .x. ( .1. .- ( .1. .- X ) ) ) = {ZG} ) )"),
        ("ab0", "ringabl", "", "|- ( R e. Ring -> R e. Abel )"),
        ("ab", "syl", "r ab0"),
        ("nn", "ablnncan", "b m ab o x"),
        ("o2", "oveq2d", "nn",
         "|- ( ph -> ( ( .1. .- X ) .x. ( .1. .- ( .1. .- X ) ) ) = "
         "( ( .1. .- X ) .x. X ) )"),
        ("e1", "eqeq1d", "o2",
         f"|- ( ph -> ( ( ( .1. .- X ) .x. ( .1. .- ( .1. .- X ) ) ) = {ZG}"
         f" <-> ( ( .1. .- X ) .x. X ) = {ZG} ) )"),
        ("c", "ringidm1submul", "b t z u m r x",
         f"|- ( ph -> ( ( X .x. X ) = X <-> "
         f"( ( .1. .- X ) .x. X ) = {ZG} ) )"),
        ("e2", "bitrd", "a e1"),
        ("qed", "bitr4d", "e2 c"),
    ],
)

# IsIdempotentElem.pow_eq.
CX = "( ph /\\ x e. { X } /\\ y e. { X } )"
ringidmexp = thm(
    "ringidmexp", "IsIdempotentElem.pow__eq", GIDM,
    "Every positive power of an idempotent element is the element "
    "itself.  This includes Mathlib's IsIdempotentElem.pow__succ__eq .",
    "b t p r x ide nn", "( N .^ X ) = X",
    mgp() + [
        ("g0", "ringmgp", "mg", f"|- ( R e. Ring -> {MG} e. Mnd )"),
        ("g", "syl", "r g0"),
        ("ss", "snssd", "x"),
        ("cx", "simp2", "", f"|- ( {CX} -> x e. {{ X }} )"),
        ("cy", "simp3", "", f"|- ( {CX} -> y e. {{ X }} )"),
        ("cx1", "elsni", "", "|- ( x e. { X } -> x = X )"),
        ("cx2", "syl", "cx cx1"),
        ("cy1", "elsni", "", "|- ( y e. { X } -> y = X )"),
        ("cy2", "syl", "cy cy1"),
        ("co", "oveq12d", "cx2 cy2",
         f"|- ( {CX} -> ( x .x. y ) = ( X .x. X ) )"),
        ("ci", "3ad2ant1", "ide", f"|- ( {CX} -> ( X .x. X ) = X )"),
        ("ce", "eqtrd", "co ci"),
        ("sn0", "snidg", "", "|- ( X e. B -> X e. { X } )"),
        ("sn", "syl", "x sn0"),
        ("csn", "3ad2ant1", "sn", f"|- ( {CX} -> X e. {{ X }} )"),
        ("cl", "eqeltrd", "ce csn"),
        ("c00", "mulgnnsubcl", "mb p mp g ss cl",
         "|- ( ( ph /\\ N e. NN /\\ X e. { X } ) -> "
         "( N .^ X ) e. { X } )"),
        ("i", "id", "", "|- ( ph -> ph )"),
        ("c0", "syl3anc", "i nn sn c00"),
        ("e0", "elsni", "", "|- ( ( N .^ X ) e. { X } -> ( N .^ X ) = X )"),
        ("qed", "syl", "c0 e0"),
    ],
    dvs(["x", "y"], ["B", "N", "R", "X", "ph", ".x.", ".^"]),
)

# IsIdempotentElem.eq_zero_of_isNilpotent.
F = "( ph /\\ N e. NN )"
G = "( ph /\\ N = 0 )"
ringidmnil = thm(
    "ringidmnil", "IsIdempotentElem.eq__zero__of__isNilpotent", NILB,
    "An idempotent element with a zero power is zero.",
    "b t 0 p r x ide n0 nx0", "X = .0.",
    eqid("u", ONE) + eqid("mg", MG) + [
        ("mb", "mgpbas", "mg b"),
        ("fr", "adantr", "r", f"|- ( {F} -> R e. Ring )"),
        ("fx", "adantr", "x", f"|- ( {F} -> X e. B )"),
        ("fi", "adantr", "ide", f"|- ( {F} -> ( X .x. X ) = X )"),
        ("fn", "simpr", "", f"|- ( {F} -> N e. NN )"),
        ("fe", "ringidmexp", "b t p fr fx fi fn"),
        ("fh", "adantr", "nx0", f"|- ( {F} -> ( N .^ X ) = .0. )"),
        ("c1", "eqtr3d", "fe fh"),
        ("gr", "adantr", "r", f"|- ( {G} -> R e. Ring )"),
        ("gx", "adantr", "x", f"|- ( {G} -> X e. B )"),
        ("gn", "simpr", "", f"|- ( {G} -> N = 0 )"),
        ("go", "oveq1d", "gn", f"|- ( {G} -> ( N .^ X ) = ( 0 .^ X ) )"),
        ("iv", "ringidval", "mg u", f"|- {ONE} = ( 0g ` {MG} )"),
        ("m00", "mulg0", "mb iv p", f"|- ( X e. B -> ( 0 .^ X ) = {ONE} )"),
        ("m0", "syl", "gx m00"),
        ("g1", "eqtrd", "go m0"),
        ("gh", "adantr", "nx0", f"|- ( {G} -> ( N .^ X ) = .0. )"),
        ("g10", "eqtr3d", "g1 gh"),
        ("li", "ringlidmd", "b t u gr gx"),
        ("lo", "oveq1d", "g10",
         f"|- ( {G} -> ( {ONE} .x. X ) = ( .0. .x. X ) )"),
        ("lz", "ringlzd", "b t 0 gr gx"),
        ("l0", "eqtrd", "lo lz"),
        ("c2", "eqtr3d", "li l0"),
        ("o0", "elnn0", "", "|- ( N e. NN0 <-> ( N e. NN \\/ N = 0 ) )"),
        ("o", "sylib", "n0 o0"),
        ("qed", "mpjaodan", "c1 c2 o"),
    ],
)

ALL = [
    rrglcan, rrgmuleql, rrgfacr, rrgmulb, rrglinv, rrgn0, rrg0, rrgexpcl,
    rrgexpb, rhmf1rrg, ringexpeq0le, domnexpeq0, domnexpeq0b, unitexpne0,
    ringidmmul1sub, ringidm1submul, ringidm1subb, ringidmexp, ringidmnil,
]
