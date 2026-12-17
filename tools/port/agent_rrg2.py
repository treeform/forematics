"""Nilpotent and idempotent ring elements under products, negation and ring
homomorphisms, and left-regular elements of domains, from Mathlib.

As in agent_rrg.py, nilpotent and idempotent statements carry the hypotheses
` ( N .^ X ) = .0. ` and ` ( X .x. X ) = X ` , where
` .^ = ( .g `` ( mulGrp `` R ) ) ` , and commuting elements carry
` ( X .x. Y ) = ( Y .x. X ) ` .  ` ( RLReg `` R ) ` is Mathlib's
nonZeroDivisorsLeft, which is all of nonZeroDivisors in a domain.
"""
AUTHOR = "opus"
NILD = "Mathlib.RingTheory.Nilpotent.Defs"
NILB = "Mathlib.RingTheory.Nilpotent.Basic"
GIDM = "Mathlib.Algebra.Group.Idempotent"
GZNZD = "Mathlib.Algebra.GroupWithZero.NonZeroDivisors"
HYPS = {
    "e": "|- E = ( RLReg ` R )",
    "b": "|- B = ( Base ` R )",
    "t": "|- .x. = ( .r ` R )",
    "0": "|- .0. = ( 0g ` R )",
    "p": "|- .^ = ( .g ` ( mulGrp ` R ) )",
    "i": "|- I = ( invg ` R )",
    "r": "|- ( ph -> R e. Ring )",
    "rn": "|- ( ph -> R e. NzRing )",
    "x": "|- ( ph -> X e. B )",
    "y": "|- ( ph -> Y e. B )",
    "xe": "|- ( ph -> X e. E )",
    "n0": "|- ( ph -> N e. NN0 )",
    "xy": "|- ( ph -> ( X .x. Y ) = ( Y .x. X ) )",
    "nx0": "|- ( ph -> ( N .^ X ) = .0. )",
    "ny0": "|- ( ph -> ( N .^ Y ) = .0. )",
    "ide": "|- ( ph -> ( X .x. X ) = X )",
    "idy": "|- ( ph -> ( Y .x. Y ) = Y )",
    # Ring homomorphisms.
    "c": "|- C = ( Base ` S )",
    "k": "|- K = ( RLReg ` S )",
    "z": "|- Z = ( 0g ` S )",
    "q": "|- .X. = ( .g ` ( mulGrp ` S ) )",
    "ts": "|- .X. = ( .r ` S )",
    "f": "|- ( ph -> F e. ( R RingHom S ) )",
    "f1": "|- ( ph -> F : B -1-1-> C )",
    "sd": "|- ( ph -> S e. Domn )",
}

# Internal stand-ins for classes that do not occur in a statement.
T = "( .r ` R )"
MG = "( mulGrp ` R )"
MS = "( mulGrp ` S )"
ONE = "( 1r ` R )"


def thm(label, lean, module, text, hyps, concl, steps, closed=False):
    """Packs one theorem, in deduction form unless ` closed ` ."""
    return dict(
        label=label, lean=lean, module=module, text=text,
        hyps=[(h, HYPS[h]) for h in hyps.split()],
        concl=concl if closed else f"|- ( ph -> {concl} )", steps=steps,
    )


def eqid(name, cls):
    """Supplies a definition hypothesis by reflexivity."""
    return [(name, "eqid", "", f"|- {cls} = {cls}")]


def mgp(t="t"):
    """Base set, operation and monoid property of the multiplicative monoid."""
    return eqid("mg", MG) + [
        ("mb", "mgpbas", "mg b"),
        ("mp", "mgpplusg", f"mg {t}"),
        ("g0", "ringmgp", "mg", f"|- ( R e. Ring -> {MG} e. Mnd )"),
        ("g", "syl", "r g0"),
    ]


def powdi(t):
    """Steps for ` ( N .^ ( X .x. Y ) ) = ( ( N .^ X ) .x. ( N .^ Y ) ) ` ."""
    return [
        ("a", "3jca", "n0 x y",
         "|- ( ph -> ( N e. NN0 /\\ X e. B /\\ Y e. B ) )"),
        ("di0", "mndmulgdi", "mb p mp",
         f"|- ( ( {MG} e. Mnd /\\ ( N e. NN0 /\\ X e. B /\\ Y e. B ) /\\ "
         f"( X {t} Y ) = ( Y {t} X ) ) -> ( N .^ ( X {t} Y ) ) = "
         f"( ( N .^ X ) {t} ( N .^ Y ) ) )"),
        ("di", "syl3anc", "g a xy di0"),
    ]


# Commute.isNilpotent_mul_right.
ringnilmulr = thm(
    "ringnilmulr", "Commute.isNilpotent__mul__right", NILD,
    "If an element commutes with a nilpotent element, their product is "
    "nilpotent: the same power vanishes.",
    "b t 0 p r x y xy n0 nx0", "( N .^ ( X .x. Y ) ) = .0.",
    mgp() + powdi(".x.") + [
        ("e1", "oveq1d", "nx0",
         "|- ( ph -> ( ( N .^ X ) .x. ( N .^ Y ) ) = "
         "( .0. .x. ( N .^ Y ) ) )"),
        ("ny0", "mulgnn0cl", "mb p",
         f"|- ( ( {MG} e. Mnd /\\ N e. NN0 /\\ Y e. B ) -> "
         "( N .^ Y ) e. B )"),
        ("ny", "syl3anc", "g n0 y ny0"),
        ("lz0", "ringlz", "b t 0",
         "|- ( ( R e. Ring /\\ ( N .^ Y ) e. B ) -> "
         "( .0. .x. ( N .^ Y ) ) = .0. )"),
        ("lz", "syl2anc", "r ny lz0"),
        ("qed", "3eqtrd", "di e1 lz"),
    ],
)

# Commute.isNilpotent_mul_left.
ringnilmull = thm(
    "ringnilmull", "Commute.isNilpotent__mul__left", NILD,
    "If an element commutes with a nilpotent element, their product is "
    "nilpotent, with the nilpotent factor on the right.  Compare "
    "~ ringnilmulr .",
    "b t 0 p r x y xy n0 ny0", "( N .^ ( X .x. Y ) ) = .0.",
    mgp() + powdi(".x.") + [
        ("e1", "oveq2d", "ny0",
         "|- ( ph -> ( ( N .^ X ) .x. ( N .^ Y ) ) = "
         "( ( N .^ X ) .x. .0. ) )"),
        ("nx0", "mulgnn0cl", "mb p",
         f"|- ( ( {MG} e. Mnd /\\ N e. NN0 /\\ X e. B ) -> "
         "( N .^ X ) e. B )"),
        ("nx", "syl3anc", "g n0 x nx0"),
        ("rz0", "ringrz", "b t 0",
         "|- ( ( R e. Ring /\\ ( N .^ X ) e. B ) -> "
         "( ( N .^ X ) .x. .0. ) = .0. )"),
        ("rz", "syl2anc", "r nx rz0"),
        ("qed", "3eqtrd", "di e1 rz"),
    ],
)

# IsNilpotent.neg.
M1 = f"( I ` {ONE} )"
ringnilneg = thm(
    "ringnilneg", "IsNilpotent.neg", NILB,
    "The negative of a nilpotent element is nilpotent: the same power "
    "vanishes.",
    "b 0 p i r x n0 nx0", "( N .^ ( I ` X ) ) = .0.",
    eqid("t", T) + eqid("u", ONE) + [
        ("o0", "ringidcl", "b u", f"|- ( R e. Ring -> {ONE} e. B )"),
        ("o", "syl", "r o0"),
        ("gr", "ringgrpd", "r"),
        ("m", "grpinvcld", "b i gr o", f"|- ( ph -> {M1} e. B )"),
        ("l", "ringlidmd", "b t u r x"),
        ("rr", "ringridmd", "b t u r x"),
        ("c1", "eqtr4d", "l rr",
         f"|- ( ph -> ( {ONE} {T} X ) = ( X {T} {ONE} ) )"),
        ("c", "ringcomnegl", "b t i r o x c1",
         f"|- ( ph -> ( {M1} {T} X ) = ( X {T} {M1} ) )"),
        ("z", "ringnilmull", "b t 0 p r m x c n0 nx0",
         f"|- ( ph -> ( N .^ ( {M1} {T} X ) ) = .0. )"),
        ("ng", "ringnegl", "b t u i r x",
         f"|- ( ph -> ( {M1} {T} X ) = ( I ` X ) )"),
        ("e", "oveq2d", "ng",
         f"|- ( ph -> ( N .^ ( {M1} {T} X ) ) = ( N .^ ( I ` X ) ) )"),
        ("qed", "eqtr3d", "e z"),
    ],
)

# IsNilpotent.map.
rhmnil = thm(
    "rhmnil", "IsNilpotent.map", NILD,
    "The image of a nilpotent element under a ring homomorphism is "
    "nilpotent: the same power vanishes.",
    "b 0 z p q f x n0 nx0", "( N .X. ( F ` X ) ) = Z",
    eqid("mg", MG) + eqid("ms", MS) + [
        ("mb", "mgpbas", "mg b"),
        ("h0", "rhmmhm", "mg ms",
         f"|- ( F e. ( R RingHom S ) -> F e. ( {MG} MndHom {MS} ) )"),
        ("h", "syl", "f h0"),
        ("e0", "mhmmulg", "mb p q",
         f"|- ( ( F e. ( {MG} MndHom {MS} ) /\\ N e. NN0 /\\ X e. B ) -> "
         "( F ` ( N .^ X ) ) = ( N .X. ( F ` X ) ) )"),
        ("e", "syl3anc", "h n0 x e0"),
        ("e2", "fveq2d", "nx0",
         "|- ( ph -> ( F ` ( N .^ X ) ) = ( F ` .0. ) )"),
        ("z0", "rhm0", "0 z",
         "|- ( F e. ( R RingHom S ) -> ( F ` .0. ) = Z )"),
        ("z1", "syl", "f z0"),
        ("e3", "eqtrd", "e2 z1"),
        ("qed", "eqtr3d", "e e3"),
    ],
)

# IsIdempotentElem.map.
rhmidm = thm(
    "rhmidm", "IsIdempotentElem.map", GIDM,
    "The image of an idempotent element under a ring homomorphism is "
    "idempotent.",
    "b t ts f x ide", "( ( F ` X ) .X. ( F ` X ) ) = ( F ` X )",
    [
        ("e0", "rhmmul", "b t ts",
         "|- ( ( F e. ( R RingHom S ) /\\ X e. B /\\ X e. B ) -> "
         "( F ` ( X .x. X ) ) = ( ( F ` X ) .X. ( F ` X ) ) )"),
        ("e", "syl3anc", "f x x e0"),
        ("e2", "fveq2d", "ide",
         "|- ( ph -> ( F ` ( X .x. X ) ) = ( F ` X ) )"),
        ("qed", "eqtr3d", "e e2"),
    ],
)

# IsIdempotentElem.mul_of_commute.
P = "( X .x. Y )"
ringidmmulcom = thm(
    "ringidmmulcom", "IsIdempotentElem.mul__of__commute", GIDM,
    "The product of two commuting idempotent elements is idempotent.",
    "b t r x y xy ide idy", f"( {P} .x. {P} ) = {P}",
    [
        ("pc", "ringcld", "b t r x y", f"|- ( ph -> {P} e. B )"),
        ("a1", "ringassd", "b t r x y pc",
         f"|- ( ph -> ( {P} .x. {P} ) = ( X .x. ( Y .x. {P} ) ) )"),
        ("a2", "ringassd", "b t r y x y",
         f"|- ( ph -> ( ( Y .x. X ) .x. Y ) = ( Y .x. {P} ) )"),
        ("a3", "oveq1d", "xy",
         f"|- ( ph -> ( {P} .x. Y ) = ( ( Y .x. X ) .x. Y ) )"),
        ("a4", "ringassd", "b t r x y y",
         f"|- ( ph -> ( {P} .x. Y ) = ( X .x. ( Y .x. Y ) ) )"),
        ("a5", "oveq2d", "idy",
         f"|- ( ph -> ( X .x. ( Y .x. Y ) ) = {P} )"),
        ("k1", "eqtrd", "a3 a2"),
        ("k2", "eqtr3d", "k1 a4"),
        ("k3", "eqtrd", "k2 a5", f"|- ( ph -> ( Y .x. {P} ) = {P} )"),
        ("b1", "oveq2d", "k3",
         f"|- ( ph -> ( X .x. ( Y .x. {P} ) ) = ( X .x. {P} ) )"),
        ("b2", "ringassd", "b t r x x y",
         f"|- ( ph -> ( ( X .x. X ) .x. Y ) = ( X .x. {P} ) )"),
        ("b3", "oveq1d", "ide",
         f"|- ( ph -> ( ( X .x. X ) .x. Y ) = {P} )"),
        ("b4", "eqtr3d", "b2 b3"),
        ("qed", "3eqtrd", "a1 b1 b4"),
    ],
)

# le_nonZeroDivisors_of_noZeroDivisors.
A = "( R e. Domn /\\ S C_ B /\\ -. .0. e. S )"
domnrrgss = thm(
    "domnrrgss", "le__nonZeroDivisors__of__noZeroDivisors", GZNZD,
    "In a domain, every subset of the base set not containing zero consists "
    "of left-regular elements.  Mathlib states it for submonoids.  Compare "
    "~ isdomn2 .",
    "b e 0", f"|- ( {A} -> S C_ E )",
    [
        ("s", "simp2", "", f"|- ( {A} -> S C_ B )"),
        ("n", "simp3", "", f"|- ( {A} -> -. .0. e. S )"),
        ("j", "jca", "s n"),
        ("sd0", "ssdifsn", "",
         "|- ( S C_ ( B \\ { .0. } ) <-> ( S C_ B /\\ -. .0. e. S ) )"),
        ("sd", "sylibr", "j sd0"),
        ("d0", "isdomn2", "b e 0",
         "|- ( R e. Domn <-> ( R e. NzRing /\\ ( B \\ { .0. } ) C_ E ) )"),
        ("d1", "simprbi", "d0"),
        ("r", "simp1", "", f"|- ( {A} -> R e. Domn )"),
        ("d2", "syl", "r d1"),
        ("qed", "sstrd", "sd d2"),
    ],
    closed=True,
)

# map_mem_nonZeroDivisors.
rhmrrg = thm(
    "rhmrrg", "map__mem__nonZeroDivisors", GZNZD,
    "An injective ring homomorphism from a nonzero ring into a domain maps "
    "left-regular elements to left-regular elements.  Mathlib states it for "
    "maps preserving zero.  Compare ~ rhmf1rrg .",
    "e k b c 0 z rn sd f f1 xe", "( F ` X ) e. K",
    [
        ("n00", "rrgn0", "e 0",
         "|- ( ( R e. NzRing /\\ X e. E ) -> X =/= .0. )"),
        ("n0", "syl2anc", "rn xe n00"),
        ("ss", "rrgss", "e b", "|- E C_ B"),
        ("ss1", "a1i", "ss", "|- ( ph -> E C_ B )"),
        ("xb", "sseldd", "ss1 xe"),
        ("r0", "nzrring", "", "|- ( R e. NzRing -> R e. Ring )"),
        ("r", "syl", "rn r0"),
        ("zb0", "ring0cl", "b 0", "|- ( R e. Ring -> .0. e. B )"),
        ("zb", "syl", "r zb0"),
        ("inj0", "f1fveq", "",
         "|- ( ( F : B -1-1-> C /\\ ( X e. B /\\ .0. e. B ) ) -> "
         "( ( F ` X ) = ( F ` .0. ) <-> X = .0. ) )"),
        ("inj", "syl12anc", "f1 xb zb inj0"),
        ("ne", "necon3bid", "inj"),
        ("ne1", "mpbird", "n0 ne"),
        ("z0", "rhm0", "0 z",
         "|- ( F e. ( R RingHom S ) -> ( F ` .0. ) = Z )"),
        ("z1", "syl", "f z0"),
        ("ne2", "neeq2d", "z1",
         "|- ( ph -> ( ( F ` X ) =/= ( F ` .0. ) <-> ( F ` X ) =/= Z ) )"),
        ("ne3", "mpbid", "ne1 ne2"),
        ("ff", "f1f", "", "|- ( F : B -1-1-> C -> F : B --> C )"),
        ("f2", "syl", "f1 ff"),
        ("fc", "ffvelcdmd", "f2 xb"),
        ("dr0", "domnrrg", "c k z",
         "|- ( ( S e. Domn /\\ ( F ` X ) e. C /\\ ( F ` X ) =/= Z ) -> "
         "( F ` X ) e. K )"),
        ("qed", "syl3anc", "sd fc ne3 dr0"),
    ],
)

# IsIdempotentElem.add_sub_mul_of_commute.
HYPS["pa"] = "|- .+ = ( +g ` R )"
HYPS["m"] = "|- .- = ( -g ` R )"
Q = f"( ( X .+ Y ) .- {P} )"
XC = f"( {ONE} .- X )"
YC = f"( {ONE} .- Y )"
QC = f"( {ONE} .- {Q} )"
XY = f"( {XC} .x. {YC} )"
ringidmaddsub = thm(
    "ringidmaddsub", "IsIdempotentElem.add__sub__mul__of__commute",
    "Mathlib.Algebra.Ring.Idempotent",
    "If two commuting elements are idempotent, so is their sum minus their "
    "product.  The proof writes its complement as the product of their "
    "complements.  Compare ~ ringidmmulcom .",
    "b t pa m r x y xy ide idy", f"( {Q} .x. {Q} ) = {Q}",
    eqid("u", ONE) + [
        ("o0", "ringidcl", "b u", f"|- ( R e. Ring -> {ONE} e. B )"),
        ("o", "syl", "r o0"),
        ("g", "ringgrpd", "r"),
        ("ab0", "ringabl", "", "|- ( R e. Ring -> R e. Abel )"),
        ("ab", "syl", "r ab0"),
        ("xc", "grpsubcld", "b m g o x", f"|- ( ph -> {XC} e. B )"),
        ("yc", "grpsubcld", "b m g o y", f"|- ( ph -> {YC} e. B )"),
        ("pc", "ringcld", "b t r x y", f"|- ( ph -> {P} e. B )"),
        ("sc", "grpcld", "b pa g x y", "|- ( ph -> ( X .+ Y ) e. B )"),
        ("qc", "grpsubcld", "b m g sc pc", f"|- ( ph -> {Q} e. B )"),
        # The complements commute.
        ("xl", "ringlidmd", "b t u r x"),
        ("xr", "ringridmd", "b t u r x"),
        ("cx1", "eqtr4d", "xr xl",
         f"|- ( ph -> ( X .x. {ONE} ) = ( {ONE} .x. X ) )"),
        ("cxy", "ringcomsubr", "b m t r x o y cx1 xy",
         f"|- ( ph -> ( X .x. {YC} ) = ( {YC} .x. X ) )"),
        ("yl", "ringlidmd", "b t u r yc"),
        ("yr", "ringridmd", "b t u r yc"),
        ("c1y", "eqtr4d", "yl yr",
         f"|- ( ph -> ( {ONE} .x. {YC} ) = ( {YC} .x. {ONE} ) )"),
        ("cm", "ringcomsubl", "b m t r o x yc c1y cxy",
         f"|- ( ph -> {XY} = ( {YC} .x. {XC} ) )"),
        # The product of the complements is the complement.
        ("s1", "ringsubdir", "b t m r o x yc",
         f"|- ( ph -> {XY} = ( ( {ONE} .x. {YC} ) .- ( X .x. {YC} ) ) )"),
        ("s2", "ringsubdi", "b t m r x o y",
         f"|- ( ph -> ( X .x. {YC} ) = ( ( X .x. {ONE} ) .- {P} ) )"),
        ("s3", "oveq1d", "xr",
         f"|- ( ph -> ( ( X .x. {ONE} ) .- {P} ) = ( X .- {P} ) )"),
        ("s4", "eqtrd", "s2 s3"),
        ("s5", "oveq12d", "yl s4",
         f"|- ( ph -> ( ( {ONE} .x. {YC} ) .- ( X .x. {YC} ) ) = "
         f"( {YC} .- ( X .- {P} ) ) )"),
        ("s6", "eqtrd", "s1 s5"),
        ("xp", "grpsubcld", "b m g x pc", f"|- ( ph -> ( X .- {P} ) e. B )"),
        ("s7", "ablsubsub4", "b pa m ab o y xp",
         f"|- ( ph -> ( {YC} .- ( X .- {P} ) ) = "
         f"( {ONE} .- ( Y .+ ( X .- {P} ) ) ) )"),
        ("s80", "grpaddsubass", "b pa m",
         f"|- ( ( R e. Grp /\\ ( Y e. B /\\ X e. B /\\ {P} e. B ) ) -> "
         f"( ( Y .+ X ) .- {P} ) = ( Y .+ ( X .- {P} ) ) )"),
        ("s8", "syl13anc", "g y x pc s80"),
        ("s90", "ablcom", "b pa",
         "|- ( ( R e. Abel /\\ Y e. B /\\ X e. B ) -> "
         "( Y .+ X ) = ( X .+ Y ) )"),
        ("s9", "syl3anc", "ab y x s90"),
        ("s10", "oveq1d", "s9",
         f"|- ( ph -> ( ( Y .+ X ) .- {P} ) = {Q} )"),
        ("s11", "eqtr3d", "s8 s10"),
        ("s12", "oveq2d", "s11",
         f"|- ( ph -> ( {ONE} .- ( Y .+ ( X .- {P} ) ) ) = {QC} )"),
        ("e", "3eqtrd", "s6 s7 s12", f"|- ( ph -> {XY} = {QC} )"),
        # Idempotence carries over.
        ("i10", "ringidm1subb", "b t u m r x",
         f"|- ( ph -> ( ( {XC} .x. {XC} ) = {XC} <-> ( X .x. X ) = X ) )"),
        ("i1", "mpbird", "ide i10"),
        ("i20", "ringidm1subb", "b t u m r y",
         f"|- ( ph -> ( ( {YC} .x. {YC} ) = {YC} <-> ( Y .x. Y ) = Y ) )"),
        ("i2", "mpbird", "idy i20"),
        ("mi", "ringidmmulcom", "b t r xc yc cm i1 i2",
         f"|- ( ph -> ( {XY} .x. {XY} ) = {XY} )"),
        ("e2", "oveq12d", "e e",
         f"|- ( ph -> ( {XY} .x. {XY} ) = ( {QC} .x. {QC} ) )"),
        ("e3", "eqeq12d", "e2 e",
         f"|- ( ph -> ( ( {XY} .x. {XY} ) = {XY} <-> "
         f"( {QC} .x. {QC} ) = {QC} ) )"),
        ("qi", "mpbid", "mi e3"),
        ("f", "ringidm1subb", "b t u m r qc",
         f"|- ( ph -> ( ( {QC} .x. {QC} ) = {QC} <-> ( {Q} .x. {Q} ) = {Q} ) )"),
        ("qed", "mpbid", "qi f"),
    ],
)

ALL = [ringnilmulr, ringnilmull, ringnilneg, rhmnil, rhmidm, ringidmmulcom,
       ringidmaddsub, domnrrgss, rhmrrg]
