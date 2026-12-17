"""Uniform convergence of sequences of functions, from Mathlib."""
AUTHOR = "opus"
UC = "Mathlib.Topology.UniformSpace.UniformConvergence"
T = "( ZZ>= ` M )"
UJ = "( ZZ>= ` j )"
UL = "( ~~>u ` S )"


def dv(bound, others):
    """Returns distinct variable lines for a list of bound variables."""
    b = " ".join(bound)
    return [f"$d {b} $."] + [f"$d {b} {v} $." for v in others]


HZ = ("z", f"|- Z = {T}")
HM = ("m", "|- ( ph -> M e. ZZ )")
HS = ("s", "|- ( ph -> S e. V )")
HF = ("f", "|- ( ph -> F : Z --> ( CC ^m S ) )")
HU = ("u", f"|- ( ph -> F {UL} G )")

CX = "( ( ph /\\ x e. RR+ ) /\\ z e. S )"
DG = "( ( G ` z ) - ( G ` z ) )"
PG = f"( abs ` {DG} ) < x"
KG = "( Z X. { G } )"
ulmconst = dict(
    label="ulmconst", lean="TendstoUniformlyOn.const__left", module=UC,
    text="A constant sequence of functions converges uniformly to its "
    "value.  Compare ~ ulm2 .",
    dvlines=dv(["j", "k", "x", "z"], ["G", "M", "S", "V", "Z", "ph"]),
    hyps=[
        HZ, HM,
        ("g", "|- ( ph -> G : S --> CC )"),
        HS,
    ],
    concl=f"|- ( ph -> {KG} {UL} G )",
    steps=[
        ("cx", "cnex", ""),
        ("cxa", "a1i", "cx", "|- ( ph -> CC e. _V )"),
        ("me", "elmapd", "cxa s",
         "|- ( ph -> ( G e. ( CC ^m S ) <-> G : S --> CC ) )"),
        ("ge", "mpbird", "g me"),
        ("fzi", "fconst6g", "",
         f"|- ( G e. ( CC ^m S ) -> {KG} : Z --> ( CC ^m S ) )"),
        ("ff", "syl", "ge fzi"),
        ("fvi", "fvconst2g", "",
         f"|- ( ( G e. ( CC ^m S ) /\\ k e. Z ) -> ( {KG} ` k ) = G )"),
        ("fv2", "sylan", "ge fvi"),
        ("fv3", "fveq1d", "fv2",
         f"|- ( ( ph /\\ k e. Z ) -> ( ( {KG} ` k ) ` z ) = ( G ` z ) )"),
        ("vb", "adantrr", "fv3",
         f"|- ( ( ph /\\ ( k e. Z /\\ z e. S ) ) -> "
         f"( ( {KG} ` k ) ` z ) = ( G ` z ) )"),
        ("va", "eqidd", "", "|- ( ( ph /\\ z e. S ) -> ( G ` z ) = "
         "( G ` z ) )"),
        ("b", "ulm2", "z m ff vb va g s",
         f"|- ( ph -> ( {KG} {UL} G <-> A. x e. RR+ E. j e. Z "
         f"A. k e. {UJ} A. z e. S {PG} ) )"),
        ("g2", "adantr", "g", "|- ( ( ph /\\ x e. RR+ ) -> G : S --> CC )"),
        ("gz", "ffvelcdmda", "g2", f"|- ( {CX} -> ( G ` z ) e. CC )"),
        ("sbi", "subid", "", f"|- ( ( G ` z ) e. CC -> {DG} = 0 )"),
        ("sb", "syl", "gz sbi"),
        ("ab", "fveq2d", "sb",
         f"|- ( {CX} -> ( abs ` {DG} ) = ( abs ` 0 ) )"),
        ("a0", "abs0", ""),
        ("ab0", "eqtrdi", "ab a0"),
        ("xr", "simplr", "", f"|- ( {CX} -> x e. RR+ )"),
        ("xpi", "rpgt0", "", "|- ( x e. RR+ -> 0 < x )"),
        ("xp", "syl", "xr xpi"),
        ("lt", "eqbrtrd", "ab0 xp"),
        ("ra", "ralrimiva", "lt",
         f"|- ( ( ph /\\ x e. RR+ ) -> A. z e. S {PG} )"),
        ("rk", "ralrimivw", "ra",
         f"|- ( ( ph /\\ x e. RR+ ) -> A. k e. {UJ} A. z e. S {PG} )"),
        ("rj", "ralrimivw", "rk",
         f"|- ( ( ph /\\ x e. RR+ ) -> A. j e. Z A. k e. {UJ} "
         f"A. z e. S {PG} )"),
        ("mi", "uzid", "", f"|- ( M e. ZZ -> M e. {T} )"),
        ("mt", "syl", "m mi"),
        ("mz", "eleqtrrdi", "mt z", "|- ( ph -> M e. Z )"),
        ("ne", "ne0d", "mz", "|- ( ph -> Z =/= (/) )"),
        ("ne2", "adantr", "ne", "|- ( ( ph /\\ x e. RR+ ) -> Z =/= (/) )"),
        ("exi", "r19.2z", "",
         f"|- ( ( Z =/= (/) /\\ A. j e. Z A. k e. {UJ} A. z e. S {PG} ) "
         f"-> E. j e. Z A. k e. {UJ} A. z e. S {PG} )"),
        ("exj", "syl2anc", "ne2 rj exi"),
        ("rx", "ralrimiva", "exj",
         f"|- ( ph -> A. x e. RR+ E. j e. Z A. k e. {UJ} "
         f"A. z e. S {PG} )"),
        ("qed", "mpbird", "rx b"),
    ],
)


def bv(v):
    """Returns the constant function ` ( S X. { ( H ` v ) } ) ` ."""
    return f"( S X. {{ ( H ` {v} ) }} )"


KH = f"( k e. Z |-> {bv('k')} )"
SA = "( S X. { A } )"
PA = "( abs ` ( ( H ` m ) - A ) ) < x"
P2 = "( ph /\\ ( m e. Z /\\ z e. S ) )"
climulm = dict(
    label="climulm", lean="Filter.Tendsto.tendstoUniformlyOn__const",
    module=UC,
    text="If a sequence ` H ` converges to ` A ` , then the sequence of "
    "constant functions with values ` ( H `` k ) ` converges uniformly to "
    "the constant function with value ` A ` .  Compare ~ ulmconst .",
    dvlines=dv(["j", "k", "m", "x", "z"],
               ["A", "H", "M", "S", "V", "Z", "ph"]),
    hyps=[
        HZ, HM, HS,
        ("h", "|- ( ph -> H : Z --> CC )"),
        ("c", "|- ( ph -> H ~~> A )"),
    ],
    concl=f"|- ( ph -> {KH} {UL} {SA} )",
    steps=[
        ("cx", "cnex", ""),
        ("ckh", "ffvelcdmda", "h", "|- ( ( ph /\\ k e. Z ) -> "
         "( H ` k ) e. CC )"),
        ("ckci", "fconst6g", "",
         f"|- ( ( H ` k ) e. CC -> {bv('k')} : S --> CC )"),
        ("ckc", "syl", "ckh ckci"),
        ("ckx", "a1i", "cx", "|- ( ( ph /\\ k e. Z ) -> CC e. _V )"),
        ("cks", "adantr", "s", "|- ( ( ph /\\ k e. Z ) -> S e. V )"),
        ("cke", "elmapd", "ckx cks",
         f"|- ( ( ph /\\ k e. Z ) -> ( {bv('k')} e. ( CC ^m S ) <-> "
         f"{bv('k')} : S --> CC ) )"),
        ("ck", "mpbird", "ckc cke"),
        ("ff", "fmpttd", "ck", f"|- ( ph -> {KH} : Z --> ( CC ^m S ) )"),
        ("ke", "eqid", "", f"|- {KH} = {KH}"),
        ("sua", "fveq2", "", "|- ( k = m -> ( H ` k ) = ( H ` m ) )"),
        ("sub", "sneqd", "sua",
         "|- ( k = m -> { ( H ` k ) } = { ( H ` m ) } )"),
        ("su", "xpeq2d", "sub", f"|- ( k = m -> {bv('k')} = {bv('m')} )"),
        ("mm", "simpr", "", "|- ( ( ph /\\ m e. Z ) -> m e. Z )"),
        ("ms", "adantr", "s", "|- ( ( ph /\\ m e. Z ) -> S e. V )"),
        ("sn", "snex", "", "|- { ( H ` m ) } e. _V"),
        ("sna", "a1i", "sn",
         "|- ( ( ph /\\ m e. Z ) -> { ( H ` m ) } e. _V )"),
        ("bx", "xpexd", "ms sna"),
        ("fvm", "fvmptd3", "ke su mm bx",
         f"|- ( ( ph /\\ m e. Z ) -> ( {KH} ` m ) = {bv('m')} )"),
        ("fv1", "fveq1d", "fvm",
         f"|- ( ( ph /\\ m e. Z ) -> ( ( {KH} ` m ) ` z ) = "
         f"( {bv('m')} ` z ) )"),
        ("fv1r", "adantrr", "fv1",
         f"|- ( {P2} -> ( ( {KH} ` m ) ` z ) = ( {bv('m')} ` z ) )"),
        ("hm", "ffvelcdmda", "h",
         "|- ( ( ph /\\ m e. Z ) -> ( H ` m ) e. CC )"),
        ("hmr", "adantrr", "hm", f"|- ( {P2} -> ( H ` m ) e. CC )"),
        ("zs", "simprr", "", f"|- ( {P2} -> z e. S )"),
        ("fcv", "fvconst2g", "",
         f"|- ( ( ( H ` m ) e. CC /\\ z e. S ) -> ( {bv('m')} ` z ) = "
         f"( H ` m ) )"),
        ("fv2", "syl2anc", "hmr zs fcv"),
        ("vb", "eqtrd", "fv1r fv2"),
        ("ac0", "climcl", "", "|- ( H ~~> A -> A e. CC )"),
        ("ac", "syl", "c ac0"),
        ("gai", "fconst6g", "", f"|- ( A e. CC -> {SA} : S --> CC )"),
        ("ga", "syl", "ac gai"),
        ("vai", "fvconst2g", "",
         f"|- ( ( A e. CC /\\ z e. S ) -> ( {SA} ` z ) = A )"),
        ("va", "sylan", "ac vai"),
        ("b", "ulm2", "z m ff vb va ga s",
         f"|- ( ph -> ( {KH} {UL} {SA} <-> A. x e. RR+ E. j e. Z "
         f"A. m e. {UJ} A. z e. S {PA} ) )"),
        ("cr", "climrel", ""),
        ("hv0", "brrelex1i", "cr", "|- ( H ~~> A -> H e. _V )"),
        ("hv", "syl", "c hv0"),
        ("vm", "eqidd", "", "|- ( ( ph /\\ m e. Z ) -> ( H ` m ) = "
         "( H ` m ) )"),
        ("cl", "clim2c", "z m hv vm ac hm",
         f"|- ( ph -> ( H ~~> A <-> A. x e. RR+ E. j e. Z "
         f"A. m e. {UJ} {PA} ) )"),
        ("cl2", "mpbid", "c cl"),
        ("i0", "id", "", f"|- ( {PA} -> {PA} )"),
        ("rz", "ralrimivw", "i0", f"|- ( {PA} -> A. z e. S {PA} )"),
        ("rm", "ralimi", "rz", f"|- ( A. m e. {UJ} {PA} -> "
         f"A. m e. {UJ} A. z e. S {PA} )"),
        ("rj", "reximi", "rm", f"|- ( E. j e. Z A. m e. {UJ} {PA} -> "
         f"E. j e. Z A. m e. {UJ} A. z e. S {PA} )"),
        ("rx", "ralimi", "rj",
         f"|- ( A. x e. RR+ E. j e. Z A. m e. {UJ} {PA} -> "
         f"A. x e. RR+ E. j e. Z A. m e. {UJ} A. z e. S {PA} )"),
        ("r", "syl", "cl2 rx"),
        ("qed", "mpbird", "r b"),
    ],
)

KC = "( k e. Z |-> ( ( F ` k ) o. H ) )"
GH = "( G o. H )"
PW = "( abs ` ( ( ( F ` m ) ` w ) - ( G ` w ) ) ) < x"
DZ = "( ( ( F ` m ) ` ( H ` z ) ) - ( G ` ( H ` z ) ) )"
PZ = f"( abs ` {DZ} ) < x"
AW = f"A. w e. S {PW}"
AZ = f"A. z e. T {PZ}"
CW = f"( ( ph /\\ {AW} ) /\\ z e. T )"
Q2 = "( ph /\\ ( m e. Z /\\ z e. T ) )"
FMH = "( ( F ` m ) o. H )"
ulmco = dict(
    label="ulmco", lean="TendstoUniformlyOn.comp", module=UC,
    text="Composing on the right with a fixed map ` H ` from ` T ` to "
    "` S ` preserves uniform convergence.  Compare ~ ulmss .",
    dvlines=dv(["j", "k", "m", "w", "x", "z"],
               ["F", "G", "H", "M", "S", "T", "W", "Z", "ph"]),
    hyps=[
        HZ, HM, HF, HU,
        ("h", "|- ( ph -> H : T --> S )"),
        ("t", "|- ( ph -> T e. W )"),
    ],
    concl=f"|- ( ph -> {KC} ( ~~>u ` T ) {GH} )",
    steps=[
        ("ss0", "ulmscl", "", f"|- ( F {UL} G -> S e. _V )"),
        ("ss", "syl", "u ss0"),
        ("gs0", "ulmcl", "", f"|- ( F {UL} G -> G : S --> CC )"),
        ("gs", "syl", "u gs0"),
        ("vbs", "eqidd", "", "|- ( ( ph /\\ ( m e. Z /\\ w e. S ) ) -> "
         "( ( F ` m ) ` w ) = ( ( F ` m ) ` w ) )"),
        ("vas", "eqidd", "", "|- ( ( ph /\\ w e. S ) -> ( G ` w ) = "
         "( G ` w ) )"),
        ("b1", "ulm2", "z m f vbs vas gs ss",
         f"|- ( ph -> ( F {UL} G <-> A. x e. RR+ E. j e. Z "
         f"A. m e. {UJ} {AW} ) )"),
        ("c1", "mpbid", "u b1"),
        ("hz", "ffvelcdmda", "h", "|- ( ( ph /\\ z e. T ) -> "
         "( H ` z ) e. S )"),
        ("hz2", "adantlr", "hz", f"|- ( {CW} -> ( H ` z ) e. S )"),
        ("aw", "simplr", "", f"|- ( {CW} -> {AW} )"),
        ("s1", "fveq2", "", "|- ( w = ( H ` z ) -> ( ( F ` m ) ` w ) = "
         "( ( F ` m ) ` ( H ` z ) ) )"),
        ("s2", "fveq2", "", "|- ( w = ( H ` z ) -> ( G ` w ) = "
         "( G ` ( H ` z ) ) )"),
        ("s3", "oveq12d", "s1 s2", "|- ( w = ( H ` z ) -> "
         f"( ( ( F ` m ) ` w ) - ( G ` w ) ) = {DZ} )"),
        ("s4", "fveq2d", "s3", "|- ( w = ( H ` z ) -> "
         f"( abs ` ( ( ( F ` m ) ` w ) - ( G ` w ) ) ) = ( abs ` {DZ} ) )"),
        ("s5", "breq1d", "s4", f"|- ( w = ( H ` z ) -> ( {PW} <-> {PZ} ) )"),
        ("rs", "rspcdva", "s5 aw hz2", f"|- ( {CW} -> {PZ} )"),
        ("ra", "ralrimiva", "rs", f"|- ( ( ph /\\ {AW} ) -> {AZ} )"),
        ("rb", "ex", "ra"),
        ("rm", "ralimdv", "rb", f"|- ( ph -> ( A. m e. {UJ} {AW} -> "
         f"A. m e. {UJ} {AZ} ) )"),
        ("rj", "reximdv", "rm", f"|- ( ph -> ( E. j e. Z A. m e. {UJ} {AW} "
         f"-> E. j e. Z A. m e. {UJ} {AZ} ) )"),
        ("rx", "ralimdv", "rj",
         f"|- ( ph -> ( A. x e. RR+ E. j e. Z A. m e. {UJ} {AW} -> "
         f"A. x e. RR+ E. j e. Z A. m e. {UJ} {AZ} ) )"),
        ("c2", "mpd", "c1 rx"),
        ("gh0", "fco", "", f"|- ( ( G : S --> CC /\\ H : T --> S ) -> "
         f"{GH} : T --> CC )"),
        ("gh", "syl2anc", "gs h gh0"),
        ("fk", "ffvelcdmda", "f", "|- ( ( ph /\\ k e. Z ) -> "
         "( F ` k ) e. ( CC ^m S ) )"),
        ("fki", "elmapi", "", "|- ( ( F ` k ) e. ( CC ^m S ) -> "
         "( F ` k ) : S --> CC )"),
        ("fkf", "syl", "fk fki"),
        ("hk", "adantr", "h", "|- ( ( ph /\\ k e. Z ) -> H : T --> S )"),
        ("cki", "fco", "", "|- ( ( ( F ` k ) : S --> CC /\\ H : T --> S ) "
         "-> ( ( F ` k ) o. H ) : T --> CC )"),
        ("ckf", "syl2anc", "fkf hk cki"),
        ("cx", "cnex", ""),
        ("cxa", "a1i", "cx", "|- ( ( ph /\\ k e. Z ) -> CC e. _V )"),
        ("tk", "adantr", "t", "|- ( ( ph /\\ k e. Z ) -> T e. W )"),
        ("cke", "elmapd", "cxa tk",
         "|- ( ( ph /\\ k e. Z ) -> ( ( ( F ` k ) o. H ) e. ( CC ^m T ) "
         "<-> ( ( F ` k ) o. H ) : T --> CC ) )"),
        ("ck", "mpbird", "ckf cke"),
        ("fkk", "fmpttd", "ck", f"|- ( ph -> {KC} : Z --> ( CC ^m T ) )"),
        ("ke", "eqid", "", f"|- {KC} = {KC}"),
        ("sua", "fveq2", "", "|- ( k = m -> ( F ` k ) = ( F ` m ) )"),
        ("su", "coeq1d", "sua",
         f"|- ( k = m -> ( ( F ` k ) o. H ) = {FMH} )"),
        ("mm", "simpr", "", "|- ( ( ph /\\ m e. Z ) -> m e. Z )"),
        ("fvx", "fvex", "", "|- ( F ` m ) e. _V"),
        ("fvxa", "a1i", "fvx", "|- ( ( ph /\\ m e. Z ) -> ( F ` m ) e. _V )"),
        ("hx0", "fex", "",
         "|- ( ( H : T --> S /\\ T e. W ) -> H e. _V )"),
        ("hx", "syl2anc", "h t hx0"),
        ("hxa", "adantr", "hx", "|- ( ( ph /\\ m e. Z ) -> H e. _V )"),
        ("cox", "coexd", "fvxa hxa"),
        ("fvm", "fvmptd3", "ke su mm cox",
         f"|- ( ( ph /\\ m e. Z ) -> ( {KC} ` m ) = {FMH} )"),
        ("fv1", "fveq1d", "fvm",
         f"|- ( ( ph /\\ m e. Z ) -> ( ( {KC} ` m ) ` z ) = "
         f"( {FMH} ` z ) )"),
        ("fv1r", "adantrr", "fv1",
         f"|- ( {Q2} -> ( ( {KC} ` m ) ` z ) = ( {FMH} ` z ) )"),
        ("hr", "adantr", "h", f"|- ( {Q2} -> H : T --> S )"),
        ("zt", "simprr", "", f"|- ( {Q2} -> z e. T )"),
        ("fcv", "fvco3", "",
         f"|- ( ( H : T --> S /\\ z e. T ) -> ( {FMH} ` z ) = "
         f"( ( F ` m ) ` ( H ` z ) ) )"),
        ("fv2", "syl2anc", "hr zt fcv"),
        ("vb", "eqtrd", "fv1r fv2"),
        ("vai", "fvco3", "",
         f"|- ( ( H : T --> S /\\ z e. T ) -> ( {GH} ` z ) = "
         f"( G ` ( H ` z ) ) )"),
        ("va", "sylan", "h vai"),
        ("b2", "ulm2", "z m fkk vb va gh t",
         f"|- ( ph -> ( {KC} ( ~~>u ` T ) {GH} <-> A. x e. RR+ E. j e. Z "
         f"A. m e. {UJ} {AZ} ) )"),
        ("qed", "mpbird", "c2 b2"),
    ],
)

C = f"( ( ph /\\ j e. Z ) /\\ k e. {UJ} )"


def key(tag):
    """Steps proving ` ( C -> ( I ` k ) e. UJ ) ` , as in ` monoiuz ` ."""
    p = tag
    return [
        (p + "f2", "ad2antrr", "i", f"|- ( {C} -> I : Z --> Z )"),
        (p + "i1", "adantlr", "s",
         "|- ( ( ( ph /\\ j e. Z ) /\\ n e. Z ) -> "
         "( I ` n ) < ( I ` ( n + 1 ) ) )"),
        (p + "i2", "adantlr", p + "i1",
         f"|- ( ( {C} /\\ n e. Z ) -> ( I ` n ) < ( I ` ( n + 1 ) ) )"),
        (p + "jz", "simplr", "", f"|- ( {C} -> j e. Z )"),
        (p + "kj", "simpr", "", f"|- ( {C} -> k e. {UJ} )"),
        (p + "kzi", "uztrn2", "z",
         f"|- ( ( j e. Z /\\ k e. {UJ} ) -> k e. Z )"),
        (p + "kz", "syl2anc", f"{p}jz {p}kj {p}kzi"),
        (p + "le", "monoidle", f"z {p}f2 {p}i2 {p}kz",
         f"|- ( {C} -> k <_ ( I ` k ) )"),
        (p + "fk", "ffvelcdmd", f"{p}f2 {p}kz",
         f"|- ( {C} -> ( I ` k ) e. Z )"),
        (p + "fkt", "eleqtrdi", f"{p}fk z",
         f"|- ( {C} -> ( I ` k ) e. {T} )"),
        (p + "fkzi", "eluzelz", "",
         f"|- ( ( I ` k ) e. {T} -> ( I ` k ) e. ZZ )"),
        (p + "fkz", "syl", f"{p}fkt {p}fkzi"),
        (p + "kzzi", "eluzelz", "", f"|- ( k e. {UJ} -> k e. ZZ )"),
        (p + "kzz", "syl", f"{p}kj {p}kzzi"),
        (p + "e1i", "eluz2", "",
         "|- ( ( I ` k ) e. ( ZZ>= ` k ) <-> "
         "( k e. ZZ /\\ ( I ` k ) e. ZZ /\\ k <_ ( I ` k ) ) )"),
        (p + "e1", "syl3anbrc", f"{p}kzz {p}fkz {p}le {p}e1i"),
        (p + "ti", "uztrn", "",
         f"|- ( ( ( I ` k ) e. ( ZZ>= ` k ) /\\ k e. {UJ} ) -> "
         f"( I ` k ) e. {UJ} )"),
        (tag, "syl2anc", f"{p}e1 {p}kj {p}ti"),
    ]


DM = "( ( ( F ` m ) ` z ) - ( G ` z ) )"
DK = "( ( ( F ` ( I ` k ) ) ` z ) - ( G ` z ) )"
PM = f"A. z e. S ( abs ` {DM} ) < x"
PK = f"A. z e. S ( abs ` {DK} ) < x"
FI = "( F o. I )"
ulmsubseq = dict(
    label="ulmsubseq", lean=None, module=UC,
    text="A subsequence of a uniformly convergent sequence of functions "
    "converges uniformly to the same limit.  The index map ` I ` is "
    "strictly increasing.  This combines Mathlib's "
    "TendstoUniformlyOn.seq__tendstoUniformlyOn and "
    "StrictMono.tendsto__atTop.  Compare ~ ulmres and ~ monoidle .",
    dvlines=dv(["j", "k", "m", "n", "x", "z"],
               ["F", "G", "I", "M", "S", "Z", "ph"]),
    hyps=[
        HZ, HM, HF,
        ("i", "|- ( ph -> I : Z --> Z )"),
        ("s", "|- ( ( ph /\\ n e. Z ) -> ( I ` n ) < ( I ` ( n + 1 ) ) )"),
        HU,
    ],
    concl=f"|- ( ph -> {FI} {UL} G )",
    steps=[
        *key("key"),
        ("sa", "fveq2", "", "|- ( m = ( I ` k ) -> ( F ` m ) = "
         "( F ` ( I ` k ) ) )"),
        ("sb", "fveq1d", "sa", "|- ( m = ( I ` k ) -> ( ( F ` m ) ` z ) = "
         "( ( F ` ( I ` k ) ) ` z ) )"),
        ("sc", "oveq1d", "sb", f"|- ( m = ( I ` k ) -> {DM} = {DK} )"),
        ("sd", "fveq2d", "sc", f"|- ( m = ( I ` k ) -> ( abs ` {DM} ) = "
         f"( abs ` {DK} ) )"),
        ("se", "breq1d", "sd", f"|- ( m = ( I ` k ) -> ( ( abs ` {DM} ) < x "
         f"<-> ( abs ` {DK} ) < x ) )"),
        ("sf", "ralbidv", "se", f"|- ( m = ( I ` k ) -> ( {PM} <-> {PK} ) )"),
        ("rv", "rspcv", "sf", f"|- ( ( I ` k ) e. {UJ} -> "
         f"( A. m e. {UJ} {PM} -> {PK} ) )"),
        ("r1", "syl", "key rv"),
        ("r2", "ralrimdva", "r1", f"|- ( ( ph /\\ j e. Z ) -> "
         f"( A. m e. {UJ} {PM} -> A. k e. {UJ} {PK} ) )"),
        ("r3", "reximdva", "r2", f"|- ( ph -> ( E. j e. Z A. m e. {UJ} {PM} "
         f"-> E. j e. Z A. k e. {UJ} {PK} ) )"),
        ("r4", "ralimdv", "r3",
         f"|- ( ph -> ( A. x e. RR+ E. j e. Z A. m e. {UJ} {PM} -> "
         f"A. x e. RR+ E. j e. Z A. k e. {UJ} {PK} ) )"),
        ("ss0", "ulmscl", "", f"|- ( F {UL} G -> S e. _V )"),
        ("ss", "syl", "u ss0"),
        ("gs0", "ulmcl", "", f"|- ( F {UL} G -> G : S --> CC )"),
        ("gs", "syl", "u gs0"),
        ("vbs", "eqidd", "", "|- ( ( ph /\\ ( m e. Z /\\ z e. S ) ) -> "
         "( ( F ` m ) ` z ) = ( ( F ` m ) ` z ) )"),
        ("vas", "eqidd", "", "|- ( ( ph /\\ z e. S ) -> ( G ` z ) = "
         "( G ` z ) )"),
        ("b1", "ulm2", "z m f vbs vas gs ss",
         f"|- ( ph -> ( F {UL} G <-> A. x e. RR+ E. j e. Z "
         f"A. m e. {UJ} {PM} ) )"),
        ("c1", "mpbid", "u b1"),
        ("c2", "mpd", "c1 r4"),
        ("fii", "fco", "", f"|- ( ( F : Z --> ( CC ^m S ) /\\ I : Z --> Z ) "
         f"-> {FI} : Z --> ( CC ^m S ) )"),
        ("fi", "syl2anc", "f i fii"),
        ("vci", "fvco3", "", f"|- ( ( I : Z --> Z /\\ k e. Z ) -> "
         f"( {FI} ` k ) = ( F ` ( I ` k ) ) )"),
        ("vc", "sylan", "i vci"),
        ("vd", "fveq1d", "vc", f"|- ( ( ph /\\ k e. Z ) -> "
         f"( ( {FI} ` k ) ` z ) = ( ( F ` ( I ` k ) ) ` z ) )"),
        ("vbk", "adantrr", "vd", f"|- ( ( ph /\\ ( k e. Z /\\ z e. S ) ) -> "
         f"( ( {FI} ` k ) ` z ) = ( ( F ` ( I ` k ) ) ` z ) )"),
        ("b2", "ulm2", "z m fi vbk vas gs ss",
         f"|- ( ph -> ( {FI} {UL} G <-> A. x e. RR+ E. j e. Z "
         f"A. k e. {UJ} {PK} ) )"),
        ("qed", "mpbird", "c2 b2"),
    ],
)

UN = "( ZZ>= ` N )"
ulmeq = dict(
    label="ulmeq", lean="TendstoUniformlyOn.congr", module=UC,
    text="Two sequences of functions that agree from some index ` N ` on "
    "have the same uniform limits.  Compare ~ ulmres and ~ lmeq .",
    dvlines=["$d k F $.", "$d k H $.", "$d k N $.", "$d k ph $."],
    hyps=[
        HZ, HF,
        ("h", "|- ( ph -> H : Z --> ( CC ^m S ) )"),
        ("n", "|- ( ph -> N e. Z )"),
        ("e", f"|- ( ( ph /\\ k e. {UN} ) -> ( F ` k ) = ( H ` k ) )"),
    ],
    concl=f"|- ( ph -> ( F {UL} G <-> H {UL} G ) )",
    steps=[
        ("w", "eqid", "", f"|- {UN} = {UN}"),
        ("r1", "ulmres", "z w n f",
         f"|- ( ph -> ( F {UL} G <-> ( F |` {UN} ) {UL} G ) )"),
        ("r2", "ulmres", "z w n h",
         f"|- ( ph -> ( H {UL} G <-> ( H |` {UN} ) {UL} G ) )"),
        ("ff", "ffnd", "f"),
        ("hf", "ffnd", "h"),
        ("nm", "eleqtrdi", "n z", f"|- ( ph -> N e. {T} )"),
        ("ss0", "uzss", "", f"|- ( N e. {T} -> {UN} C_ {T} )"),
        ("ss1", "syl", "nm ss0"),
        ("ss", "sseqtrrdi", "ss1 z", f"|- ( ph -> {UN} C_ Z )"),
        ("rv0", "fvreseq", "", f"|- ( ( ( F Fn Z /\\ H Fn Z ) /\\ {UN} C_ Z )"
         f" -> ( ( F |` {UN} ) = ( H |` {UN} ) <-> A. k e. {UN} "
         f"( F ` k ) = ( H ` k ) ) )"),
        ("rv", "syl21anc", "ff hf ss rv0"),
        ("al", "ralrimiva", "e",
         f"|- ( ph -> A. k e. {UN} ( F ` k ) = ( H ` k ) )"),
        ("eq", "mpbird", "al rv"),
        ("br", "breq1d", "eq", f"|- ( ph -> ( ( F |` {UN} ) {UL} G <-> "
         f"( H |` {UN} ) {UL} G ) )"),
        ("b1", "bitrd", "r1 br"),
        ("qed", "bitr4d", "b1 r2"),
    ],
)

ulmeq2 = dict(
    label="ulmeq2", lean="TendstoUniformlyOn.congr__right", module=UC,
    text="A uniform limit may be replaced by a function that agrees with "
    "it on ` S ` .  Compare ~ ulmeq and ~ ulmuni .",
    dvlines=["$d z G $.", "$d z H $.", "$d z S $.", "$d z ph $."],
    hyps=[
        HU,
        ("h", "|- ( ph -> H : S --> CC )"),
        ("e", "|- ( ( ph /\\ z e. S ) -> ( G ` z ) = ( H ` z ) )"),
    ],
    concl=f"|- ( ph -> F {UL} H )",
    steps=[
        ("gs0", "ulmcl", "", f"|- ( F {UL} G -> G : S --> CC )"),
        ("gs", "syl", "u gs0"),
        ("gn", "ffnd", "gs"),
        ("hn", "ffnd", "h"),
        ("eq", "eqfnfvd", "gn hn e"),
        ("br", "breq2d", "eq", f"|- ( ph -> ( F {UL} G <-> F {UL} H ) )"),
        ("qed", "mpbid", "u br"),
    ],
)

ALL = [ulmconst, climulm, ulmco, ulmsubseq, ulmeq, ulmeq2]
