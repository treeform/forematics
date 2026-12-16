"""Group homomorphism images, kernels and normalizers from Mathlib."""
AUTHOR = "opus"
SDEFS = "Mathlib.Algebra.Group.Subgroup.Defs"
SMAP = "Mathlib.Algebra.Group.Subgroup.Map"
KER = "Mathlib.Algebra.Group.Subgroup.Ker"
GH = "F e. ( S GrpHom T )"
HZS = ("z", "|- .0. = ( 0g ` S )")
HZT = ("y", "|- Z = ( 0g ` T )")
BS = "( Base ` S )"
BT = "( Base ` T )"
K = "( `' F \" { Z } )"


def eqid(name, cls):
    """Returns a step proving that a class equals itself."""
    return (name, "eqid", "", f"|- {cls} = {cls}")


def fx(a):
    """Returns the image of an expression under F."""
    return f"( F ` {a} )"


ghmima0 = dict(
    label="ghmima0", lean="Subgroup.map__bot", module=SMAP,
    text="A group homomorphism maps the trivial subgroup onto the trivial "
    "subgroup.",
    hyps=[HZS, HZT],
    concl=f"|- ( {GH} -> ( F \" {{ .0. }} ) = {{ Z }} )",
    steps=[
        eqid("b", BS),
        eqid("c", BT),
        ("f", "ghmf", "b c", f"|- ( {GH} -> F : {BS} --> {BT} )"),
        ("fni", "ffn", "", f"|- ( F : {BS} --> {BT} -> F Fn {BS} )"),
        ("fn", "syl", "f fni"),
        ("gi", "ghmgrp1", "", f"|- ( {GH} -> S e. Grp )"),
        ("zi", "grpidcl", "b z", f"|- ( S e. Grp -> .0. e. {BS} )"),
        ("zb", "syl", "gi zi"),
        ("si", "fnsnfv", "",
         f"|- ( ( F Fn {BS} /\\ .0. e. {BS} ) -> "
         f"{{ {fx('.0.')} }} = ( F \" {{ .0. }} ) )"),
        ("s", "syl2anc", "fn zb si"),
        ("ii", "ghmid", "z y", f"|- ( {GH} -> {fx('.0.')} = Z )"),
        ("i", "sneqd", "ii"),
        ("qed", "eqtr3d", "s i"),
    ],
)

SH = "H e. ( SubGrp ` S )"
C2 = f"( {GH} /\\ {SH} )"
FH = "( F \" H )"
ghmimaeq0 = dict(
    label="ghmimaeq0", lean="Subgroup.map__eq__bot__iff", module=KER,
    text="The image of a subgroup under a group homomorphism is trivial iff "
    "the subgroup is contained in the kernel.",
    hyps=[HZS, HZT],
    concl=f"|- ( {C2} -> ( {FH} = {{ Z }} <-> H C_ {K} ) )",
    steps=[
        eqid("b", BS),
        eqid("c", BT),
        ("f0", "simpl", "", f"|- ( {C2} -> {GH} )"),
        ("h0", "simpr", "", f"|- ( {C2} -> {SH} )"),
        ("fi", "ghmf", "b c", f"|- ( {GH} -> F : {BS} --> {BT} )"),
        ("f", "syl", "f0 fi"),
        ("fni", "ffn", "", f"|- ( F : {BS} --> {BT} -> F Fn {BS} )"),
        ("fn", "syl", "f fni"),
        ("fui", "ffun", "", f"|- ( F : {BS} --> {BT} -> Fun F )"),
        ("fu", "syl", "f fui"),
        ("hsi", "subgss", "b", f"|- ( {SH} -> H C_ {BS} )"),
        ("hs", "syl", "h0 hsi"),
        ("zhi", "subg0cl", "z", f"|- ( {SH} -> .0. e. H )"),
        ("zh", "syl", "h0 zhi"),
        ("fvi", "fnfvima", "",
         f"|- ( ( F Fn {BS} /\\ H C_ {BS} /\\ .0. e. H ) -> "
         f"{fx('.0.')} e. {FH} )"),
        ("fv", "syl3anc", "fn hs zh fvi"),
        ("idi", "ghmid", "z y", f"|- ( {GH} -> {fx('.0.')} = Z )"),
        ("id", "syl", "f0 idi"),
        ("zi", "eqeltrrd", "id fv"),
        ("sn", "snssd", "zi"),
        ("e2", "biantrud", "sn",
         f"|- ( {C2} -> ( {FH} C_ {{ Z }} <-> "
         f"( {FH} C_ {{ Z }} /\\ {{ Z }} C_ {FH} ) ) )"),
        ("e1", "eqss", "",
         f"|- ( {FH} = {{ Z }} <-> "
         f"( {FH} C_ {{ Z }} /\\ {{ Z }} C_ {FH} ) )"),
        ("e12", "bitr4id", "e1 e2"),
        ("dmi", "fdm", "", f"|- ( F : {BS} --> {BT} -> dom F = {BS} )"),
        ("dm", "syl", "f dmi"),
        ("hd", "sseqtrrd", "hs dm"),
        ("e3i", "funimass3", "",
         f"|- ( ( Fun F /\\ H C_ dom F ) -> "
         f"( {FH} C_ {{ Z }} <-> H C_ {K} ) )"),
        ("e3", "syl2anc", "fu hd e3i"),
        ("qed", "bitrd", "e12 e3"),
    ],
)

ghmimaker = dict(
    label="ghmimaker", lean="Subgroup.map__ker__self", module=KER,
    text="A group homomorphism maps its kernel onto the trivial subgroup.",
    hyps=[HZT],
    concl=f"|- ( {GH} -> ( F \" {K} ) = {{ Z }} )",
    steps=[
        eqid("z", "( 0g ` S )"),
        ("ki", "ghmker", "y", f"|- ( {GH} -> {K} e. ( NrmSGrp ` S ) )"),
        ("ni", "nsgsubg", "",
         f"|- ( {K} e. ( NrmSGrp ` S ) -> {K} e. ( SubGrp ` S ) )"),
        ("k", "syl", "ki ni"),
        ("f", "id", "", f"|- ( {GH} -> {GH} )"),
        ("ei", "ghmimaeq0", "z y",
         f"|- ( ( {GH} /\\ {K} e. ( SubGrp ` S ) ) -> "
         f"( ( F \" {K} ) = {{ Z }} <-> {K} C_ {K} ) )"),
        ("e", "syl2anc", "f k ei"),
        ("s", "ssid", "", f"|- {K} C_ {K}"),
        ("qed", "mpbiri", "s e"),
    ],
)

TV = "V e. ( SubGrp ` T )"
V2 = f"( {GH} /\\ {TV} )"
ghmkerss = dict(
    label="ghmkerss", lean="MonoidHom.ker__le__comap", module=KER,
    text="The kernel of a group homomorphism is contained in the preimage of "
    "every subgroup.  Compare ~ ghmpreima .",
    hyps=[HZT],
    concl=f"|- ( {V2} -> {K} C_ ( `' F \" V ) )",
    steps=[
        eqid("b", BS),
        eqid("c", BT),
        ("fi", "ghmf", "b c", f"|- ( {GH} -> F : {BS} --> {BT} )"),
        ("fui", "ffun", "", f"|- ( F : {BS} --> {BT} -> Fun F )"),
        ("fu", "syl", "fi fui"),
        ("f", "adantr", "fu", f"|- ( {V2} -> Fun F )"),
        ("zi", "subg0cl", "y", f"|- ( {TV} -> Z e. V )"),
        ("z", "adantl", "zi", f"|- ( {V2} -> Z e. V )"),
        ("s", "snssd", "z"),
        ("ci", "sspreima", "",
         f"|- ( ( Fun F /\\ {{ Z }} C_ V ) -> {K} C_ ( `' F \" V ) )"),
        ("qed", "syl2anc", "f s ci"),
    ],
)

U = "( S |`s H )"
BU = f"( Base ` {U} )"
ZU = f"( 0g ` {U} )"
FR = "( F |` H )"
X2 = f"( {C2} /\\ x e. H )"


def body(f, z):
    """Returns the kernel condition with a given map and zero."""
    return f"( ( {f} ` x ) = Z -> x = {z} )"


ghmresf1 = dict(
    label="ghmresf1", lean="Set.injOn__iff__map__eq__one", module=SDEFS,
    text="A group homomorphism is one-to-one on a subgroup iff the only "
    "element of the subgroup mapped to zero is zero.  Compare ~ ghmf1 .",
    dvlines=[f"$d x {v} $." for v in ("C", "F", "H", "S", "T", "Z", ".0.")],
    hyps=[("c", "|- C = ( Base ` T )"), HZS, HZT],
    concl=f"|- ( {C2} -> ( {FR} : H -1-1-> C <-> "
    f"A. x e. H {body('F', '.0.')} ) )",
    steps=[
        eqid("u", U),
        eqid("bu", BU),
        eqid("zu", ZU),
        ("r", "resghm", "u", f"|- ( {C2} -> {FR} e. ( {U} GrpHom T ) )"),
        ("h0", "simpr", "", f"|- ( {C2} -> {SH} )"),
        ("sbi", "subgbas", "u", f"|- ( {SH} -> H = {BU} )"),
        ("sb", "syl", "h0 sbi"),
        ("s0i", "subg0", "u z", f"|- ( {SH} -> .0. = {ZU} )"),
        ("s0", "syl", "h0 s0i"),
        ("l1i", "f1eq2", "",
         f"|- ( H = {BU} -> ( {FR} : H -1-1-> C <-> "
         f"{FR} : {BU} -1-1-> C ) )"),
        ("l1", "syl", "sb l1i"),
        ("l2i", "ghmf1", "bu c zu y",
         f"|- ( {FR} e. ( {U} GrpHom T ) -> ( {FR} : {BU} -1-1-> C <-> "
         f"A. x e. {BU} {body(FR, ZU)} ) )"),
        ("l2", "syl", "r l2i"),
        ("l3a", "raleqdv", "sb",
         f"|- ( {C2} -> ( A. x e. H {body(FR, ZU)} <-> "
         f"A. x e. {BU} {body(FR, ZU)} ) )"),
        ("vi", "fvres", "", f"|- ( x e. H -> ( {FR} ` x ) = {fx('x')} )"),
        ("v1", "eqeq1d", "vi",
         f"|- ( x e. H -> ( ( {FR} ` x ) = Z <-> {fx('x')} = Z ) )"),
        ("v", "adantl", "v1",
         f"|- ( {X2} -> ( ( {FR} ` x ) = Z <-> {fx('x')} = Z ) )"),
        ("w0", "adantr", "s0", f"|- ( {X2} -> .0. = {ZU} )"),
        ("w1", "eqcomd", "w0"),
        ("w", "eqeq2d", "w1", f"|- ( {X2} -> ( x = {ZU} <-> x = .0. ) )"),
        ("bd", "imbi12d", "v w"),
        ("l3b", "ralbidva", "bd"),
        ("t1", "bitrd", "l1 l2"),
        ("t2", "bicomd", "l3a"),
        ("qed", "3bitrd", "t1 t2 l3b"),
    ],
)

NMZ = "Mathlib.Algebra.Group.Subgroup.Defs"
NHYPS = [("b", "|- X = ( Base ` G )"), ("p", "|- .+ = ( +g ` G )"),
         ("i", "|- I = ( invg ` G )")]
NDV = ["$d z w $."] + [
    f"$d {v} {c} $." for v in ("z", "w")
    for c in ("A", "G", "I", "S", "X", ".+")
]
IA = "( I ` A )"
G1 = "( G e. Grp /\\ A e. X )"
PSI = "A. w e. X ( ( A .+ w ) e. S <-> ( w .+ A ) e. S )"


def psisub(name, c):
    """Proves the instance of the normalizer condition at a given term."""
    return [
        (f"{name}a", "oveq2", "", f"|- ( w = {c} -> ( A .+ w ) = ( A .+ {c} ) )"),
        (f"{name}b", "eleq1d", f"{name}a",
         f"|- ( w = {c} -> ( ( A .+ w ) e. S <-> ( A .+ {c} ) e. S ) )"),
        (f"{name}c", "oveq1", "", f"|- ( w = {c} -> ( w .+ A ) = ( {c} .+ A ) )"),
        (f"{name}d", "eleq1d", f"{name}c",
         f"|- ( w = {c} -> ( ( w .+ A ) e. S <-> ( {c} .+ A ) e. S ) )"),
        (name, "bibi12d", f"{name}b {name}d"),
    ]


def nmzthm(label, lean, text, conj, fwd, bwd):
    """Packs a conjugation form of membership in the normalizer."""
    phi = f"A. z e. X ( z e. S <-> {conj('z')} e. S )"
    cf = f"( ( {G1} /\\ {PSI} ) /\\ z e. X )"
    cb = f"( ( {G1} /\\ {phi} ) /\\ w e. X )"
    return dict(
        label=label, lean=lean, module=NMZ, text=text, dvlines=NDV,
        hyps=NHYPS,
        concl=f"|- ( {G1} -> ( {PSI} <-> {phi} ) )",
        steps=[
            ("fg0", "simpl", "", f"|- ( ( {G1} /\\ {PSI} ) -> {G1} )"),
            ("fg1", "adantr", "fg0", f"|- ( {cf} -> {G1} )"),
            ("fga", "simpl", "", f"|- ( {G1} -> G e. Grp )"),
            ("fgb", "simpr", "", f"|- ( {G1} -> A e. X )"),
            ("fg2", "syl", "fg1 fga"),
            ("fa2", "syl", "fg1 fgb"),
            ("fp", "simplr", "", f"|- ( {cf} -> {PSI} )"),
            ("fz", "simpr", "", f"|- ( {cf} -> z e. X )"),
            ("fia", "grpinvcl", "b i",
             f"|- ( ( G e. Grp /\\ A e. X ) -> {IA} e. X )"),
            ("fi", "syl2anc", "fg2 fa2 fia"),
        ] + fwd + [
            ("fr", "ralrimiva", "fq"),
            ("fw", "ex", "fr"),
            ("bg0", "simpl", "", f"|- ( ( {G1} /\\ {phi} ) -> {G1} )"),
            ("bg1", "adantr", "bg0", f"|- ( {cb} -> {G1} )"),
            ("bg", "syl", "bg1 fga"),
            ("ba", "syl", "bg1 fgb"),
            ("bp", "simplr", "", f"|- ( {cb} -> {phi} )"),
            ("bw", "simpr", "", f"|- ( {cb} -> w e. X )"),
            ("bi", "syl2anc", "bg ba fia"),
        ] + bwd + [
            ("br", "ralrimiva", "bq"),
            ("bx", "ex", "br"),
            ("qed", "impbid", "fw bx"),
        ],
    )


def conj1(z):
    """Returns the conjugate g h g^-1 of an element."""
    return f"( ( A .+ {z} ) .+ {IA} )"


def conj2(z):
    """Returns the conjugate g^-1 h g of an element."""
    return f"( ( {IA} .+ {z} ) .+ A )"


GRP = "( ( G e. Grp /\\ "
CF = f"( ( {G1} /\\ {PSI} ) /\\ z e. X )"
W1 = f"( z .+ {IA} )"
FWD1 = [
    ("fci", "grpcl", "b p",
     f"|- {GRP}z e. X /\\ {IA} e. X ) -> {W1} e. X )"),
    ("fc", "syl3anc", "fg2 fz fi fci"),
] + psisub("fs", W1) + [
    ("fn", "rspcdva", "fs fp fc"),
    ("fe1i", "grpass", "b p",
     f"|- ( ( G e. Grp /\\ ( A e. X /\\ z e. X /\\ {IA} e. X ) ) -> "
     f"{conj1('z')} = ( A .+ {W1} ) )"),
    ("fe1j", "3jca", "fa2 fz fi",
     f"|- ( {CF} -> ( A e. X /\\ z e. X /\\ {IA} e. X ) )"),
    ("fe1k", "syl2anc", "fg2 fe1j fe1i"),
    ("fe1", "eleq1d", "fe1k",
     f"|- ( {CF} -> "
     f"( {conj1('z')} e. S <-> ( A .+ {W1} ) e. S ) )"),
    ("fe2i", "grpasscan2", "b p i",
     f"|- {GRP}z e. X /\\ A e. X ) -> ( {W1} .+ A ) = z )"),
    ("fe2j", "syl3anc", "fg2 fz fa2 fe2i"),
    ("fe2", "eleq1d", "fe2j",
     f"|- ( {CF} -> "
     f"( ( {W1} .+ A ) e. S <-> z e. S ) )"),
    ("fq0", "3bitrd", "fe1 fn fe2"),
    ("fq", "bicomd", "fq0"),
]

Z1 = "( w .+ A )"
CB1 = (f"( ( {G1} /\\ A. z e. X ( z e. S <-> {conj1('z')} e. S ) ) "
       "/\\ w e. X )")
BWD1 = [
    ("bci", "grpcl", "b p", f"|- {GRP}w e. X /\\ A e. X ) -> {Z1} e. X )"),
    ("bc", "syl3anc", "bg bw ba bci"),
    ("bsa", "eleq1", "",
     f"|- ( z = {Z1} -> ( z e. S <-> {Z1} e. S ) )"),
    ("bsb", "oveq2", "",
     f"|- ( z = {Z1} -> ( A .+ z ) = ( A .+ {Z1} ) )"),
    ("bsc", "oveq1d", "bsb",
     f"|- ( z = {Z1} -> {conj1('z')} = {conj1(Z1)} )"),
    ("bsd", "eleq1d", "bsc",
     f"|- ( z = {Z1} -> ( {conj1('z')} e. S <-> "
     f"{conj1(Z1)} e. S ) )"),
    ("bs", "bibi12d", "bsa bsd"),
    ("bn", "rspcdva", "bs bp bc"),
    ("be1i", "grpass", "b p",
     f"|- ( ( G e. Grp /\\ ( A e. X /\\ w e. X /\\ A e. X ) ) -> "
     f"( ( A .+ w ) .+ A ) = ( A .+ {Z1} ) )"),
    ("be1j", "3jca", "ba bw ba",
     f"|- ( {CB1} -> ( A e. X /\\ w e. X /\\ A e. X ) )"),
    ("be1k", "syl2anc", "bg be1j be1i"),
    ("be1", "oveq1d", "be1k",
     f"|- ( {CB1} -> ( ( ( A .+ w ) .+ A ) .+ {IA} ) = "
     f"{conj1(Z1)} )"),
    ("bcw", "grpcl", "b p",
     f"|- {GRP}A e. X /\\ w e. X ) -> ( A .+ w ) e. X )"),
    ("bcx", "syl3anc", "bg ba bw bcw"),
    ("be2i", "grpmulinvcanr", "b p i",
     f"|- {GRP}( A .+ w ) e. X /\\ A e. X ) -> "
     f"( ( ( A .+ w ) .+ A ) .+ {IA} ) = ( A .+ w ) )"),
    ("be2", "syl3anc", "bg bcx ba be2i"),
    ("be3", "eqtr3d", "be1 be2"),
    ("be4", "eleq1d", "be3",
     f"|- ( {CB1} -> "
     f"( {conj1(Z1)} e. S <-> ( A .+ w ) e. S ) )"),
    ("bq0", "bitrd", "bn be4"),
    ("bq", "bicomd", "bq0"),
]

nmzconj = nmzthm(
    "nmzconj", "Subgroup.mem__set__normalizer__iff",
    "Elementhood in the normalizer, stated with conjugation: an element "
    "satisfies the defining condition of the normalizer of a set in ~ elnmz "
    "iff conjugating by it preserves membership in the set.",
    conj1, FWD1, BWD1,
)

W2 = f"( {IA} .+ z )"
FWD2 = [
    ("fci", "grpcl", "b p",
     f"|- {GRP}{IA} e. X /\\ z e. X ) -> {W2} e. X )"),
    ("fc", "syl3anc", "fg2 fi fz fci"),
] + psisub("fs", W2) + [
    ("fn", "rspcdva", "fs fp fc"),
    ("fe1i", "grpasscan1", "b p i",
     f"|- {GRP}A e. X /\\ z e. X ) -> ( A .+ {W2} ) = z )"),
    ("fe1j", "syl3anc", "fg2 fa2 fz fe1i"),
    ("fe1", "eleq1d", "fe1j",
     f"|- ( {CF} -> "
     f"( ( A .+ {W2} ) e. S <-> z e. S ) )"),
    ("fq", "bitr3d", "fe1 fn"),
]

Z2 = "( A .+ w )"
CB2 = (f"( ( {G1} /\\ A. z e. X ( z e. S <-> {conj2('z')} e. S ) ) "
       "/\\ w e. X )")
BWD2 = [
    ("bci", "grpcl", "b p", f"|- {GRP}A e. X /\\ w e. X ) -> {Z2} e. X )"),
    ("bc", "syl3anc", "bg ba bw bci"),
    ("bsa", "eleq1", "",
     f"|- ( z = {Z2} -> ( z e. S <-> {Z2} e. S ) )"),
    ("bsb", "oveq2", "",
     f"|- ( z = {Z2} -> ( {IA} .+ z ) = ( {IA} .+ {Z2} ) )"),
    ("bsc", "oveq1d", "bsb",
     f"|- ( z = {Z2} -> {conj2('z')} = {conj2(Z2)} )"),
    ("bsd", "eleq1d", "bsc",
     f"|- ( z = {Z2} -> ( {conj2('z')} e. S <-> {conj2(Z2)} e. S ) )"),
    ("bs", "bibi12d", "bsa bsd"),
    ("bn", "rspcdva", "bs bp bc"),
    ("be1i", "grpinvmulcanl", "b p i",
     f"|- {GRP}A e. X /\\ w e. X ) -> ( {IA} .+ {Z2} ) = w )"),
    ("be1j", "syl3anc", "bg ba bw be1i"),
    ("be1", "oveq1d", "be1j",
     f"|- ( {CB2} -> {conj2(Z2)} = ( w .+ A ) )"),
    ("be2", "eleq1d", "be1",
     f"|- ( {CB2} -> ( {conj2(Z2)} e. S <-> ( w .+ A ) e. S ) )"),
    ("bq", "bitrd", "bn be2"),
]

nmzconj2 = nmzthm(
    "nmzconj2", "Subgroup.mem__set__normalizer__iff''",
    "Elementhood in the normalizer, stated with conjugation by the "
    "inverse: an element satisfies the defining condition of the normalizer "
    "of a set in ~ elnmz iff conjugating by its inverse preserves membership "
    "in the set.  Compare ~ nmzconj .",
    conj2, FWD2, BWD2,
)

ALL = [ghmima0, ghmimaeq0, ghmimaker, ghmkerss, ghmresf1, nmzconj, nmzconj2]
