"""Kernels, ranges and isomorphisms of left module homomorphisms."""
AUTHOR = "opus"
EDEFS = "Mathlib.Algebra.Module.Equiv.Defs"
SEQUIV = "Mathlib.Algebra.Module.Submodule.Equiv"
SKER = "Mathlib.Algebra.Module.Submodule.Ker"
SRANGE = "Mathlib.Algebra.Module.Submodule.Range"
SMAP = "Mathlib.Algebra.Module.Submodule.Map"
LH = "F e. ( S LMHom T )"
LI = "F e. ( S LMIso T )"
GH = "F e. ( S GrpHom T )"
BS = "( Base ` S )"
BT = "( Base ` T )"
K = "( `' F \" { .0. } )"


lmimresi = dict(
    label="lmimresi", lean=None, module=None,
    text="The identity function on a left module is an isomorphism.  This "
    "is Mathlib's construction LinearEquiv.refl .  Compare ~ idlmhm .",
    hyps=[("b", "|- B = ( Base ` M )")],
    concl="|- ( M e. LMod -> ( _I |` B ) e. ( M LMIso M ) )",
    steps=[
        ("h", "idlmhm", "b"),
        ("o", "f1oi", "", "|- ( _I |` B ) : B -1-1-onto-> B"),
        ("o2", "a1i", "o",
         "|- ( M e. LMod -> ( _I |` B ) : B -1-1-onto-> B )"),
        ("i", "islmim", "b b",
         "|- ( ( _I |` B ) e. ( M LMIso M ) <-> ( ( _I |` B ) e. "
         "( M LMHom M ) /\\ ( _I |` B ) : B -1-1-onto-> B ) )"),
        ("qed", "sylanbrc", "h o2 i"),
    ],
)

lmicref = dict(
    label="lmicref", lean=None, module=None,
    text="Module isomorphism is reflexive.  Compare ~ lmicsym and "
    "~ lmictra .",
    hyps=[],
    concl="|- ( M e. LMod -> M ~=m M )",
    steps=[
        ("b", "eqid", "", "|- ( Base ` M ) = ( Base ` M )"),
        ("i", "lmimresi", "b"),
        ("c", "brlmici", "",
         "|- ( ( _I |` ( Base ` M ) ) e. ( M LMIso M ) -> M ~=m M )"),
        ("qed", "syl", "i c"),
    ],
)

lmimker = dict(
    label="lmimker", lean="LinearEquiv.ker", module=SKER,
    text="The kernel of an isomorphism of left modules is trivial.  "
    "Compare ~ kerf1ghm .",
    hyps=[("y", "|- Y = ( 0g ` S )"), ("z", "|- .0. = ( 0g ` T )")],
    concl=f"|- ( {LI} -> {K} = {{ Y }} )",
    steps=[
        ("eb", "eqid", "", f"|- {BS} = {BS}"),
        ("ec", "eqid", "", f"|- {BT} = {BT}"),
        ("l", "lmimlmhm", "", f"|- ( {LI} -> {LH} )"),
        ("g0", "lmghm", "", f"|- ( {LH} -> {GH} )"),
        ("g", "syl", "l g0"),
        ("f", "lmimf1o", "eb ec",
         f"|- ( {LI} -> F : {BS} -1-1-onto-> {BT} )"),
        ("f1i", "f1of1", "",
         f"|- ( F : {BS} -1-1-onto-> {BT} -> F : {BS} -1-1-> {BT} )"),
        ("f1", "syl", "f f1i"),
        ("k", "kerf1ghm", "eb ec y z",
         f"|- ( {GH} -> ( F : {BS} -1-1-> {BT} <-> {K} = {{ Y }} ) )"),
        ("k2", "syl", "g k"),
        ("qed", "mpbid", "f1 k2"),
    ],
)

lmimrn = dict(
    label="lmimrn", lean="LinearEquiv.range", module=SEQUIV,
    text="The range of an isomorphism of left modules is the whole "
    "codomain.",
    hyps=[("c", "|- C = ( Base ` T )")],
    concl=f"|- ( {LI} -> ran F = C )",
    steps=[
        ("eb", "eqid", "", f"|- {BS} = {BS}"),
        ("f", "lmimf1o", "eb c", f"|- ( {LI} -> F : {BS} -1-1-onto-> C )"),
        ("o", "f1ofo", "",
         f"|- ( F : {BS} -1-1-onto-> C -> F : {BS} -onto-> C )"),
        ("r", "forn", "", f"|- ( F : {BS} -onto-> C -> ran F = C )"),
        ("qed", "3syl", "f o r"),
    ],
)

A2 = f"( {LI} /\\ X e. B )"
lmimeq0 = dict(
    label="lmimeq0", lean="LinearEquiv.map__eq__zero__iff", module=EDEFS,
    text="An isomorphism of left modules maps exactly the zero vector to "
    "zero.  Compare ~ lmhmf1eq0 .",
    hyps=[("b", "|- B = ( Base ` S )"), ("y", "|- Y = ( 0g ` S )"),
          ("z", "|- .0. = ( 0g ` T )")],
    concl=f"|- ( {A2} -> ( ( F ` X ) = .0. <-> X = Y ) )",
    steps=[
        ("ec", "eqid", "", f"|- {BT} = {BT}"),
        ("l", "lmimlmhm", "", f"|- ( {LI} -> {LH} )"),
        ("la", "adantr", "l", f"|- ( {A2} -> {LH} )"),
        ("f", "lmimf1o", "b ec", f"|- ( {LI} -> F : B -1-1-onto-> {BT} )"),
        ("f1i", "f1of1", "",
         f"|- ( F : B -1-1-onto-> {BT} -> F : B -1-1-> {BT} )"),
        ("f1", "syl", "f f1i"),
        ("f1a", "adantr", "f1", f"|- ( {A2} -> F : B -1-1-> {BT} )"),
        ("x", "simpr", "", f"|- ( {A2} -> X e. B )"),
        ("e", "lmhmf1eq0", "b ec y z",
         f"|- ( ( {LH} /\\ F : B -1-1-> {BT} /\\ X e. B ) -> "
         "( ( F ` X ) = .0. <-> X = Y ) )"),
        ("qed", "syl3anc", "la f1a x e"),
    ],
)

lmimne0 = dict(
    label="lmimne0", lean="LinearEquiv.map__ne__zero__iff", module=EDEFS,
    text="An isomorphism of left modules maps exactly the nonzero vectors "
    "to nonzero vectors.",
    hyps=[("b", "|- B = ( Base ` S )"), ("y", "|- Y = ( 0g ` S )"),
          ("z", "|- .0. = ( 0g ` T )")],
    concl=f"|- ( {A2} -> ( ( F ` X ) =/= .0. <-> X =/= Y ) )",
    steps=[
        ("e", "lmimeq0", "b y z",
         f"|- ( {A2} -> ( ( F ` X ) = .0. <-> X = Y ) )"),
        ("qed", "necon3bid", "e"),
    ],
)

NH = "F e. ( N LMHom O )"
NK = "( `' F \" { .0. } )"
FGK = "( `' ( F o. G ) \" { .0. } )"
KSTEPS = [
    ("c1", "cnvco", "", "|- `' ( F o. G ) = ( `' G o. `' F )"),
    ("c2", "imaeq1i", "c1",
     f"|- {FGK} = ( ( `' G o. `' F ) \" {{ .0. }} )"),
    ("c3", "imaco", "",
     "|- ( ( `' G o. `' F ) \" { .0. } ) = "
     f"( `' G \" {NK} )"),
    ("c4", "eqtri", "c2 c3"),
]

lmhmkerco = dict(
    label="lmhmkerco", lean="LinearMap.ker__le__ker__comp", module=SKER,
    text="The kernel of a function is contained in the kernel of its "
    "composite with a homomorphism of left modules.",
    hyps=[("z", "|- Z = ( 0g ` N )"), ("o", "|- .0. = ( 0g ` O )")],
    concl=f"|- ( {NH} -> ( `' G \" {{ Z }} ) C_ {FGK} )",
    steps=KSTEPS + [
        ("ke", "eqid", "", f"|- {NK} = {NK}"),
        ("ls", "eqid", "", "|- ( LSubSp ` N ) = ( LSubSp ` N )"),
        ("kl", "lmhmkerlss", "ke o ls",
         f"|- ( {NH} -> {NK} e. ( LSubSp ` N ) )"),
        ("m", "lmhmlmod1", "", f"|- ( {NH} -> N e. LMod )"),
        ("z0", "lss0cl", "z ls",
         f"|- ( ( N e. LMod /\\ {NK} e. ( LSubSp ` N ) ) -> Z e. {NK} )"),
        ("z1", "syl2anc", "m kl z0"),
        ("s", "snssd", "z1"),
        ("i", "imass2", "",
         f"|- ( {{ Z }} C_ {NK} -> ( `' G \" {{ Z }} ) C_ "
         f"( `' G \" {NK} ) )"),
        ("s2", "syl", "s i"),
        ("qed", "sseqtrrdi", "s2 c4"),
    ],
)

F1 = f"( {NH} /\\ F : C -1-1-> D )"
lmhmkercof1 = dict(
    label="lmhmkercof1", lean="LinearMap.ker__comp__of__ker__eq__bot",
    module=SKER,
    text="Composing a function with an injective homomorphism of left "
    "modules does not change its kernel.",
    hyps=[("c", "|- C = ( Base ` N )"), ("d", "|- D = ( Base ` O )"),
          ("z", "|- Z = ( 0g ` N )"), ("o", "|- .0. = ( 0g ` O )")],
    concl=f"|- ( {F1} -> {FGK} = ( `' G \" {{ Z }} ) )",
    steps=KSTEPS + [
        ("g", "lmghm", "", f"|- ( {NH} -> F e. ( N GrpHom O ) )"),
        ("k", "kerf1ghm", "c d z o",
         "|- ( F e. ( N GrpHom O ) -> ( F : C -1-1-> D <-> "
         f"{NK} = {{ Z }} ) )"),
        ("k2", "syl", "g k"),
        ("k3", "biimpa", "k2"),
        ("i", "imaeq2d", "k3",
         f"|- ( {F1} -> ( `' G \" {NK} ) = ( `' G \" {{ Z }} ) )"),
        ("qed", "eqtrid", "c4 i"),
    ],
)

NI = "F e. ( N LMIso O )"
lmimkerco = dict(
    label="lmimkerco", lean="LinearEquiv.ker__comp", module=SKER,
    text="Composing a function with an isomorphism of left modules does "
    "not change its kernel.",
    hyps=[("z", "|- Z = ( 0g ` N )"), ("o", "|- .0. = ( 0g ` O )")],
    concl=f"|- ( {NI} -> {FGK} = ( `' G \" {{ Z }} ) )",
    steps=[
        ("ec", "eqid", "", "|- ( Base ` N ) = ( Base ` N )"),
        ("ed", "eqid", "", "|- ( Base ` O ) = ( Base ` O )"),
        ("l", "lmimlmhm", "", f"|- ( {NI} -> {NH} )"),
        ("f", "lmimf1o", "ec ed",
         f"|- ( {NI} -> F : ( Base ` N ) -1-1-onto-> ( Base ` O ) )"),
        ("f1i", "f1of1", "",
         "|- ( F : ( Base ` N ) -1-1-onto-> ( Base ` O ) -> "
         "F : ( Base ` N ) -1-1-> ( Base ` O ) )"),
        ("f1", "syl", "f f1i"),
        ("e", "lmhmkercof1", "ec ed z o",
         f"|- ( ( {NH} /\\ F : ( Base ` N ) -1-1-> ( Base ` O ) ) -> "
         f"{FGK} = ( `' G \" {{ Z }} ) )"),
        ("qed", "syl2anc", "l f1 e"),
    ],
)

lmhmker0 = dict(
    label="lmhmker0", lean="LinearMap.ker__zero", module=SKER,
    text="The kernel of the zero homomorphism ( ~ 0lmhm ) is the whole "
    "domain.",
    hyps=[("z", "|- .0. = ( 0g ` N )")],
    concl="|- ( `' ( B X. { .0. } ) \" { .0. } ) = B",
    steps=[
        ("v", "fvexi", "z"),
        ("f", "fconst", "v", "|- ( B X. { .0. } ) : B --> { .0. }"),
        ("i", "fimacnv", "",
         "|- ( ( B X. { .0. } ) : B --> { .0. } -> "
         "( `' ( B X. { .0. } ) \" { .0. } ) = B )"),
        ("qed", "ax-mp", "f i"),
    ],
)

lmhmrn0 = dict(
    label="lmhmrn0", lean="LinearMap.range__zero", module=SRANGE,
    text="The range of the zero homomorphism ( ~ 0lmhm ) is the zero "
    "subspace.",
    hyps=[("b", "|- B = ( Base ` M )")],
    concl="|- ( M e. LMod -> ran ( B X. { .0. } ) = { .0. } )",
    steps=[
        ("n", "lmodbn0", "b"),
        ("r", "rnxp", "",
         "|- ( B =/= (/) -> ran ( B X. { .0. } ) = { .0. } )"),
        ("qed", "syl", "n r"),
    ],
)

lmhmkerid = dict(
    label="lmhmkerid", lean="LinearMap.ker__id", module=SKER,
    text="The kernel of the identity homomorphism ( ~ idlmhm ) is the zero "
    "subspace.",
    hyps=[("b", "|- B = ( Base ` M )"), ("z", "|- .0. = ( 0g ` M )")],
    concl="|- ( M e. LMod -> ( `' ( _I |` B ) \" { .0. } ) = { .0. } )",
    steps=[
        ("c", "cnvresid", "", "|- `' ( _I |` B ) = ( _I |` B )"),
        ("ci", "imaeq1i", "c",
         "|- ( `' ( _I |` B ) \" { .0. } ) = ( ( _I |` B ) \" { .0. } )"),
        ("z0", "lmod0vcl", "b z"),
        ("s", "snssd", "z0"),
        ("r", "resiima", "",
         "|- ( { .0. } C_ B -> ( ( _I |` B ) \" { .0. } ) = { .0. } )"),
        ("r2", "syl", "s r"),
        ("qed", "eqtrid", "ci r2"),
    ],
)

ZB = "( B X. { .0. } )"
lmhmrneq0 = dict(
    label="lmhmrneq0", lean="LinearMap.range__eq__bot", module=SRANGE,
    text="A homomorphism of left modules has zero range iff it is the zero "
    "homomorphism.",
    hyps=[("b", "|- B = ( Base ` S )"), ("z", "|- .0. = ( 0g ` T )")],
    concl=f"|- ( {LH} -> ( ran F = {{ .0. }} <-> F = {ZB} ) )",
    steps=[
        ("ec", "eqid", "", f"|- {BT} = {BT}"),
        ("f", "lmhmf", "b ec", f"|- ( {LH} -> F : B --> {BT} )"),
        ("fn", "ffn", "", f"|- ( F : B --> {BT} -> F Fn B )"),
        ("f2", "syl", "f fn"),
        ("m", "lmhmlmod1", "", f"|- ( {LH} -> S e. LMod )"),
        ("n", "lmodbn0", "b", "|- ( S e. LMod -> B =/= (/) )"),
        ("n2", "syl", "m n"),
        ("c", "fconst5", "",
         f"|- ( ( F Fn B /\\ B =/= (/) ) -> ( F = {ZB} <-> "
         "ran F = { .0. } ) )"),
        ("c2", "syl2anc", "f2 n2 c"),
        ("qed", "bicomd", "c2"),
    ],
)

lmhmkereq = dict(
    label="lmhmkereq", lean="LinearMap.ker__eq__top", module=SKER,
    text="A homomorphism of left modules has the whole domain as kernel "
    "iff it is the zero homomorphism.",
    hyps=[("b", "|- B = ( Base ` S )"), ("z", "|- .0. = ( 0g ` T )")],
    concl=f"|- ( {LH} -> ( {K} = B <-> F = {ZB} ) )",
    steps=[
        ("ec", "eqid", "", f"|- {BT} = {BT}"),
        ("f", "lmhmf", "b ec", f"|- ( {LH} -> F : B --> {BT} )"),
        ("fn", "ffn", "", f"|- ( F : B --> {BT} -> F Fn B )"),
        ("f2", "syl", "f fn"),
        ("c4", "fconst4", "",
         f"|- ( F : B --> {{ .0. }} <-> ( F Fn B /\\ {K} = B ) )"),
        ("c5", "baib", "c4",
         f"|- ( F Fn B -> ( F : B --> {{ .0. }} <-> {K} = B ) )"),
        ("c6", "syl", "f2 c5"),
        ("v", "fvexi", "z"),
        ("c2", "fconst2", "v",
         f"|- ( F : B --> {{ .0. }} <-> F = {ZB} )"),
        ("c7", "bitr3id", "c2 c6"),
        ("qed", "bicomd", "c7"),
    ],
)

FG = f"( {NH} /\\ G e. ( M LMHom N ) )"
lmhmrnker = dict(
    label="lmhmrnker", lean="LinearMap.range__le__ker__iff", module=SRANGE,
    text="The range of a homomorphism of left modules is contained in the "
    "kernel of another iff their composite is the zero homomorphism.",
    hyps=[("b", "|- B = ( Base ` M )"), ("o", "|- .0. = ( 0g ` O )")],
    concl=f"|- ( {FG} -> ( ran G C_ {NK} <-> ( F o. G ) = {ZB} ) )",
    steps=[
        ("fl", "simpl", "", f"|- ( {FG} -> {NH} )"),
        ("gl", "simpr", "", f"|- ( {FG} -> G e. ( M LMHom N ) )"),
        ("fg0", "lmghm", "", f"|- ( {NH} -> F e. ( N GrpHom O ) )"),
        ("fg", "syl", "fl fg0"),
        ("rl0", "lmhmrnlss", "",
         "|- ( G e. ( M LMHom N ) -> ran G e. ( LSubSp ` N ) )"),
        ("rl", "syl", "gl rl0"),
        ("nm0", "lmhmlmod2", "", "|- ( G e. ( M LMHom N ) -> N e. LMod )"),
        ("nm", "syl", "gl nm0"),
        ("ls", "eqid", "", "|- ( LSubSp ` N ) = ( LSubSp ` N )"),
        ("sg0", "lsssubg", "ls",
         "|- ( ( N e. LMod /\\ ran G e. ( LSubSp ` N ) ) -> "
         "ran G e. ( SubGrp ` N ) )"),
        ("sg", "syl2anc", "nm rl sg0"),
        ("ez", "eqid", "", "|- ( 0g ` N ) = ( 0g ` N )"),
        ("e0", "ghmimaeq0", "ez o",
         "|- ( ( F e. ( N GrpHom O ) /\\ ran G e. ( SubGrp ` N ) ) -> "
         f"( ( F \" ran G ) = {{ .0. }} <-> ran G C_ {NK} ) )"),
        ("e", "syl2anc", "fg sg e0"),
        ("h", "lmhmco", "", f"|- ( {FG} -> ( F o. G ) e. ( M LMHom O ) )"),
        ("r0", "lmhmrneq0", "b o",
         "|- ( ( F o. G ) e. ( M LMHom O ) -> ( ran ( F o. G ) = "
         f"{{ .0. }} <-> ( F o. G ) = {ZB} ) )"),
        ("r", "syl", "h r0"),
        ("rc", "rnco2", "", "|- ran ( F o. G ) = ( F \" ran G )"),
        ("rc2", "eqeq1i", "rc",
         "|- ( ran ( F o. G ) = { .0. } <-> ( F \" ran G ) = { .0. } )"),
        ("r2", "bitr3id", "rc2 r"),
        ("qed", "bitr3d", "e r2"),
    ],
)

UX = f"( {LI} /\\ U e. X )"
lmimimaeq0 = dict(
    label="lmimimaeq0", lean="Submodule.map__eq__bot__iff", module=SMAP,
    text="The image of a subspace under an isomorphism of left modules is "
    "zero iff the subspace is zero.",
    hyps=[("x", "|- X = ( LSubSp ` S )"), ("y", "|- Y = ( 0g ` S )"),
          ("z", "|- .0. = ( 0g ` T )")],
    concl=f"|- ( {UX} -> ( ( F \" U ) = {{ .0. }} <-> U = {{ Y }} ) )",
    steps=[
        ("l", "lmimlmhm", "", f"|- ( {LI} -> {LH} )"),
        ("g0", "lmghm", "", f"|- ( {LH} -> {GH} )"),
        ("g1", "syl", "l g0"),
        ("g", "adantr", "g1", f"|- ( {UX} -> {GH} )"),
        ("m0", "lmhmlmod1", "", f"|- ( {LH} -> S e. LMod )"),
        ("m1", "syl", "l m0"),
        ("m", "adantr", "m1", f"|- ( {UX} -> S e. LMod )"),
        ("u", "simpr", "", f"|- ( {UX} -> U e. X )"),
        ("sg0", "lsssubg", "x",
         "|- ( ( S e. LMod /\\ U e. X ) -> U e. ( SubGrp ` S ) )"),
        ("sg", "syl2anc", "m u sg0"),
        ("e0", "ghmimaeq0", "y z",
         f"|- ( ( {GH} /\\ U e. ( SubGrp ` S ) ) -> "
         f"( ( F \" U ) = {{ .0. }} <-> U C_ {K} ) )"),
        ("e", "syl2anc", "g sg e0"),
        ("k1", "lmimker", "y z", f"|- ( {LI} -> {K} = {{ Y }} )"),
        ("k", "adantr", "k1", f"|- ( {UX} -> {K} = {{ Y }} )"),
        ("k2", "sseq2d", "k",
         f"|- ( {UX} -> ( U C_ {K} <-> U C_ {{ Y }} ) )"),
        ("n0", "lssn0", "x", "|- ( U e. X -> U =/= (/) )"),
        ("n1", "syl", "u n0"),
        ("n2", "neneqd", "n1"),
        ("bo", "biorf", "",
         "|- ( -. U = (/) -> ( U = { Y } <-> "
         "( U = (/) \\/ U = { Y } ) ) )"),
        ("b1", "syl", "n2 bo"),
        ("ss", "sssn", "",
         "|- ( U C_ { Y } <-> ( U = (/) \\/ U = { Y } ) )"),
        ("b2", "bitr4id", "ss b1",
         f"|- ( {UX} -> ( U C_ {{ Y }} <-> U = {{ Y }} ) )"),
        ("qed", "3bitrd", "e k2 b2"),
    ],
)

UC = "( F \" U ) = C"
lmimimaeq = dict(
    label="lmimimaeq", lean="Submodule.map__eq__top__iff", module=SMAP,
    text="The image of a subspace under an isomorphism of left modules is "
    "the whole codomain iff the subspace is the whole domain.",
    hyps=[("b", "|- B = ( Base ` S )"), ("c", "|- C = ( Base ` T )"),
          ("x", "|- X = ( LSubSp ` S )")],
    concl=f"|- ( {UX} -> ( {UC} <-> U = B ) )",
    steps=[
        ("f0", "lmimf1o", "b c", f"|- ( {LI} -> F : B -1-1-onto-> C )"),
        ("f", "adantr", "f0", f"|- ( {UX} -> F : B -1-1-onto-> C )"),
        ("u0", "simpr", "", f"|- ( {UX} -> U e. X )"),
        ("us", "lssss", "b x", "|- ( U e. X -> U C_ B )"),
        ("u", "syl", "u0 us"),
        ("f1i", "f1of1", "", "|- ( F : B -1-1-onto-> C -> F : B -1-1-> C )"),
        ("f1", "syl", "f f1i"),
        ("ia0", "f1imacnv", "",
         "|- ( ( F : B -1-1-> C /\\ U C_ B ) -> "
         "( `' F \" ( F \" U ) ) = U )"),
        ("ia", "syl2anc", "f1 u ia0"),
        ("ffi", "f1of", "", "|- ( F : B -1-1-onto-> C -> F : B --> C )"),
        ("fci", "fimacnv", "", "|- ( F : B --> C -> ( `' F \" C ) = B )"),
        ("ff", "3syl", "f ffi fci"),
        ("ia1", "adantr", "ia",
         f"|- ( ( {UX} /\\ {UC} ) -> ( `' F \" ( F \" U ) ) = U )"),
        ("e1", "imaeq2", "",
         f"|- ( {UC} -> ( `' F \" ( F \" U ) ) = ( `' F \" C ) )"),
        ("e1a", "adantl", "e1",
         f"|- ( ( {UX} /\\ {UC} ) -> "
         "( `' F \" ( F \" U ) ) = ( `' F \" C ) )"),
        ("ff1", "adantr", "ff",
         f"|- ( ( {UX} /\\ {UC} ) -> ( `' F \" C ) = B )"),
        ("w1", "eqtr3d", "ia1 e1a"),
        ("w2", "eqtrd", "w1 ff1"),
        ("fwd", "ex", "w2"),
        ("o", "f1ofo", "", "|- ( F : B -1-1-onto-> C -> F : B -onto-> C )"),
        ("oi", "foima", "", "|- ( F : B -onto-> C -> ( F \" B ) = C )"),
        ("fb", "3syl", "f o oi"),
        ("fb1", "adantr", "fb",
         f"|- ( ( {UX} /\\ U = B ) -> ( F \" B ) = C )"),
        ("i1", "imaeq2", "", "|- ( U = B -> ( F \" U ) = ( F \" B ) )"),
        ("i2", "adantl", "i1",
         f"|- ( ( {UX} /\\ U = B ) -> ( F \" U ) = ( F \" B ) )"),
        ("b1", "eqtrd", "i2 fb1"),
        ("bwd", "ex", "b1"),
        ("qed", "impbid", "fwd bwd"),
    ],
)

ALL = [
    lmimresi, lmicref, lmimker, lmimrn, lmimeq0, lmimne0, lmhmkerco,
    lmhmkercof1, lmimkerco, lmhmker0, lmhmrn0, lmhmkerid, lmhmrneq0,
    lmhmkereq, lmhmrnker, lmimimaeq0, lmimimaeq,
]
