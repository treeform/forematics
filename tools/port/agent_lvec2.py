"""Linear maps on spans, scalar injectivity and bases, second pass."""
AUTHOR = "opus"
SPAN = "Mathlib.LinearAlgebra.Span.Basic"
SDEFS = "Mathlib.LinearAlgebra.Span.Defs"
EQL = "Mathlib.Algebra.Module.Submodule.EqLocus"
FREE = "Mathlib.Algebra.Module.Torsion.Free"
BDEFS = "Mathlib.LinearAlgebra.Basis.Defs"
BBASIC = "Mathlib.LinearAlgebra.Basis.Basic"
FH = "F e. ( S LMHom T )"
GH = "G e. ( S LMHom T )"
BT = "( Base ` T )"
BS = "( Base ` S )"
SS = "( LSubSp ` S )"
ST = "( LSubSp ` T )"
KS = "( LSpan ` S )"
LT = "( LSpan ` T )"
HB = ("b", "|- B = ( Base ` S )")
HV = ("v", "|- V = ( Base ` S )")
HC = ("c", "|- C = ( Base ` T )")
HK = ("k", "|- K = ( LSpan ` S )")
HL = ("l", "|- L = ( LSpan ` T )")
H3 = f"( {FH} /\\ {GH} /\\ X C_ B )"
EX = "( F |` X ) = ( G |` X )"
PE = f"( {H3} /\\ {EX} )"
D = "dom ( F i^i G )"
KX = "( K ` X )"
RK = f"( F |` {KX} ) = ( G |` {KX} )"


def eqid(name, cls):
    """Returns a step proving that a class equals itself."""
    return (name, "eqid", "", f"|- {cls} = {cls}")


def dvs(bound, others):
    """Returns ` $d ` lines keeping the bound variables apart."""
    out = [f"$d {' '.join(bound)} $."] if len(bound) > 1 else []
    for v in others:
        out.append(f"$d {' '.join(bound)} {v} $.")
    return out


def fnsteps(bas):
    """Returns steps proving that F and G are functions on a base set."""
    return [
        eqid("c", BT),
        ("ff0", "lmhmf", "b c", f"|- ( {FH} -> F : {bas} --> {BT} )"),
        ("ff", "syl", "f ff0"),
        ("fn", "ffnd", "ff"),
        ("gf0", "lmhmf", "b c", f"|- ( {GH} -> G : {bas} --> {BT} )"),
        ("gf", "syl", "g gf0"),
        ("gn", "ffnd", "gf"),
    ]


lmhmeqlsp = dict(
    label="lmhmeqlsp", lean="LinearMap.eqOn__span'", module=SPAN,
    text="Two module homomorphisms which agree on a set of vectors agree "
    "on its span.  Compare ~ ghmeqmrc .",
    hyps=[HB, HK],
    concl=f"|- ( {PE} -> {RK} )",
    steps=[
        ("f", "simpl1", "", f"|- ( {PE} -> {FH} )"),
        ("g", "simpl2", "", f"|- ( {PE} -> {GH} )"),
        ("x", "simpl3", "", f"|- ( {PE} -> X C_ B )"),
        ("e", "simpr", "", f"|- ( {PE} -> {EX} )"),
        *fnsteps("B"),
        ("rq0", "fnreseql", "",
         f"|- ( ( F Fn B /\\ G Fn B /\\ X C_ B ) -> ( {EX} <-> "
         f"X C_ {D} ) )"),
        ("rq", "syl3anc", "fn gn x rq0"),
        ("xe", "mpbid", "e rq"),
        eqid("u", SS),
        ("eq0", "lmhmeql", "u",
         f"|- ( ( {FH} /\\ {GH} ) -> {D} e. {SS} )"),
        ("eq", "syl2anc", "f g eq0"),
        ("m10", "lmhmlmod1", "", f"|- ( {FH} -> S e. LMod )"),
        ("m1", "syl", "f m10"),
        ("ks0", "lspssp", "u k",
         f"|- ( ( S e. LMod /\\ {D} e. {SS} /\\ X C_ {D} ) -> "
         f"{KX} C_ {D} )"),
        ("ks", "syl3anc", "m1 eq xe ks0"),
        ("kb0", "lspssv", "b k",
         f"|- ( ( S e. LMod /\\ X C_ B ) -> {KX} C_ B )"),
        ("kb", "syl2anc", "m1 x kb0"),
        ("rk0", "fnreseql", "",
         f"|- ( ( F Fn B /\\ G Fn B /\\ {KX} C_ B ) -> "
         f"( {RK} <-> {KX} C_ {D} ) )"),
        ("rk", "syl3anc", "fn gn kb rk0"),
        ("qed", "mpbird", "ks rk"),
    ],
)

RKX = f"( ( F |` {KX} ) |` X ) = ( ( G |` {KX} ) |` X )"
lmhmeqlspb = dict(
    label="lmhmeqlspb", lean="LinearMap.eqOn__span__iff", module=SPAN,
    text="Two module homomorphisms agree on the span of a set of vectors "
    "iff they agree on the set.  Biconditional form of ~ lmhmeqlsp .",
    hyps=[HB, HK],
    concl=f"|- ( {H3} -> ( {RK} <-> {EX} ) )",
    steps=[
        ("f", "simp1", "", f"|- ( {H3} -> {FH} )"),
        ("x", "simp3", "", f"|- ( {H3} -> X C_ B )"),
        ("m10", "lmhmlmod1", "", f"|- ( {FH} -> S e. LMod )"),
        ("m1", "syl", "f m10"),
        ("ki0", "lspssid", "b k",
         f"|- ( ( S e. LMod /\\ X C_ B ) -> X C_ {KX} )"),
        ("ki", "syl2anc", "m1 x ki0"),
        ("ra0", "resabs1", "",
         f"|- ( X C_ {KX} -> ( ( F |` {KX} ) |` X ) = ( F |` X ) )"),
        ("ra", "syl", "ki ra0"),
        ("rb0", "resabs1", "",
         f"|- ( X C_ {KX} -> ( ( G |` {KX} ) |` X ) = ( G |` X ) )"),
        ("rb", "syl", "ki rb0"),
        ("rq", "eqeq12d", "ra rb"),
        ("rq2", "biimpd", "rq"),
        ("rr", "reseq1", "", f"|- ( {RK} -> {RKX} )"),
        ("d1", "syl5", "rr rq2"),
        ("e0", "lmhmeqlsp", "b k", f"|- ( {PE} -> {RK} )"),
        ("d2", "ex", "e0"),
        ("qed", "impbid", "d1 d2"),
    ],
)

PD = f"( {H3} /\\ ( {KX} = B /\\ {EX} ) )"
lmhmeqlsp2 = dict(
    label="lmhmeqlsp2", lean="LinearMap.ext__on", module=SPAN,
    text="Two module homomorphisms which agree on a spanning set are "
    "equal.  Compare ~ ghmeqmrc2 and ~ lspextmo .",
    hyps=[HB, HK],
    concl=f"|- ( {PD} -> F = G )",
    steps=[
        ("f", "simpl1", "", f"|- ( {PD} -> {FH} )"),
        ("g", "simpl2", "", f"|- ( {PD} -> {GH} )"),
        *fnsteps("B"),
        ("a", "simpl", "", f"|- ( {PD} -> {H3} )"),
        ("e", "simprr", "", f"|- ( {PD} -> {EX} )"),
        ("j", "jca", "a e"),
        ("r0", "lmhmeqlsp", "b k", f"|- ( {PE} -> {RK} )"),
        ("r", "syl", "j r0"),
        ("kq", "simprl", "", f"|- ( {PD} -> {KX} = B )"),
        ("rf", "reseq2d", "kq",
         f"|- ( {PD} -> ( F |` {KX} ) = ( F |` B ) )"),
        ("rg", "reseq2d", "kq",
         f"|- ( {PD} -> ( G |` {KX} ) = ( G |` B ) )"),
        ("rb", "3eqtr3d", "r rf rg"),
        ("df0", "fnresdm", "", "|- ( F Fn B -> ( F |` B ) = F )"),
        ("df", "syl", "fn df0"),
        ("dg0", "fnresdm", "", "|- ( G Fn B -> ( G |` B ) = G )"),
        ("dg", "syl", "gn dg0"),
        ("qed", "3eqtr3d", "rb df dg"),
    ],
)

PS = f"( {H3} /\\ {KX} = B )"
lmhmeqlspb2 = dict(
    label="lmhmeqlspb2", lean="Submodule.linearMap__eq__iff__of__span__eq__top",
    module=SPAN,
    text="Two module homomorphisms are equal iff they agree on a spanning "
    "set.  Biconditional form of ~ lmhmeqlsp2 .",
    hyps=[HB, HK],
    concl=f"|- ( {PS} -> ( F = G <-> {EX} ) )",
    steps=[
        ("r0", "reseq1", "", f"|- ( F = G -> {EX} )"),
        ("d1", "a1i", "r0", f"|- ( {PS} -> ( F = G -> {EX} ) )"),
        ("e0", "lmhmeqlsp2", "b k", f"|- ( {PD} -> F = G )"),
        ("d2", "expr", "e0"),
        ("qed", "impbid", "d1 d2"),
    ],
)

H3J = f"( {FH} /\\ {GH} /\\ B e. J )"
PJ = f"( {H3J} /\\ ( F |` B ) = ( G |` B ) )"
KB = f"( {KS} ` B )"
lbslmhmeq = dict(
    label="lbslmhmeq", lean="Module.Basis.ext", module=BDEFS,
    text="Two module homomorphisms which agree on a basis are equal.  "
    "Special case of ~ lmhmeqlsp2 .",
    hyps=[HV, ("j", "|- J = ( LBasis ` S )")],
    concl=f"|- ( {PJ} -> F = G )",
    steps=[
        eqid("n", KS),
        ("f", "simpl1", "", f"|- ( {PJ} -> {FH} )"),
        ("g", "simpl2", "", f"|- ( {PJ} -> {GH} )"),
        ("bj", "simpl3", "", f"|- ( {PJ} -> B e. J )"),
        ("bv0", "lbsss", "v j", "|- ( B e. J -> B C_ V )"),
        ("bv", "syl", "bj bv0"),
        ("h3", "3jca", "f g bv"),
        ("sp0", "lbssp", "v j n", f"|- ( B e. J -> {KB} = V )"),
        ("sp", "syl", "bj sp0"),
        ("e", "simpr", "", f"|- ( {PJ} -> ( F |` B ) = ( G |` B ) )"),
        ("j1", "jca", "sp e"),
        ("j2", "jca", "h3 j1"),
        ("q0", "lmhmeqlsp2", "v n",
         f"|- ( ( ( {FH} /\\ {GH} /\\ B C_ V ) /\\ ( {KB} = V /\\ "
         f"( F |` B ) = ( G |` B ) ) ) -> F = G )"),
        ("qed", "syl", "j2 q0"),
    ],
)

XY = "( X u. Y )"
KXY = f"( {KS} ` {XY} )"
EY = "( F |` Y ) = ( G |` Y )"
PU = f"( ( {FH} /\\ {GH} ) /\\ ( X e. U /\\ Y e. U ) /\\ ( {EX} /\\ {EY} ) )"
SXY = "( X .(+) Y )"
lmhmeqlsm = dict(
    label="lmhmeqlsm", lean="LinearMap.eqOn__sup", module=EQL,
    text="Two module homomorphisms which agree on two subspaces agree on "
    "their sum.",
    hyps=[("u", "|- U = ( LSubSp ` S )"), ("p", "|- .(+) = ( LSSum ` S )")],
    concl=f"|- ( {PU} -> ( F |` {SXY} ) = ( G |` {SXY} ) )",
    steps=[
        eqid("b", BS),
        eqid("k", KS),
        ("f", "simp1l", "", f"|- ( {PU} -> {FH} )"),
        ("g", "simp1r", "", f"|- ( {PU} -> {GH} )"),
        ("xu", "simp2l", "", f"|- ( {PU} -> X e. U )"),
        ("yu", "simp2r", "", f"|- ( {PU} -> Y e. U )"),
        ("ex", "simp3l", "", f"|- ( {PU} -> {EX} )"),
        ("ey", "simp3r", "", f"|- ( {PU} -> {EY} )"),
        ("m10", "lmhmlmod1", "", f"|- ( {FH} -> S e. LMod )"),
        ("m1", "syl", "f m10"),
        ("xb0", "lssss", "b u", f"|- ( X e. U -> X C_ {BS} )"),
        ("xb", "syl", "xu xb0"),
        ("yb0", "lssss", "b u", f"|- ( Y e. U -> Y C_ {BS} )"),
        ("yb", "syl", "yu yb0"),
        ("xyb", "unssd", "xb yb"),
        ("uu", "uneq12d", "ex ey"),
        ("rf", "resundi", "",
         f"|- ( F |` {XY} ) = ( ( F |` X ) u. ( F |` Y ) )"),
        ("rg", "resundi", "",
         f"|- ( G |` {XY} ) = ( ( G |` X ) u. ( G |` Y ) )"),
        ("exy", "3eqtr4g", "uu rf rg"),
        ("h3", "3jca", "f g xyb"),
        ("j", "jca", "h3 exy"),
        ("r0", "lmhmeqlsp", "b k",
         f"|- ( ( ( {FH} /\\ {GH} /\\ {XY} C_ {BS} ) /\\ "
         f"( F |` {XY} ) = ( G |` {XY} ) ) -> "
         f"( F |` {KXY} ) = ( G |` {KXY} ) )"),
        ("r", "syl", "j r0"),
        ("sm0", "lsmsp", "u k p",
         f"|- ( ( S e. LMod /\\ X e. U /\\ Y e. U ) -> {SXY} = {KXY} )"),
        ("sm", "syl3anc", "m1 xu yu sm0"),
        ("sf", "reseq2d", "sm",
         f"|- ( {PU} -> ( F |` {SXY} ) = ( F |` {KXY} ) )"),
        ("sg", "reseq2d", "sm",
         f"|- ( {PU} -> ( G |` {SXY} ) = ( G |` {KXY} ) )"),
        ("qed", "3eqtr4d", "r sf sg"),
    ],
)

KU = "( K ` U )"
FU = "( F \" U )"
LFU = f"( L ` {FU} )"
P7 = f"( {FH} /\\ U C_ V /\\ X e. {KU} )"
lmhmlspel = dict(
    label="lmhmlspel", lean="Submodule.apply__mem__span__image__of__mem__span",
    module=SPAN,
    text="A module homomorphism maps a vector of the span of a set into "
    "the span of the image of the set.  Compare ~ lmhmlsp .",
    hyps=[HV, HK, HL],
    concl=f"|- ( {P7} -> ( F ` X ) e. {LFU} )",
    steps=[
        eqid("c", BT),
        ("f", "simp1", "", f"|- ( {P7} -> {FH} )"),
        ("u", "simp2", "", f"|- ( {P7} -> U C_ V )"),
        ("x", "simp3", "", f"|- ( {P7} -> X e. {KU} )"),
        ("ff0", "lmhmf", "v c", f"|- ( {FH} -> F : V --> {BT} )"),
        ("ff", "syl", "f ff0"),
        ("fn", "ffnd", "ff"),
        ("m10", "lmhmlmod1", "", f"|- ( {FH} -> S e. LMod )"),
        ("m1", "syl", "f m10"),
        ("kv0", "lspssv", "v k",
         f"|- ( ( S e. LMod /\\ U C_ V ) -> {KU} C_ V )"),
        ("kv", "syl2anc", "m1 u kv0"),
        ("fv0", "fnfvima", "",
         f"|- ( ( F Fn V /\\ {KU} C_ V /\\ X e. {KU} ) -> "
         f"( F ` X ) e. ( F \" {KU} ) )"),
        ("fv", "syl3anc", "fn kv x fv0"),
        ("e0", "lmhmlsp", "v k l",
         f"|- ( ( {FH} /\\ U C_ V ) -> ( F \" {KU} ) = {LFU} )"),
        ("e", "syl2anc", "f u e0"),
        ("qed", "eleqtrd", "fv e"),
    ],
)

P8 = f"( {FH} /\\ F : V -1-1-> C /\\ ( U C_ V /\\ X e. V ) )"
lmhmlspelb = dict(
    label="lmhmlspelb", lean="Submodule.apply__mem__span__image__iff__mem__span",
    module=SPAN,
    text="An injective module homomorphism maps a vector into the span of "
    "the image of a set iff the vector lies in the span of the set.  "
    "Converse of ~ lmhmlspel for injective maps.",
    hyps=[HV, HK, HL],
    concl=f"|- ( {P8} -> ( ( F ` X ) e. {LFU} <-> X e. {KU} ) )",
    steps=[
        ("f", "simp1", "", f"|- ( {P8} -> {FH} )"),
        ("f1", "simp2", "", f"|- ( {P8} -> F : V -1-1-> C )"),
        ("u", "simp3l", "", f"|- ( {P8} -> U C_ V )"),
        ("x", "simp3r", "", f"|- ( {P8} -> X e. V )"),
        ("m10", "lmhmlmod1", "", f"|- ( {FH} -> S e. LMod )"),
        ("m1", "syl", "f m10"),
        ("kv0", "lspssv", "v k",
         f"|- ( ( S e. LMod /\\ U C_ V ) -> {KU} C_ V )"),
        ("kv", "syl2anc", "m1 u kv0"),
        ("e0", "lmhmlsp", "v k l",
         f"|- ( ( {FH} /\\ U C_ V ) -> ( F \" {KU} ) = {LFU} )"),
        ("e1", "syl2anc", "f u e0"),
        ("e", "eleq2d", "e1",
         f"|- ( {P8} -> ( ( F ` X ) e. ( F \" {KU} ) <-> "
         f"( F ` X ) e. {LFU} ) )"),
        ("i0", "f1elima", "",
         f"|- ( ( F : V -1-1-> C /\\ X e. V /\\ {KU} C_ V ) -> "
         f"( ( F ` X ) e. ( F \" {KU} ) <-> X e. {KU} ) )"),
        ("i", "syl3anc", "f1 x kv i0"),
        ("qed", "bitr3d", "e i"),
    ],
)

PV = f"( {FH} /\\ Y C_ C )"
LY = "( L ` Y )"
QY = f"( `' F \" {LY} )"
lmhmlsppreima = dict(
    label="lmhmlsppreima", lean="Submodule.span__preimage__le", module=SPAN,
    text="The span of the preimage of a set under a module homomorphism is "
    "contained in the preimage of the span of the set.  Compare "
    "~ ghmmrcpreima .",
    hyps=[HC, HK, HL],
    concl=f"|- ( {PV} -> ( K ` ( `' F \" Y ) ) C_ {QY} )",
    steps=[
        eqid("ss", SS),
        eqid("st", ST),
        ("f", "simpl", "", f"|- ( {PV} -> {FH} )"),
        ("y", "simpr", "", f"|- ( {PV} -> Y C_ C )"),
        ("m10", "lmhmlmod1", "", f"|- ( {FH} -> S e. LMod )"),
        ("m1", "syl", "f m10"),
        ("m20", "lmhmlmod2", "", f"|- ( {FH} -> T e. LMod )"),
        ("m2", "syl", "f m20"),
        ("lc0", "lspcl", "c st l",
         f"|- ( ( T e. LMod /\\ Y C_ C ) -> {LY} e. {ST} )"),
        ("lc", "syl2anc", "m2 y lc0"),
        ("pr0", "lmhmpreima", "ss st",
         f"|- ( ( {FH} /\\ {LY} e. {ST} ) -> {QY} e. {SS} )"),
        ("pr", "syl2anc", "f lc pr0"),
        ("ls0", "lspssid", "c l",
         f"|- ( ( T e. LMod /\\ Y C_ C ) -> Y C_ {LY} )"),
        ("ls", "syl2anc", "m2 y ls0"),
        ("is0", "imass2", "",
         f"|- ( Y C_ {LY} -> ( `' F \" Y ) C_ {QY} )"),
        ("is", "syl", "ls is0"),
        ("qe0", "lspssp", "ss k",
         f"|- ( ( S e. LMod /\\ {QY} e. {SS} /\\ ( `' F \" Y ) C_ {QY} ) "
         f"-> ( K ` ( `' F \" Y ) ) C_ {QY} )"),
        ("qed", "syl3anc", "m1 pr is qe0"),
    ],
)

P10 = f"( {FH} /\\ U C_ V /\\ P e. Y )"
LTU = f"( {LT} ` {FU} )"
AL = "A. m e. U ( F ` m ) e. P"
lmhmlspimass = dict(
    label="lmhmlspimass", lean="Submodule.map__span__le", module=SPAN,
    text="The image of the span of a set under a module homomorphism is "
    "contained in a subspace iff the image of every vector of the set "
    "lies in the subspace.",
    hyps=[HV, HK, ("y", "|- Y = ( LSubSp ` T )")],
    concl=f"|- ( {P10} -> ( ( F \" {KU} ) C_ P <-> {AL} ) )",
    steps=[
        eqid("c", BT),
        eqid("l", LT),
        ("f", "simp1", "", f"|- ( {P10} -> {FH} )"),
        ("u", "simp2", "", f"|- ( {P10} -> U C_ V )"),
        ("p", "simp3", "", f"|- ( {P10} -> P e. Y )"),
        ("m20", "lmhmlmod2", "", f"|- ( {FH} -> T e. LMod )"),
        ("m2", "syl", "f m20"),
        ("ff0", "lmhmf", "v c", f"|- ( {FH} -> F : V --> {BT} )"),
        ("ff", "syl", "f ff0"),
        ("e0", "lmhmlsp", "v k l",
         f"|- ( ( {FH} /\\ U C_ V ) -> ( F \" {KU} ) = {LTU} )"),
        ("e1", "syl2anc", "f u e0"),
        ("e", "sseq1d", "e1",
         f"|- ( {P10} -> ( ( F \" {KU} ) C_ P <-> {LTU} C_ P ) )"),
        ("fr", "imassrn", "", f"|- {FU} C_ ran F"),
        ("rn", "frnd", "ff"),
        ("fc", "sstrid", "fr rn"),
        ("b0", "lspssb", "c y l",
         f"|- ( ( T e. LMod /\\ P e. Y /\\ {FU} C_ {BT} ) -> "
         f"( {LTU} C_ P <-> {FU} C_ P ) )"),
        ("b", "syl3anc", "m2 p fc b0"),
        ("fun", "ffund", "ff"),
        ("dm", "fdmd", "ff"),
        ("ud", "sseqtrrd", "u dm"),
        ("a0", "funimass4", "",
         f"|- ( ( Fun F /\\ U C_ dom F ) -> ( {FU} C_ P <-> {AL} ) )"),
        ("a", "syl2anc", "fun ud a0"),
        ("qed", "3bitrd", "e b a"),
    ],
    dvlines=dvs(["m"], ["F", "P", "U", "S", "T", "V", "K", "Y"]),
)

HVW = ("v", "|- V = ( Base ` W )")
HSW = ("s", "|- S = ( LSubSp ` W )")
HNW = ("n", "|- N = ( LSpan ` W )")
HPW = ("p", "|- .(+) = ( LSSum ` W )")
P11 = "( W e. LMod /\\ U e. S /\\ T C_ V )"
lsmlsp = dict(
    label="lsmlsp", lean="Submodule.sup__span", module=SDEFS,
    text="The sum of a subspace and the span of a set is the span of their "
    "union.  Compare ~ lsmsp2 .",
    hyps=[HVW, HSW, HNW, HPW],
    concl=f"|- ( {P11} -> ( U .(+) ( N ` T ) ) = ( N ` ( U u. T ) ) )",
    steps=[
        ("w", "simp1", "", f"|- ( {P11} -> W e. LMod )"),
        ("u", "simp2", "", f"|- ( {P11} -> U e. S )"),
        ("t", "simp3", "", f"|- ( {P11} -> T C_ V )"),
        ("uv0", "lssss", "v s", "|- ( U e. S -> U C_ V )"),
        ("uv", "syl", "u uv0"),
        ("e0", "lsmsp2", "v n p",
         "|- ( ( W e. LMod /\\ U C_ V /\\ T C_ V ) -> "
         "( ( N ` U ) .(+) ( N ` T ) ) = ( N ` ( U u. T ) ) )"),
        ("e", "syl3anc", "w uv t e0"),
        ("i0", "lspid", "s n", "|- ( ( W e. LMod /\\ U e. S ) -> "
         "( N ` U ) = U )"),
        ("i", "syl2anc", "w u i0"),
        ("o", "oveq1d", "i",
         f"|- ( {P11} -> ( ( N ` U ) .(+) ( N ` T ) ) = "
         "( U .(+) ( N ` T ) ) )"),
        ("qed", "eqtr3d", "o e"),
    ],
)

lsmlsp2 = dict(
    label="lsmlsp2", lean="Submodule.span__sup", module=SDEFS,
    text="The sum of the span of a set and a subspace is the span of their "
    "union.  Compare ~ lsmlsp .",
    hyps=[HVW, HSW, HNW, HPW],
    concl=f"|- ( {P11} -> ( ( N ` T ) .(+) U ) = ( N ` ( T u. U ) ) )",
    steps=[
        ("w", "simp1", "", f"|- ( {P11} -> W e. LMod )"),
        ("u", "simp2", "", f"|- ( {P11} -> U e. S )"),
        ("t", "simp3", "", f"|- ( {P11} -> T C_ V )"),
        ("uv0", "lssss", "v s", "|- ( U e. S -> U C_ V )"),
        ("uv", "syl", "u uv0"),
        ("e0", "lsmsp2", "v n p",
         "|- ( ( W e. LMod /\\ T C_ V /\\ U C_ V ) -> "
         "( ( N ` T ) .(+) ( N ` U ) ) = ( N ` ( T u. U ) ) )"),
        ("e", "syl3anc", "w t uv e0"),
        ("i0", "lspid", "s n", "|- ( ( W e. LMod /\\ U e. S ) -> "
         "( N ` U ) = U )"),
        ("i", "syl2anc", "w u i0"),
        ("o", "oveq2d", "i",
         f"|- ( {P11} -> ( ( N ` T ) .(+) ( N ` U ) ) = "
         "( ( N ` T ) .(+) U ) )"),
        ("qed", "eqtr3d", "o e"),
    ],
)

HV2 = ("v", "|- V = ( Base ` W )")
HT2 = ("t", "|- .x. = ( .s ` W )")
HF2 = ("f", "|- F = ( Scalar ` W )")
HK2 = ("k", "|- K = ( Base ` F )")
HW2 = ("w", "|- ( ph -> W e. LVec )")
C1 = "( ph /\\ x e. V )"
C2 = "( ph /\\ ( x e. V /\\ y e. V ) )"
MR = "( x e. V |-> ( A .x. x ) )"
lvecvsf1 = dict(
    label="lvecvsf1", lean="smul__right__injective", module=FREE,
    text="Multiplication of vectors by a nonzero scalar is injective.  "
    "Function form of ~ lvecvscan .",
    hyps=[HV2, HT2, HF2, HK2, ("o", "|- .0. = ( 0g ` F )"), HW2,
          ("a", "|- ( ph -> A e. K )"), ("n", "|- ( ph -> A =/= .0. )")],
    concl=f"|- ( ph -> {MR} : V -1-1-> V )",
    steps=[
        ("m", "lveclmodd", "w"),
        ("m1", "adantr", "m", f"|- ( {C1} -> W e. LMod )"),
        ("a1", "adantr", "a", f"|- ( {C1} -> A e. K )"),
        ("x1", "simpr", "", f"|- ( {C1} -> x e. V )"),
        ("cl0", "lmodvscl", "v f t k",
         "|- ( ( W e. LMod /\\ A e. K /\\ x e. V ) -> ( A .x. x ) e. V )"),
        ("cl", "syl3anc", "m1 a1 x1 cl0"),
        ("r1", "ralrimiva", "cl",
         "|- ( ph -> A. x e. V ( A .x. x ) e. V )"),
        ("w2", "adantr", "w", f"|- ( {C2} -> W e. LVec )"),
        ("a2", "adantr", "a", f"|- ( {C2} -> A e. K )"),
        ("x2", "simprl", "", f"|- ( {C2} -> x e. V )"),
        ("y2", "simprr", "", f"|- ( {C2} -> y e. V )"),
        ("n2", "adantr", "n", f"|- ( {C2} -> A =/= .0. )"),
        ("c0", "lvecvscan", "v t f k o w2 a2 x2 y2 n2",
         f"|- ( {C2} -> ( ( A .x. x ) = ( A .x. y ) <-> x = y ) )"),
        ("c1", "biimpd", "c0"),
        ("r2", "ralrimivva", "c1",
         "|- ( ph -> A. x e. V A. y e. V ( ( A .x. x ) = ( A .x. y ) "
         "-> x = y ) )"),
        ("j", "jca", "r1 r2"),
        eqid("me", MR),
        ("ov", "oveq2", "",
         "|- ( x = y -> ( A .x. x ) = ( A .x. y ) )"),
        ("fm", "f1mpt", "me ov",
         f"|- ( {MR} : V -1-1-> V <-> ( A. x e. V ( A .x. x ) e. V /\\ "
         "A. x e. V A. y e. V ( ( A .x. x ) = ( A .x. y ) -> x = y ) ) )"),
        ("qed", "sylibr", "j fm"),
    ],
    dvlines=dvs(["x", "y"], ["A", "V", ".x.", "ph", "W", "K", "F", ".0."]),
)

C1K = "( ph /\\ x e. K )"
C2K = "( ph /\\ ( x e. K /\\ y e. K ) )"
ML = "( x e. K |-> ( x .x. X ) )"
lvecvsf1b = dict(
    label="lvecvsf1b", lean="smul__left__injective", module=FREE,
    text="Multiplication of a nonzero vector by scalars is injective.  "
    "Function form of ~ lvecvscan2 .",
    hyps=[HV2, HT2, HF2, HK2, ("o", "|- .0. = ( 0g ` W )"), HW2,
          ("xv", "|- ( ph -> X e. V )"), ("n", "|- ( ph -> X =/= .0. )")],
    concl=f"|- ( ph -> {ML} : K -1-1-> V )",
    steps=[
        ("m", "lveclmodd", "w"),
        ("m1", "adantr", "m", f"|- ( {C1K} -> W e. LMod )"),
        ("k1", "simpr", "", f"|- ( {C1K} -> x e. K )"),
        ("x1", "adantr", "xv", f"|- ( {C1K} -> X e. V )"),
        ("cl0", "lmodvscl", "v f t k",
         "|- ( ( W e. LMod /\\ x e. K /\\ X e. V ) -> ( x .x. X ) e. V )"),
        ("cl", "syl3anc", "m1 k1 x1 cl0"),
        ("r1", "ralrimiva", "cl",
         "|- ( ph -> A. x e. K ( x .x. X ) e. V )"),
        ("w2", "adantr", "w", f"|- ( {C2K} -> W e. LVec )"),
        ("a2", "simprl", "", f"|- ( {C2K} -> x e. K )"),
        ("b2", "simprr", "", f"|- ( {C2K} -> y e. K )"),
        ("x2", "adantr", "xv", f"|- ( {C2K} -> X e. V )"),
        ("n2", "adantr", "n", f"|- ( {C2K} -> X =/= .0. )"),
        ("c0", "lvecvscan2", "v t f k o w2 a2 b2 x2 n2",
         f"|- ( {C2K} -> ( ( x .x. X ) = ( y .x. X ) <-> x = y ) )"),
        ("c1", "biimpd", "c0"),
        ("r2", "ralrimivva", "c1",
         "|- ( ph -> A. x e. K A. y e. K ( ( x .x. X ) = ( y .x. X ) "
         "-> x = y ) )"),
        ("j", "jca", "r1 r2"),
        eqid("me", ML),
        ("ov", "oveq1", "",
         "|- ( x = y -> ( x .x. X ) = ( y .x. X ) )"),
        ("fm", "f1mpt", "me ov",
         f"|- ( {ML} : K -1-1-> V <-> ( A. x e. K ( x .x. X ) e. V /\\ "
         "A. x e. K A. y e. K ( ( x .x. X ) = ( y .x. X ) -> x = y ) ) )"),
        ("qed", "sylibr", "j fm"),
    ],
    dvlines=dvs(["x", "y"], ["X", "V", ".x.", "ph", "W", "K", "F", ".0."]),
)

P15 = "( W e. LMod /\\ B e. J )"
NW = "( LSpan ` W )"
lbsne0 = dict(
    label="lbsne0", lean="Module.Basis.index__nonempty", module=BBASIC,
    text="A basis of a nonzero module is not empty.",
    hyps=[HVW, ("z", "|- .0. = ( 0g ` W )"),
          ("j", "|- J = ( LBasis ` W )")],
    concl="|- ( ( W e. LMod /\\ B e. J /\\ V =/= { .0. } ) -> "
    "B =/= (/) )",
    steps=[
        eqid("n", NW),
        ("w", "simpl", "", f"|- ( {P15} -> W e. LMod )"),
        ("b", "simpr", "", f"|- ( {P15} -> B e. J )"),
        ("sp0", "lbssp", "v j n", f"|- ( B e. J -> ( {NW} ` B ) = V )"),
        ("sp", "syl", "b sp0"),
        ("l0", "lsp0", "z n",
         f"|- ( W e. LMod -> ( {NW} ` (/) ) = {{ .0. }} )"),
        ("l", "syl", "w l0"),
        ("q", "eqeq12d", "sp l"),
        ("q2", "biimpd", "q"),
        ("fe", "fveq2", "",
         f"|- ( B = (/) -> ( {NW} ` B ) = ( {NW} ` (/) ) )"),
        ("d", "syl5", "fe q2"),
        ("c", "necon3d", "d"),
        ("c2", "imp", "c"),
        ("qed", "3impa", "c2"),
    ],
)

ALL = [
    lmhmeqlsp, lmhmeqlspb, lmhmeqlsp2, lmhmeqlspb2, lbslmhmeq, lmhmeqlsm,
    lmhmlspel, lmhmlspelb, lmhmlsppreima, lmhmlspimass, lsmlsp, lsmlsp2,
    lvecvsf1, lvecvsf1b, lbsne0,
]
