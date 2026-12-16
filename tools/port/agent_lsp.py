"""Span facts for left modules from Mathlib."""
AUTHOR = "opus"
SPAN = "Mathlib.LinearAlgebra.Span.Defs"
HYPS = {
    "v": "|- V = ( Base ` W )",
    "z": "|- .0. = ( 0g ` W )",
    "t": "|- .x. = ( .s ` W )",
    "f": "|- F = ( Scalar ` W )",
    "k": "|- K = ( Base ` F )",
    "e": "|- E = ( Unit ` F )",
    "s": "|- S = ( LSubSp ` W )",
    "n": "|- N = ( LSpan ` W )",
    "w": "|- ( ph -> W e. LMod )",
    "tv": "|- ( ph -> T C_ V )",
    "uv": "|- ( ph -> U C_ V )",
    "xv": "|- ( ph -> X C_ V )",
    "zv": "|- ( ph -> Z e. V )",
    "tu": "|- ( ph -> T C_ ( N ` U ) )",
    "ut": "|- ( ph -> U C_ ( N ` T ) )",
    "rt": "|- ( ph -> R C_ ( N ` T ) )",
    "xy": "|- ( ph -> X e. ( N ` { Y } ) )",
    "yz": "|- ( ph -> Y e. ( N ` { Z } ) )",
    "xu": "|- ( ph -> X e. ( N ` U ) )",
}
LS = "( LSubSp ` W )"
SL = ("sl", "eqid", "", f"|- {LS} = {LS}")


def hyps(names):
    """Returns the hypotheses with the given short names."""
    return [(h, HYPS[h]) for h in names.split()]


def sp(a):
    """Returns the span of a set."""
    return f"( N ` {a} )"


C1 = "( W e. LMod /\\ U e. S /\\ T C_ V )"
D1 = f"( {C1} /\\ {sp('T')} C_ U )"
E1 = f"( {C1} /\\ T C_ U )"
SPI = f"|- ( ( W e. LMod /\\ U e. S /\\ T C_ U ) -> {sp('T')} C_ U )"
lspssb = dict(
    label="lspssb", lean="Submodule.span__le", module=SPAN,
    text="The span of a set of vectors is included in a subspace iff the "
    "set is.  Biconditional form of ~ lspssp .",
    hyps=hyps("v s n"),
    concl=f"|- ( {C1} -> ( {sp('T')} C_ U <-> T C_ U ) )",
    steps=[
        ("w", "simpl1", "", f"|- ( {D1} -> W e. LMod )"),
        ("t", "simpl3", "", f"|- ( {D1} -> T C_ V )"),
        ("idi", "lspssid", "v n",
         f"|- ( ( W e. LMod /\\ T C_ V ) -> T C_ {sp('T')} )"),
        ("id", "syl2anc", "w t idi"),
        ("h", "simpr", "", f"|- ( {D1} -> {sp('T')} C_ U )"),
        ("d1", "sstrd", "id h"),
        ("w2", "simpl1", "", f"|- ( {E1} -> W e. LMod )"),
        ("u2", "simpl2", "", f"|- ( {E1} -> U e. S )"),
        ("h2", "simpr", "", f"|- ( {E1} -> T C_ U )"),
        ("spi", "lspssp", "s n", SPI),
        ("d2", "syl3anc", "w2 u2 h2 spi"),
        ("qed", "impbida", "d1 d2"),
    ],
)

C2 = f"( ( W e. LMod /\\ U e. S /\\ T C_ U ) /\\ U C_ {sp('T')} )"
lspeqss = dict(
    label="lspeqss", lean="Submodule.span__eq__of__le", module=SPAN,
    text="A subspace that contains a set of vectors and is contained in its "
    "span is that span.  Compare ~ lspid .",
    hyps=hyps("s n"),
    concl=f"|- ( {C2} -> {sp('T')} = U )",
    steps=[
        ("spi", "lspssp", "s n", SPI),
        ("a", "adantr", "spi", f"|- ( {C2} -> {sp('T')} C_ U )"),
        ("b", "simpr", "", f"|- ( {C2} -> U C_ {sp('T')} )"),
        ("qed", "eqssd", "a b"),
    ],
)


def spanss(p, a, b, ab, bv):
    """Steps proving the span of a is in the span of b from a C_ span b."""
    return [
        (p + "svi", "lspssv", "v n",
         f"|- ( ( W e. LMod /\\ {b} C_ V ) -> {sp(b)} C_ V )"),
        (p + "sv", "syl2anc", f"w {bv} {p}svi"),
        (p + "ssi", "lspss", "v n",
         f"|- ( ( W e. LMod /\\ {sp(b)} C_ V /\\ {a} C_ {sp(b)} ) -> "
         f"{sp(a)} C_ {sp(sp(b))} )"),
        (p + "ss", "syl3anc", f"w {p}sv {ab} {p}ssi"),
        (p + "imi", "lspidm", "v n",
         f"|- ( ( W e. LMod /\\ {b} C_ V ) -> {sp(sp(b))} = {sp(b)} )"),
        (p + "im", "syl2anc", f"w {bv} {p}imi"),
        (p, "sseqtrd", f"{p}ss {p}im"),
    ]


lspeqlsp = dict(
    label="lspeqlsp", lean="Submodule.span__eq__span", module=SPAN,
    text="Two sets of vectors, each included in the span of the other, have "
    "the same span.",
    hyps=hyps("v n w tv uv tu ut"),
    concl=f"|- ( ph -> {sp('T')} = {sp('U')} )",
    steps=spanss("a", "T", "U", "tu", "uv")
    + spanss("b", "U", "T", "ut", "tv")
    + [("qed", "eqssd", "a b")],
)

lspsstr = dict(
    label="lspsstr", lean="Submodule.subset__span__trans", module=SPAN,
    text="Transitivity of inclusion in spans: a set included in the span of "
    "a set included in the span of ` U ` is included in the span of ` U ` .",
    hyps=hyps("v n w uv rt tu"),
    concl=f"|- ( ph -> R C_ {sp('U')} )",
    steps=spanss("a", "T", "U", "tu", "uv")
    + [("qed", "sstrd", "rt a")],
)

SZ = sp("{ Z }")
lspsneltr = dict(
    label="lspsneltr", lean="Submodule.mem__span__singleton__trans",
    module=SPAN,
    text="A vector in the span of a vector that is in the span of ` Z ` is "
    "in the span of ` Z ` .",
    hyps=hyps("v n w zv xy yz"),
    concl=f"|- ( ph -> X e. {SZ} )",
    steps=[
        SL,
        ("cli", "lspsncl", "v sl n",
         f"|- ( ( W e. LMod /\\ Z e. V ) -> {SZ} e. {LS} )"),
        ("cl", "syl2anc", "w zv cli"),
        ("ssi", "lspsnss", "sl n",
         f"|- ( ( W e. LMod /\\ {SZ} e. {LS} /\\ Y e. {SZ} ) -> "
         f"{sp('{ Y }')} C_ {SZ} )"),
        ("ss", "syl3anc", "w cl yz ssi"),
        ("qed", "sseldd", "ss xy"),
    ],
)

UX = "( U u. { X } )"
lspunsn = dict(
    label="lspunsn", lean="Submodule.span__insert__eq__span",
    module=SPAN,
    text="Adding a vector of the span to a set of vectors does not change "
    "the span.  Compare ~ lspun0 .",
    hyps=hyps("v n w uv xu"),
    concl=f"|- ( ph -> {sp(UX)} = {sp('U')} )",
    steps=[
        SL,
        ("cli", "lspcl", "v sl n",
         f"|- ( ( W e. LMod /\\ U C_ V ) -> {sp('U')} e. {LS} )"),
        ("cl", "syl2anc", "w uv cli"),
        ("idi", "lspssid", "v n",
         f"|- ( ( W e. LMod /\\ U C_ V ) -> U C_ {sp('U')} )"),
        ("id", "syl2anc", "w uv idi"),
        ("sn", "snssd", "xu"),
        ("un", "unssd", "id sn"),
        ("spi", "lspssp", "sl n",
         f"|- ( ( W e. LMod /\\ {sp('U')} e. {LS} /\\ {UX} C_ {sp('U')} ) "
         f"-> {sp(UX)} C_ {sp('U')} )"),
        ("a", "syl3anc", "w cl un spi"),
        ("svi", "lspssv", "v n",
         f"|- ( ( W e. LMod /\\ U C_ V ) -> {sp('U')} C_ V )"),
        ("sv", "syl2anc", "w uv svi"),
        ("x", "sseldd", "sv xu"),
        ("snv", "snssd", "x"),
        ("unv", "unssd", "uv snv"),
        ("s1", "ssun1", "", f"|- U C_ {UX}"),
        ("s1d", "a1i", "s1", f"|- ( ph -> U C_ {UX} )"),
        ("ssi", "lspss", "v n",
         f"|- ( ( W e. LMod /\\ {UX} C_ V /\\ U C_ {UX} ) -> "
         f"{sp('U')} C_ {sp(UX)} )"),
        ("b", "syl3anc", "w unv s1d ssi"),
        ("qed", "eqssd", "a b"),
    ],
)

C7 = "( W e. LMod /\\ U C_ V /\\ X e. V )"
INT = "|^| { t e. S | U C_ t }"
lspelint = dict(
    label="lspelint", lean="Submodule.mem__span", module=SPAN,
    text="A vector is in the span of a set iff it is in every subspace that "
    "includes the set.  Compare ~ lspval .",
    dvlines=["$d t N $.", "$d t S $.", "$d t U $.", "$d t V $.",
             "$d t W $.", "$d t X $."],
    hyps=hyps("v s n"),
    concl=f"|- ( {C7} -> ( X e. {sp('U')} <-> "
    "A. t e. S ( U C_ t -> X e. t ) ) )",
    steps=[
        ("vi", "lspval", "v s n",
         f"|- ( ( W e. LMod /\\ U C_ V ) -> {sp('U')} = {INT} )"),
        ("v3", "3adant3", "vi", f"|- ( {C7} -> {sp('U')} = {INT} )"),
        ("el", "eleq2d", "v3",
         f"|- ( {C7} -> ( X e. {sp('U')} <-> X e. {INT} ) )"),
        ("x", "simp3", "", f"|- ( {C7} -> X e. V )"),
        ("ei", "elintrabg", "",
         f"|- ( X e. V -> ( X e. {INT} <-> "
         "A. t e. S ( U C_ t -> X e. t ) ) )"),
        ("e", "syl", "x ei"),
        ("qed", "bitrd", "el e"),
    ],
)

C8 = "( W e. LMod /\\ U C_ V )"
Z0 = "{ .0. }"
lspeq0b = dict(
    label="lspeq0b", lean="Submodule.span__eq__bot", module=SPAN,
    text="The span of a set of vectors is the zero subspace iff every "
    "vector of the set is zero.  Compare ~ lspsneq0 .",
    hyps=hyps("v z n"),
    concl=f"|- ( {C8} -> ( {sp('U')} = {Z0} <-> U C_ {Z0} ) )",
    steps=[
        SL,
        ("cl", "lspcl", "v sl n", f"|- ( {C8} -> {sp('U')} e. {LS} )"),
        ("w", "simpl", "", f"|- ( {C8} -> W e. LMod )"),
        ("lei", "lssle0", "z sl",
         f"|- ( ( W e. LMod /\\ {sp('U')} e. {LS} ) -> "
         f"( {sp('U')} C_ {Z0} <-> {sp('U')} = {Z0} ) )"),
        ("le", "syl2anc", "w cl lei"),
        ("s0i", "lsssn0", "z sl", f"|- ( W e. LMod -> {Z0} e. {LS} )"),
        ("s0", "syl", "w s0i"),
        ("u", "simpr", "", f"|- ( {C8} -> U C_ V )"),
        ("bi", "lspssb", "v sl n",
         f"|- ( ( W e. LMod /\\ {Z0} e. {LS} /\\ U C_ V ) -> "
         f"( {sp('U')} C_ {Z0} <-> U C_ {Z0} ) )"),
        ("b", "syl3anc", "w s0 u bi"),
        ("qed", "bitr3d", "le b"),
    ],
)

XD = "( X \\ { .0. } )"
lspdif0 = dict(
    label="lspdif0", lean="Submodule.span__sdiff__singleton__zero",
    module=SPAN,
    text="Removing the zero vector from a set of vectors does not change "
    "its span.  Compare ~ lspun0 .",
    hyps=hyps("v z n w xv"),
    concl=f"|- ( ph -> {sp(XD)} = {sp('X')} )",
    steps=[
        ("d", "difssd", "", f"|- ( ph -> {XD} C_ X )"),
        ("dv", "sstrd", "d xv"),
        ("e1", "lspun0", "v z n w dv"),
        ("ud", "undif1", "", f"|- ( {XD} u. {Z0} ) = ( X u. {Z0} )"),
        ("e2", "fveq2i", "ud",
         f"|- {sp(f'( {XD} u. {Z0} )')} = {sp(f'( X u. {Z0} )')}"),
        ("e3", "eqtr3id", "e2 e1"),
        ("e4", "lspun0", "v z n w xv"),
        ("qed", "eqtr3d", "e3 e4"),
    ],
)

C10 = "( W e. LMod /\\ R e. E /\\ X e. V )"
IR = "( ( invr ` F ) ` R )"
MR = "( .r ` F )"
ONE = "( 1r ` F )"
RX = "( R .x. X )"
lspsnvsu = dict(
    label="lspsnvsu", lean="Submodule.span__singleton__smul__eq",
    module=SPAN,
    text="The span of a vector multiplied by a unit of the scalar ring is "
    "the span of the vector.  Compare ~ lspsnvs and ~ lspsnvsi .",
    hyps=hyps("f k v t n e"),
    concl=f"|- ( {C10} -> {sp(f'{{ {RX} }}')} = {sp('{ X }')} )",
    steps=[
        ("i", "eqid", "", "|- ( invr ` F ) = ( invr ` F )"),
        ("r", "eqid", "", f"|- {MR} = {MR}"),
        ("one", "eqid", "", f"|- {ONE} = {ONE}"),
        ("w", "simp1", "", f"|- ( {C10} -> W e. LMod )"),
        ("re", "simp2", "", f"|- ( {C10} -> R e. E )"),
        ("x", "simp3", "", f"|- ( {C10} -> X e. V )"),
        ("fri", "lmodring", "f"),
        ("fr", "syl", "w fri"),
        ("us", "unitss", "k e"),
        ("rk", "sselid", "us re"),
        ("iei", "unitinvcl", "e i",
         f"|- ( ( F e. Ring /\\ R e. E ) -> {IR} e. E )"),
        ("ie", "syl2anc", "fr re iei"),
        ("ik", "sselid", "us ie"),
        ("ai", "lspsnvsi", "f k v t n",
         f"|- ( ( W e. LMod /\\ R e. K /\\ X e. V ) -> "
         f"{sp(f'{{ {RX} }}')} C_ {sp('{ X }')} )"),
        ("a", "syl3anc", "w rk x ai"),
        ("rx", "lmodvscld", "v f t k w rk x"),
        ("b1i", "lspsnvsi", "f k v t n",
         f"|- ( ( W e. LMod /\\ {IR} e. K /\\ {RX} e. V ) -> "
         f"{sp(f'{{ ( {IR} .x. {RX} ) }}')} C_ {sp(f'{{ {RX} }}')} )"),
        ("b1", "syl3anc", "w ik rx b1i"),
        ("asi", "lmodvsass", "v f t k r",
         f"|- ( ( W e. LMod /\\ ( {IR} e. K /\\ R e. K /\\ X e. V ) ) -> "
         f"( ( {IR} {MR} R ) .x. X ) = ( {IR} .x. {RX} ) )"),
        ("as", "syl13anc", "w ik rk x asi"),
        ("lii", "unitlinv", "e i r one",
         f"|- ( ( F e. Ring /\\ R e. E ) -> ( {IR} {MR} R ) = {ONE} )"),
        ("li", "syl2anc", "fr re lii"),
        ("o1", "oveq1d", "li",
         f"|- ( {C10} -> ( ( {IR} {MR} R ) .x. X ) = ( {ONE} .x. X ) )"),
        ("v1i", "lmodvs1", "v f t one",
         f"|- ( ( W e. LMod /\\ X e. V ) -> ( {ONE} .x. X ) = X )"),
        ("v1", "syl2anc", "w x v1i"),
        ("eq", "3eqtr3d", "o1 as v1"),
        ("sn", "sneqd", "eq"),
        ("fv", "fveq2d", "sn",
         f"|- ( {C10} -> {sp(f'{{ ( {IR} .x. {RX} ) }}')} = "
         f"{sp('{ X }')} )"),
        ("b", "eqsstrrd", "fv b1"),
        ("qed", "eqssd", "a b"),
    ],
)

ALL = [
    lspssb, lspeqss, lspeqlsp, lspsstr, lspsneltr, lspunsn, lspelint,
    lspeq0b, lspdif0, lspsnvsu,
]
