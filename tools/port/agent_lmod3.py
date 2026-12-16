"""Conditional scalar products, unit scalars and spans in left modules."""
AUTHOR = "opus"
ACT0 = "Mathlib.Algebra.GroupWithZero.Action.Defs"
UNITS = "Mathlib.Algebra.GroupWithZero.Action.Units"
SPAN = "Mathlib.LinearAlgebra.Span.Defs"
HYPS = {
    "v": "|- V = ( Base ` W )",
    "p": "|- .+ = ( +g ` W )",
    "t": "|- .x. = ( .s ` W )",
    "f": "|- F = ( Scalar ` W )",
    "k": "|- K = ( Base ` F )",
    "z": "|- .0. = ( 0g ` W )",
    "o": "|- O = ( 0g ` F )",
    "u": "|- .1. = ( 1r ` F )",
    "e": "|- E = ( Unit ` F )",
    "n": "|- N = ( LSpan ` W )",
    "w": "|- ( ph -> W e. LMod )",
    "a": "|- ( ph -> A e. K )",
    "au": "|- ( ph -> A e. E )",
    "x": "|- ( ph -> X e. V )",
    "y": "|- ( ph -> Y e. V )",
    "uv": "|- ( ph -> U C_ V )",
}


def thm(label, lean, module, text, hyps, concl, steps, dvlines=None):
    """Packs one module theorem in deduction form."""
    d = dict(
        label=label, lean=lean, module=module, text=text,
        hyps=[(h, HYPS[h]) for h in hyps.split()],
        concl=f"|- ( ph -> {concl} )", steps=steps,
    )
    if dvlines:
        d["dvlines"] = dvlines
    return d


lmodvsif = thm(
    "lmodvsif", "smul__ite__zero", ACT0,
    "A scalar times a vector or zero, chosen by a condition, is the scalar "
    "product or zero under the same condition.  Compare ~ lmodvs0 .",
    "f t k z w a",
    "( A .x. if ( ps , X , .0. ) ) = if ( ps , ( A .x. X ) , .0. )",
    [
        ("ov0", "ovif2", "",
         "|- ( A .x. if ( ps , X , .0. ) ) = "
         "if ( ps , ( A .x. X ) , ( A .x. .0. ) )"),
        ("zi", "lmodvs0", "f t k z",
         "|- ( ( W e. LMod /\\ A e. K ) -> ( A .x. .0. ) = .0. )"),
        ("z0", "syl2anc", "w a zi"),
        ("i", "ifeq2d", "z0",
         "|- ( ph -> if ( ps , ( A .x. X ) , ( A .x. .0. ) ) = "
         "if ( ps , ( A .x. X ) , .0. ) )"),
        ("qed", "eqtrid", "ov0 i"),
    ],
)

lmodifvs = thm(
    "lmodifvs", "ite__zero__smul", ACT0,
    "A scalar or zero, chosen by a condition, times a vector is the scalar "
    "product or zero under the same condition.  Compare ~ lmod0vs .",
    "v f t o z w x",
    "( if ( ps , A , O ) .x. X ) = if ( ps , ( A .x. X ) , .0. )",
    [
        ("ov0", "ovif", "",
         "|- ( if ( ps , A , O ) .x. X ) = "
         "if ( ps , ( A .x. X ) , ( O .x. X ) )"),
        ("zi", "lmod0vs", "v f t o z",
         "|- ( ( W e. LMod /\\ X e. V ) -> ( O .x. X ) = .0. )"),
        ("z0", "syl2anc", "w x zi"),
        ("i", "ifeq2d", "z0",
         "|- ( ph -> if ( ps , ( A .x. X ) , ( O .x. X ) ) = "
         "if ( ps , ( A .x. X ) , .0. ) )"),
        ("qed", "eqtrid", "ov0 i"),
    ],
)

lmodif1vs = thm(
    "lmodif1vs", "boole__smul", ACT0,
    "The scalar one or zero, chosen by a condition, times a vector is the "
    "vector or zero under the same condition.  Compare ~ lmodifvs .",
    "v f t u o z w x",
    "( if ( ps , .1. , O ) .x. X ) = if ( ps , X , .0. )",
    [
        ("ov0", "ovif", "",
         "|- ( if ( ps , .1. , O ) .x. X ) = "
         "if ( ps , ( .1. .x. X ) , ( O .x. X ) )"),
        ("li", "lmodvs1", "v f t u",
         "|- ( ( W e. LMod /\\ X e. V ) -> ( .1. .x. X ) = X )"),
        ("l1", "syl2anc", "w x li"),
        ("zi", "lmod0vs", "v f t o z",
         "|- ( ( W e. LMod /\\ X e. V ) -> ( O .x. X ) = .0. )"),
        ("z0", "syl2anc", "w x zi"),
        ("i", "ifeq12d", "l1 z0",
         "|- ( ph -> if ( ps , ( .1. .x. X ) , ( O .x. X ) ) = "
         "if ( ps , X , .0. ) )"),
        ("qed", "eqtrid", "ov0 i"),
    ],
)

LS = "( LSubSp ` W )"
lmodvs0u = thm(
    "lmodvs0u", "IsUnit.smul__eq__zero", UNITS,
    "A unit of the scalar ring times a vector is zero iff the vector is "
    "zero.  Compare ~ lvecvs0r and ~ lssvsclbu .",
    "v t f e z w x au",
    "( ( A .x. X ) = .0. <-> X = .0. )",
    [
        ("sl", "eqid", "", f"|- {LS} = {LS}"),
        ("kb", "eqid", "", "|- ( Base ` F ) = ( Base ` F )"),
        ("s0i", "lsssn0", "z sl", f"|- ( W e. LMod -> {{ .0. }} e. {LS} )"),
        ("s0", "syl", "w s0i"),
        ("bi", "lssvsclbu", "v t f kb e sl w s0 x au",
         "|- ( ph -> ( ( A .x. X ) e. { .0. } <-> X e. { .0. } ) )"),
        ("ov", "ovex", "", "|- ( A .x. X ) e. _V"),
        ("e1", "elsn", "ov",
         "|- ( ( A .x. X ) e. { .0. } <-> ( A .x. X ) = .0. )"),
        ("e2i", "elsng", "",
         "|- ( X e. V -> ( X e. { .0. } <-> X = .0. ) )"),
        ("e2", "syl", "x e2i"),
        ("b1", "bitr3id", "e1 bi"),
        ("qed", "bitrd", "b1 e2"),
    ],
)

lmodvsn0u = thm(
    "lmodvsn0u", "smul__ne__zero__iff__ne", ACT0,
    "A unit of the scalar ring times a vector is nonzero iff the vector is "
    "nonzero.  Compare ~ lmodvs0u .",
    "v t f e z w x au",
    "( ( A .x. X ) =/= .0. <-> X =/= .0. )",
    [
        ("eq", "lmodvs0u", "v t f e z w x au"),
        ("qed", "necon3bid", "eq"),
    ],
)

SNX = "( N ` { X } )"
RAL = "E. k e. K v = ( k .x. X )"


def dvs(bound, free):
    """Returns `$d` lines keeping each bound variable apart from the rest."""
    lines = [f"$d {' '.join(bound)} $."]
    lines += [f"$d {b} {c} $." for b in bound for c in free.split()]
    return lines


DV1 = dvs("kv", "F K N U V W X .x. ph")
lspsnssral = thm(
    "lspsnssral", "Submodule.le__span__singleton__iff", SPAN,
    "A set of vectors is contained in the span of a vector iff each of its "
    "elements is a scalar multiple of that vector.  Compare ~ lspsn .",
    "f k v t n w x",
    f"( U C_ {SNX} <-> A. v e. U {RAL} )",
    [
        ("sni", "lspsn", "f k v t n",
         f"|- ( ( W e. LMod /\\ X e. V ) -> {SNX} = {{ v | {RAL} }} )"),
        ("sn", "syl2anc", "w x sni"),
        ("se", "sseq2d", "sn",
         f"|- ( ph -> ( U C_ {SNX} <-> U C_ {{ v | {RAL} }} ) )"),
        ("ab", "ssabral", "",
         f"|- ( U C_ {{ v | {RAL} }} <-> A. v e. U {RAL} )"),
        ("qed", "bitrdi", "se ab"),
    ],
    DV1,
)

lspsneqbas = thm(
    "lspsneqbas", "Submodule.span__singleton__eq__top__iff", SPAN,
    "The span of a vector is the whole module iff every vector is a scalar "
    "multiple of it.  Compare ~ lspsnssral .",
    "f k v t n w x",
    f"( {SNX} = V <-> A. v e. V {RAL} )",
    [
        ("sn", "snssd", "x", "|- ( ph -> { X } C_ V )"),
        ("ssi", "lspssv", "v n",
         f"|- ( ( W e. LMod /\\ {{ X }} C_ V ) -> {SNX} C_ V )"),
        ("ss", "syl2anc", "w sn ssi"),
        ("bt", "biantrurd", "ss",
         f"|- ( ph -> ( V C_ {SNX} <-> ( {SNX} C_ V /\\ V C_ {SNX} ) ) )"),
        ("eq", "eqss", "",
         f"|- ( {SNX} = V <-> ( {SNX} C_ V /\\ V C_ {SNX} ) )"),
        ("b1", "bitr4id", "eq bt"),
        ("b2", "lspsnssral", "f k v t n w x",
         f"|- ( ph -> ( V C_ {SNX} <-> A. v e. V {RAL} ) )"),
        ("qed", "bitrd", "b1 b2"),
    ],
    dvs("kv", "F K N V W X .x. ph"),
)

SNY = "( N ` { Y } )"
NU = "( N ` U )"
LSUM = "( LSSum ` W )"
MPT = "( k e. K |-> ( k .x. Y ) )"
EY = f"E. z e. {NU} X = ( y .+ z )"
EK = f"E. z e. {NU} X = ( ( k .x. Y ) .+ z )"
lspsnunel = thm(
    "lspsnunel", "Submodule.mem__span__insert", SPAN,
    "A vector is in the span of a set with one more vector iff it is a "
    "scalar multiple of the added vector plus an element of the span of "
    "the set.  Compare ~ lspprel .",
    "v p f k t n w y uv",
    f"( X e. ( N ` ( {{ Y }} u. U ) ) <-> E. k e. K {EK} )",
    [
        ("lsum", "eqid", "", f"|- {LSUM} = {LSUM}"),
        ("sl", "eqid", "", f"|- {LS} = {LS}"),
        ("sn", "snssd", "y", "|- ( ph -> { Y } C_ V )"),
        ("p1i", "lsmsp2", "v n lsum",
         f"|- ( ( W e. LMod /\\ {{ Y }} C_ V /\\ U C_ V ) -> "
         f"( {SNY} {LSUM} {NU} ) = ( N ` ( {{ Y }} u. U ) ) )"),
        ("p1", "syl3anc", "w sn uv p1i"),
        ("e1", "eleq2d", "p1",
         f"|- ( ph -> ( X e. ( {SNY} {LSUM} {NU} ) <-> "
         f"X e. ( N ` ( {{ Y }} u. U ) ) ) )"),
        ("c1i", "lspcl", "v sl n",
         f"|- ( ( W e. LMod /\\ {{ Y }} C_ V ) -> {SNY} e. {LS} )"),
        ("c1", "syl2anc", "w sn c1i"),
        ("g1i", "lsssubg", "sl",
         f"|- ( ( W e. LMod /\\ {SNY} e. {LS} ) -> "
         f"{SNY} e. ( SubGrp ` W ) )"),
        ("g1", "syl2anc", "w c1 g1i"),
        ("c2i", "lspcl", "v sl n",
         f"|- ( ( W e. LMod /\\ U C_ V ) -> {NU} e. {LS} )"),
        ("c2", "syl2anc", "w uv c2i"),
        ("g2i", "lsssubg", "sl",
         f"|- ( ( W e. LMod /\\ {NU} e. {LS} ) -> "
         f"{NU} e. ( SubGrp ` W ) )"),
        ("g2", "syl2anc", "w c2 g2i"),
        ("lvi", "lsmelval", "p lsum",
         f"|- ( ( {SNY} e. ( SubGrp ` W ) /\\ {NU} e. ( SubGrp ` W ) ) -> "
         f"( X e. ( {SNY} {LSUM} {NU} ) <-> E. y e. {SNY} {EY} ) )"),
        ("lv", "syl2anc", "g1 g2 lvi"),
        ("nsi", "lspsn", "f k v t n",
         f"|- ( ( W e. LMod /\\ Y e. V ) -> "
         f"{SNY} = {{ v | E. k e. K v = ( k .x. Y ) }} )"),
        ("ns", "syl2anc", "w y nsi"),
        ("mq", "eqid", "", f"|- {MPT} = {MPT}"),
        ("rn", "rnmpt", "mq",
         f"|- ran {MPT} = {{ v | E. k e. K v = ( k .x. Y ) }}"),
        ("ns2", "eqtr4di", "ns rn"),
        ("re", "rexeqdv", "ns2",
         f"|- ( ph -> ( E. y e. {SNY} {EY} <-> E. y e. ran {MPT} {EY} ) )"),
        ("o1", "oveq1", "",
         "|- ( y = ( k .x. Y ) -> ( y .+ z ) = ( ( k .x. Y ) .+ z ) )"),
        ("o2", "eqeq2d", "o1",
         "|- ( y = ( k .x. Y ) -> ( X = ( y .+ z ) <-> "
         "X = ( ( k .x. Y ) .+ z ) ) )"),
        ("o3", "rexbidv", "o2",
         f"|- ( y = ( k .x. Y ) -> ( {EY} <-> {EK} ) )"),
        ("rri", "rexrnmpt", "mq o3",
         f"|- ( A. k e. K ( k .x. Y ) e. _V -> "
         f"( E. y e. ran {MPT} {EY} <-> E. k e. K {EK} ) )"),
        ("ov", "ovex", "", "|- ( k .x. Y ) e. _V"),
        ("rg", "rgenw", "ov", "|- A. k e. K ( k .x. Y ) e. _V"),
        ("rr", "ax-mp", "rg rri"),
        ("b1", "bitrd", "lv re"),
        ("b2", "bitrdi", "b1 rr"),
        ("qed", "bitr3d", "e1 b2"),
    ],
    dvs("kvyz", "F K N U V W X Y .+ .x. ph"),
)

ALL = [
    lmodvsif, lmodifvs, lmodif1vs, lmodvs0u, lmodvsn0u, lspsnssral,
    lspsneqbas, lspsnunel,
]
