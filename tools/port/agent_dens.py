"""Dense sets, written as sets whose closure is the whole space."""
AUTHOR = "opus"
CLO = "Mathlib.Topology.Closure"
NBHD = "Mathlib.Topology.Neighborhoods"
HX = ("1", "|- X = U. J")


def c(x):
    """Returns the closure of a set."""
    return f"( ( cls ` J ) ` {x} )"


def nei(x):
    """Returns the neighborhoods of a set."""
    return f"( ( nei ` J ) ` {x} )"


def thm(label, lean, text, concl, steps, module=CLO, hyps=None, dv=None):
    """Packs one theorem."""
    d = dict(
        label=label, lean=lean, module=module, text=text,
        hyps=[HX] if hyps is None else hyps, concl=f"|- {concl}",
        steps=steps,
    )
    if dv:
        d["dvlines"] = dv
    return d


DS = f"{c('S')} = X"
DT = f"{c('T')} = X"
H3 = f"( J e. Top /\\ S C_ X /\\ {DS} )"
C1 = f"( {H3} /\\ ( U e. J /\\ U =/= (/) ) )"
densinopn = thm(
    "densinopn", "Dense.inter__open__nonempty",
    "A dense set meets every nonempty open set.  Compare ~ clsinopnn0 .",
    f"( {C1} -> ( U i^i S ) =/= (/) )",
    [
        ("j", "simpl1", "", f"|- ( {C1} -> J e. Top )"),
        ("sx", "simpl2", "", f"|- ( {C1} -> S C_ X )"),
        ("d", "simpl3", "", f"|- ( {C1} -> {DS} )"),
        ("u", "simprl", "", f"|- ( {C1} -> U e. J )"),
        ("n", "simprr", "", f"|- ( {C1} -> U =/= (/) )"),
        ("ux0", "elssuni", "", "|- ( U e. J -> U C_ U. J )"),
        ("ux1", "syl", "u ux0"),
        ("ux", "sseqtrrdi", "ux1 1"),
        ("a", "ineq1d", "d", f"|- ( {C1} -> ( {c('S')} i^i U ) = "
         "( X i^i U ) )"),
        ("b0", "sseqin2", "", "|- ( U C_ X <-> ( X i^i U ) = U )"),
        ("b", "sylib", "ux b0"),
        ("e0", "eqtrd", "a b"),
        ("e1", "neeq1d", "e0", f"|- ( {C1} -> ( ( {c('S')} i^i U ) =/= "
         "(/) <-> U =/= (/) ) )"),
        ("e", "mpbird", "n e1"),
        ("f0", "clsinopnn0", "1", "|- ( ( J e. Top /\\ S C_ X /\\ U e. J ) "
         f"-> ( ( {c('S')} i^i U ) =/= (/) <-> ( S i^i U ) =/= (/) ) )"),
        ("f1", "syl3anc", "j sx u f0"),
        ("f", "mpbid", "e f1"),
        ("g0", "incom", "", "|- ( S i^i U ) = ( U i^i S )"),
        ("g", "neeq1i", "g0", "|- ( ( S i^i U ) =/= (/) <-> ( U i^i S ) "
         "=/= (/) )"),
        ("qed", "sylib", "f g"),
    ],
)

H2 = "( J e. Top /\\ S C_ X )"
R = "A. x e. J ( x =/= (/) -> ( x i^i S ) =/= (/) )"
R2 = "A. x e. J ( y e. x -> ( x i^i S ) =/= (/) )"
C2 = f"( ( {H2} /\\ {R} ) /\\ y e. X )"
densinopnb = thm(
    "densinopnb", "dense__iff__inter__open",
    "A set is dense iff it meets every nonempty open set.  Compare "
    "~ densinopn and ~ elcls .",
    f"( {H2} -> ( {DS} <-> {R} ) )",
    [
        ("a1", "densinopn", "1", f"|- ( ( {H3} /\\ ( x e. J /\\ "
         "x =/= (/) ) ) -> ( x i^i S ) =/= (/) )"),
        ("a2", "expr", "a1"),
        ("a3", "ralrimiva", "a2"),
        ("a", "3expia", "a3"),
        ("r1", "ne0i", "", "|- ( y e. x -> x =/= (/) )"),
        ("r2", "imim1i", "r1", "|- ( ( x =/= (/) -> ( x i^i S ) =/= (/) ) "
         "-> ( y e. x -> ( x i^i S ) =/= (/) ) )"),
        ("r3", "ralimi", "r2", f"|- ( {R} -> {R2} )"),
        ("c1", "simplr", "", f"|- ( {C2} -> {R} )"),
        ("c2", "syl", "c1 r3"),
        ("j", "simplll", "", f"|- ( {C2} -> J e. Top )"),
        ("sx", "simpllr", "", f"|- ( {C2} -> S C_ X )"),
        ("yx", "simpr", "", f"|- ( {C2} -> y e. X )"),
        ("e0", "elcls", "1", "|- ( ( J e. Top /\\ S C_ X /\\ y e. X ) -> "
         f"( y e. {c('S')} <-> {R2} ) )"),
        ("e1", "syl3anc", "j sx yx e0"),
        ("e", "mpbird", "c2 e1"),
        ("f1", "ex", "e"),
        ("f", "ssrdv", "f1"),
        ("g0", "clsss3", "1", f"|- ( {H2} -> {c('S')} C_ X )"),
        ("g", "adantr", "g0", f"|- ( ( {H2} /\\ {R} ) -> {c('S')} C_ X )"),
        ("h1", "eqssd", "g f"),
        ("h", "ex", "h1"),
        ("qed", "impbid", "a h"),
    ],
    dv=["$d x y J $.", "$d x y S $.", "$d x y X $."],
)

densn0 = thm(
    "densn0", "Dense.nonempty__iff",
    "A dense set is nonempty iff the space is nonempty.",
    f"( {H3} -> ( S =/= (/) <-> X =/= (/) ) )",
    [
        ("a0", "clsne0", "1", f"|- ( {H2} -> ( {c('S')} =/= (/) <-> "
         "S =/= (/) ) )"),
        ("a", "3adant3", "a0", f"|- ( {H3} -> ( {c('S')} =/= (/) <-> "
         "S =/= (/) ) )"),
        ("b0", "simp3", "", f"|- ( {H3} -> {DS} )"),
        ("b", "neeq1d", "b0", f"|- ( {H3} -> ( {c('S')} =/= (/) <-> "
         "X =/= (/) ) )"),
        ("qed", "bitr3d", "a b"),
    ],
)

H4 = "( J e. Top /\\ S C_ X /\\ T C_ S )"
C4 = f"( {H4} /\\ {DT} )"
densss = thm(
    "densss", "Dense.mono",
    "A set including a dense set is dense.  Compare ~ clsss .",
    f"( {C4} -> {DS} )",
    [
        ("a0", "clsss", "1", f"|- ( {H4} -> {c('T')} C_ {c('S')} )"),
        ("a", "adantr", "a0", f"|- ( {C4} -> {c('T')} C_ {c('S')} )"),
        ("d", "simpr", "", f"|- ( {C4} -> {DT} )"),
        ("b", "eqsstrrd", "d a"),
        ("j", "simpl1", "", f"|- ( {C4} -> J e. Top )"),
        ("sx", "simpl2", "", f"|- ( {C4} -> S C_ X )"),
        ("c0", "clsss3", "1", f"|- ( {H2} -> {c('S')} C_ X )"),
        ("c", "syl2anc", "j sx c0"),
        ("qed", "eqssd", "c b"),
    ],
)

H5 = "( J e. Top /\\ S C_ X /\\ U e. J )"
C5 = f"( {H5} /\\ {DS} )"
densopnss = thm(
    "densopnss", "Dense.open__subset__closure__inter",
    "An open set is included in the closure of its intersection with a "
    "dense set.  Compare ~ opnincls .",
    f"( {C5} -> U C_ {c('( U i^i S )')} )",
    [
        ("a0", "opnincls", "1", f"|- ( {H5} -> ( U i^i {c('S')} ) C_ "
         f"{c('( U i^i S )')} )"),
        ("a", "adantr", "a0", f"|- ( {C5} -> ( U i^i {c('S')} ) C_ "
         f"{c('( U i^i S )')} )"),
        ("d", "simpr", "", f"|- ( {C5} -> {DS} )"),
        ("b", "ineq2d", "d", f"|- ( {C5} -> ( U i^i {c('S')} ) = "
         "( U i^i X ) )"),
        ("u", "simpl3", "", f"|- ( {C5} -> U e. J )"),
        ("ux0", "elssuni", "", "|- ( U e. J -> U C_ U. J )"),
        ("ux1", "syl", "u ux0"),
        ("ux", "sseqtrrdi", "ux1 1"),
        ("c0", "sseqin2", "", "|- ( U C_ X <-> ( X i^i U ) = U )"),
        ("c1", "sylib", "ux c0"),
        ("c2", "incom", "", "|- ( U i^i X ) = ( X i^i U )"),
        ("c", "eqtrid", "c2 c1"),
        ("e", "eqtrd", "b c"),
        ("qed", "eqsstrrd", "e a"),
    ],
    module="Mathlib.Topology.Neighborhoods",
)

H6 = "( J e. Top /\\ S C_ X /\\ T C_ X )"
C6 = f"( {H6} /\\ ( S e. J /\\ {DS} /\\ {DT} ) )"
ST = c("( S i^i T )")
densinopnl = thm(
    "densinopnl", "Dense.inter__of__isOpen__left",
    "The intersection of two dense sets is dense if the first one is open.",
    f"( {C6} -> {ST} = X )",
    [
        ("j", "simpl1", "", f"|- ( {C6} -> J e. Top )"),
        ("sx", "simpl2", "", f"|- ( {C6} -> S C_ X )"),
        ("tx", "simpl3", "", f"|- ( {C6} -> T C_ X )"),
        ("so", "simpr1", "", f"|- ( {C6} -> S e. J )"),
        ("ds", "simpr2", "", f"|- ( {C6} -> {DS} )"),
        ("dt", "simpr3", "", f"|- ( {C6} -> {DT} )"),
        ("a0", "densopnss", "1", "|- ( ( ( J e. Top /\\ T C_ X /\\ S e. J ) "
         f"/\\ {DT} ) -> S C_ {c('( S i^i T )')} )"),
        ("a", "syl31anc", "j tx so dt a0"),
        ("s0", "ssinss1", "", "|- ( S C_ X -> ( S i^i T ) C_ X )"),
        ("stx", "syl", "sx s0"),
        ("k0", "clscld", "1", "|- ( ( J e. Top /\\ ( S i^i T ) C_ X ) -> "
         f"{ST} e. ( Clsd ` J ) )"),
        ("k", "syl2anc", "j stx k0"),
        ("m0", "clsss2", "1", f"|- ( ( {ST} e. ( Clsd ` J ) /\\ S C_ {ST} "
         f") -> {c('S')} C_ {ST} )"),
        ("m", "syl2anc", "k a m0"),
        ("n", "eqsstrrd", "ds m"),
        ("o0", "clsss3", "1", "|- ( ( J e. Top /\\ ( S i^i T ) C_ X ) -> "
         f"{ST} C_ X )"),
        ("o", "syl2anc", "j stx o0"),
        ("qed", "eqssd", "o n"),
    ],
    module=NBHD,
)

C7 = f"( {H6} /\\ ( T e. J /\\ {DS} /\\ {DT} ) )"
TS = c("( T i^i S )")
densinopnr = thm(
    "densinopnr", "Dense.inter__of__isOpen__right",
    "The intersection of two dense sets is dense if the second one is "
    "open.  Compare ~ densinopnl .",
    f"( {C7} -> {ST} = X )",
    [
        ("j", "simpl1", "", f"|- ( {C7} -> J e. Top )"),
        ("sx", "simpl2", "", f"|- ( {C7} -> S C_ X )"),
        ("tx", "simpl3", "", f"|- ( {C7} -> T C_ X )"),
        ("to", "simpr1", "", f"|- ( {C7} -> T e. J )"),
        ("ds", "simpr2", "", f"|- ( {C7} -> {DS} )"),
        ("dt", "simpr3", "", f"|- ( {C7} -> {DT} )"),
        ("a0", "densinopnl", "1", "|- ( ( ( J e. Top /\\ T C_ X /\\ S C_ X ) "
         f"/\\ ( T e. J /\\ {DT} /\\ {DS} ) ) -> {TS} = X )"),
        ("a", "syl33anc", "j tx sx to dt ds a0"),
        ("b0", "incom", "", "|- ( T i^i S ) = ( S i^i T )"),
        ("b", "fveq2i", "b0", f"|- {TS} = {ST}"),
        ("qed", "eqtr3id", "b a"),
    ],
    module=NBHD,
)

C8 = f"( {H3} /\\ ( P e. X /\\ N e. {nei('{ P }')} ) )"
densneiin = thm(
    "densneiin", "Dense.inter__nhds__nonempty",
    "A dense set meets every neighborhood of every point.  Compare "
    "~ neindisj .",
    f"( {C8} -> ( N i^i S ) =/= (/) )",
    [
        ("j", "simpl1", "", f"|- ( {C8} -> J e. Top )"),
        ("sx", "simpl2", "", f"|- ( {C8} -> S C_ X )"),
        ("d", "simpl3", "", f"|- ( {C8} -> {DS} )"),
        ("px", "simprl", "", f"|- ( {C8} -> P e. X )"),
        ("n", "simprr", "", f"|- ( {C8} -> N e. {nei('{ P }')} )"),
        ("pc", "eleqtrrd", "px d"),
        ("a0", "neindisj", "1", f"|- ( ( {H2} /\\ ( P e. {c('S')} /\\ "
         f"N e. {nei('{ P }')} ) ) -> ( N i^i S ) =/= (/) )"),
        ("qed", "syl22anc", "j sx pc n a0"),
    ],
    module=NBHD,
)

denscld = thm(
    "denscld", "IsClosed.dense__iff",
    "A closed set is dense iff it is the whole space.",
    f"( S e. ( Clsd ` J ) -> ( {DS} <-> S = X ) )",
    [
        ("a", "cldcls", "", f"|- ( S e. ( Clsd ` J ) -> {c('S')} = S )"),
        ("qed", "eqeq1d", "a", f"|- ( S e. ( Clsd ` J ) -> ( {DS} <-> "
         "S = X ) )"),
    ],
    hyps=[],
)

CS = c("S")
densclsb = thm(
    "densclsb", "dense__closure",
    "The closure of a set is dense iff the set is dense.  Compare ~ clsidm .",
    f"( {H2} -> ( {c(CS)} = X <-> {DS} ) )",
    [
        ("a", "clsidm", "1", f"|- ( {H2} -> {c(CS)} = {CS} )"),
        ("qed", "eqeq1d", "a", f"|- ( {H2} -> ( {c(CS)} = X <-> {DS} ) )"),
    ],
)

C9 = f"( {H3} /\\ ( P e. X /\\ {{ P }} e. J ) )"
densopnel = thm(
    "densopnel", "Dense.mem__of__isOpen__singleton",
    "A dense set contains every point whose singleton is open.",
    f"( {C9} -> P e. S )",
    [
        ("h", "simpl", "", f"|- ( {C9} -> {H3} )"),
        ("px", "simprl", "", f"|- ( {C9} -> P e. X )"),
        ("so", "simprr", "", f"|- ( {C9} -> {{ P }} e. J )"),
        ("n0", "snnzg", "", "|- ( P e. X -> { P } =/= (/) )"),
        ("n", "syl", "px n0"),
        ("a0", "densinopn", "1", f"|- ( ( {H3} /\\ ( {{ P }} e. J /\\ "
         "{ P } =/= (/) ) ) -> ( { P } i^i S ) =/= (/) )"),
        ("a", "syl12anc", "h so n a0"),
        ("b0", "incom", "", "|- ( { P } i^i S ) = ( S i^i { P } )"),
        ("b", "neeq1i", "b0", "|- ( ( { P } i^i S ) =/= (/) <-> "
         "( S i^i { P } ) =/= (/) )"),
        ("a2", "sylib", "a b"),
        ("d0", "disjsn", "", "|- ( ( S i^i { P } ) = (/) <-> -. P e. S )"),
        ("d1", "bicomi", "d0"),
        ("d", "necon1abii", "d1"),
        ("qed", "sylib", "a2 d"),
    ],
)

ALL = [
    densinopn, densinopnb, densn0, densss, densopnss, densinopnl,
    densinopnr, densneiin, denscld, densclsb, densopnel,
]
