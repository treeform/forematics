"""Subspace topologies, from Mathlib.Topology.Constructions and ContinuousOn."""
AUTHOR = "opus"
CONS = "Mathlib.Topology.Constructions"
CON = "Mathlib.Topology.ContinuousOn"
HX = ("1", "|- X = U. J")


def thm(label, lean, text, ante, concl, steps, hyps=(), dv=None,
        module=CONS):
    """Packs one closed theorem."""
    t = dict(
        label=label, lean=lean, module=module, text=text, hyps=list(hyps),
        concl=f"|- ( {ante} -> {concl} )", steps=steps,
    )
    if dv:
        t["dvlines"] = dv
    return t


H1 = "( J e. ( TopOn ` X ) /\\ A C_ X )"
IA = "( _I |` A )"
IX = "( _I |` X )"
restidcn = thm(
    "restidcn", "continuous__subtypeVal",
    "The inclusion of a subspace into the whole space is continuous.  "
    "Compare ~ idcn and ~ cnrest .",
    H1, f"{IA} e. ( ( J |`t A ) Cn J )",
    [
        ("j", "simpl", "", f"|- ( {H1} -> J e. ( TopOn ` X ) )"),
        ("a", "simpr", "", f"|- ( {H1} -> A C_ X )"),
        ("i", "idcn", "", f"|- ( J e. ( TopOn ` X ) -> {IX} e. "
         "( J Cn J ) )"),
        ("i1", "syl", "j i"),
        ("u", "toponuni", "", "|- ( J e. ( TopOn ` X ) -> X = U. J )"),
        ("u1", "syl", "j u"),
        ("au", "sseqtrd", "a u1"),
        ("e", "eqid", "", "|- U. J = U. J"),
        ("c", "cnrest", "e", f"|- ( ( {IX} e. ( J Cn J ) /\\ A C_ U. J ) "
         f"-> ( {IX} |` A ) e. ( ( J |`t A ) Cn J ) )"),
        ("c1", "syl2anc", "i1 au c"),
        ("r", "resabs1", "", f"|- ( A C_ X -> ( {IX} |` A ) = {IA} )"),
        ("r1", "syl", "a r"),
        ("qed", "eqeltrrd", "r1 c1"),
    ],
)

H2 = "( J e. Top /\\ A e. J )"
AB = "( A i^i B )"
restopninb = thm(
    "restopninb", "IsOpen.inter__preimage__val__iff",
    "In an open subspace, the trace of a set is open in the subspace iff "
    "it is open in the whole space.  Compare ~ restopn2 .",
    H2, f"( {AB} e. ( J |`t A ) <-> {AB} e. J )",
    [
        ("a", "restopn2", "", f"|- ( {H2} -> ( {AB} e. ( J |`t A ) <-> "
         f"( {AB} e. J /\\ {AB} C_ A ) ) )"),
        ("s", "inss1", "", f"|- {AB} C_ A"),
        ("b", "biantru", "s", f"|- ( {AB} e. J <-> ( {AB} e. J /\\ "
         f"{AB} C_ A ) )"),
        ("qed", "bitr4di", "a b"),
    ],
)

H3 = "A e. ( Clsd ` J )"
H3B = f"( {H3} /\\ {AB} e. ( Clsd ` J ) )"
restcldinb = thm(
    "restcldinb", "IsClosed.inter__preimage__val__iff",
    "In a closed subspace, the trace of a set is closed in the subspace iff "
    "it is closed in the whole space.  Compare ~ restcldi and ~ restcldr .",
    H3, f"( {AB} e. ( Clsd ` ( J |`t A ) ) <-> {AB} e. ( Clsd ` J ) )",
    [
        ("f", "restcldr", "", f"|- ( ( {H3} /\\ {AB} e. ( Clsd ` ( J |`t A "
         f") ) ) -> {AB} e. ( Clsd ` J ) )"),
        ("f1", "ex", "f"),
        ("x", "cldss", "1", f"|- ( {H3} -> A C_ X )"),
        ("b1", "adantr", "x", f"|- ( {H3B} -> A C_ X )"),
        ("b2", "simpr", "", f"|- ( {H3B} -> {AB} e. ( Clsd ` J ) )"),
        ("s", "inss1", "", f"|- {AB} C_ A"),
        ("b3", "a1i", "s", f"|- ( {H3B} -> {AB} C_ A )"),
        ("g", "restcldi", "1", f"|- ( ( A C_ X /\\ {AB} e. ( Clsd ` J ) /\\ "
         f"{AB} C_ A ) -> {AB} e. ( Clsd ` ( J |`t A ) ) )"),
        ("b4", "syl3anc", "b1 b2 b3 g"),
        ("b5", "ex", "b4"),
        ("qed", "impbid", "f1 b5"),
    ],
    hyps=[HX],
)

H4 = "( S C_ X /\\ A e. ( Clsd ` J ) )"
AS = "( A i^i S )"
EX = f"E. x e. ( Clsd ` J ) {AS} = ( x i^i S )"
restcldin = thm(
    "restcldin", "IsClosed.preimage__val",
    "The trace of a closed set on a subspace is closed in the subspace.  "
    "Compare ~ elrestr and ~ restcldi .",
    H4, f"{AS} e. ( Clsd ` ( J |`t S ) )",
    [
        ("c", "simpr", "", f"|- ( {H4} -> A e. ( Clsd ` J ) )"),
        ("s", "simpl", "", f"|- ( {H4} -> S C_ X )"),
        ("j0", "cldrcl", "", "|- ( A e. ( Clsd ` J ) -> J e. Top )"),
        ("j", "syl", "c j0"),
        ("r", "restcld", "1", f"|- ( ( J e. Top /\\ S C_ X ) -> ( {AS} e. "
         f"( Clsd ` ( J |`t S ) ) <-> {EX} ) )"),
        ("r1", "syl2anc", "j s r"),
        ("e", "eqid", "", f"|- {AS} = {AS}"),
        ("q1", "ineq1", "", f"|- ( x = A -> ( x i^i S ) = {AS} )"),
        ("q2", "eqeq2d", "q1", f"|- ( x = A -> ( {AS} = ( x i^i S ) <-> "
         f"{AS} = {AS} ) )"),
        ("rs", "rspcev", "q2", f"|- ( ( A e. ( Clsd ` J ) /\\ {AS} = {AS} ) "
         f"-> {EX} )"),
        ("ex", "sylancl", "c e rs"),
        ("qed", "mpbird", "ex r1"),
    ],
    hyps=[HX], dv=["$d x A $.", "$d x J $.", "$d x S $.", "$d x X $."],
)

H5 = "( J e. Top /\\ S C_ X )"
K = "( J |`t S )"
C = f"( ( cls ` J ) ` {AS} )"
CS = f"( {C} i^i S )"
restcldcls = thm(
    "restcldcls", "isClosed__preimage__val",
    "The trace of a set on a subspace is closed in the subspace iff the "
    "points of the subspace in the closure of the trace lie in the set.  "
    "Compare ~ restcld and ~ restcls .",
    H5, f"( {AS} e. ( Clsd ` {K} ) <-> ( S i^i {C} ) C_ A )",
    [
        ("j", "simpl", "", f"|- ( {H5} -> J e. Top )"),
        ("s", "simpr", "", f"|- ( {H5} -> S C_ X )"),
        ("ui", "uniexg", "", "|- ( J e. Top -> U. J e. _V )"),
        ("u", "syl", "j ui"),
        ("xv", "eqeltrid", "1 u"),
        ("sv", "ssexd", "xv s"),
        ("kt", "resttop", "", f"|- ( ( J e. Top /\\ S e. _V ) -> {K} "
         "e. Top )"),
        ("kt1", "syl2anc", "j sv kt"),
        ("su", "restuni", "1", f"|- ( {H5} -> S = U. {K} )"),
        ("bs", "inss2", "", f"|- {AS} C_ S"),
        ("bk", "sseqtrid", "bs su"),
        ("e2", "eqid", "", f"|- U. {K} = U. {K}"),
        ("c4", "iscld4", "e2", f"|- ( ( {K} e. Top /\\ {AS} C_ U. {K} ) -> "
         f"( {AS} e. ( Clsd ` {K} ) <-> ( ( cls ` {K} ) ` {AS} ) C_ {AS} ) )"),
        ("c5", "syl2anc", "kt1 bk c4"),
        ("e3", "eqid", "", f"|- {K} = {K}"),
        ("rc", "restcls", "1 e3", f"|- ( ( J e. Top /\\ S C_ X /\\ {AS} C_ S "
         f") -> ( ( cls ` {K} ) ` {AS} ) = {CS} )"),
        ("bs2", "a1i", "bs", f"|- ( {H5} -> {AS} C_ S )"),
        ("rc1", "syl3anc", "j s bs2 rc"),
        ("c6", "sseq1d", "rc1", f"|- ( {H5} -> ( ( ( cls ` {K} ) ` {AS} ) "
         f"C_ {AS} <-> {CS} C_ {AS} ) )"),
        ("t1", "ssin", "", f"|- ( ( {CS} C_ A /\\ {CS} C_ S ) <-> {CS} C_ "
         f"{AS} )"),
        ("t2", "inss2", "", f"|- {CS} C_ S"),
        ("t3", "biantru", "t2", f"|- ( {CS} C_ A <-> ( {CS} C_ A /\\ "
         f"{CS} C_ S ) )"),
        ("t4", "bitr2i", "t3 t1"),
        ("t5", "incom", "", f"|- {CS} = ( S i^i {C} )"),
        ("t6", "sseq1i", "t5", f"|- ( {CS} C_ A <-> ( S i^i {C} ) C_ A )"),
        ("t7", "bitri", "t4 t6"),
        ("c7", "bitrdi", "c6 t7"),
        ("qed", "bitrd", "c5 c7"),
    ],
    hyps=[HX],
)

H6 = "( ( J e. Top /\\ Y C_ X /\\ S C_ Y ) /\\ A e. Y )"
CJ = "( ( cls ` J ) ` S )"
restclsel = thm(
    "restclsel", "closure__subtype",
    "A point of a subspace is in the closure of a subset of the subspace "
    "iff it is in its closure in the whole space.  Compare ~ restcls .",
    H6, f"( A e. ( ( cls ` K ) ` S ) <-> A e. {CJ} )",
    [
        ("r", "restcls", "1 2", "|- ( ( J e. Top /\\ Y C_ X /\\ S C_ Y ) -> "
         f"( ( cls ` K ) ` S ) = ( {CJ} i^i Y ) )"),
        ("r1", "adantr", "r", f"|- ( {H6} -> ( ( cls ` K ) ` S ) = "
         f"( {CJ} i^i Y ) )"),
        ("e", "eleq2d", "r1", f"|- ( {H6} -> ( A e. ( ( cls ` K ) ` S ) <-> "
         f"A e. ( {CJ} i^i Y ) ) )"),
        ("el", "elin", "", f"|- ( A e. ( {CJ} i^i Y ) <-> ( A e. {CJ} /\\ "
         "A e. Y ) )"),
        ("e2", "bitrdi", "e el"),
        ("y", "simpr", "", f"|- ( {H6} -> A e. Y )"),
        ("b", "biantrud", "y", f"|- ( {H6} -> ( A e. {CJ} <-> ( A e. {CJ} "
         "/\\ A e. Y ) ) )"),
        ("qed", "bitr4d", "e2 b"),
    ],
    hyps=[HX, ("2", "|- K = ( J |`t Y )")],
)

FA = "( F |` A )"
CA = f"{FA} e. ( ( J |`t A ) Cn K )"
H7 = f"( ( J e. ( TopOn ` X ) /\\ A C_ X /\\ B C_ A ) /\\ {CA} )"
JA = "( J |`t A )"
cnrestres = thm(
    "cnrestres", "ContinuousOn.mono",
    "If the restriction of a function to a subspace is continuous, so is "
    "its restriction to a smaller subspace.  Compare ~ cnrest .",
    H7, "( F |` B ) e. ( ( J |`t B ) Cn K )",
    [
        ("j", "simpl1", "", f"|- ( {H7} -> J e. ( TopOn ` X ) )"),
        ("a", "simpl2", "", f"|- ( {H7} -> A C_ X )"),
        ("b", "simpl3", "", f"|- ( {H7} -> B C_ A )"),
        ("f", "simpr", "", f"|- ( {H7} -> {CA} )"),
        ("t", "resttopon", "", f"|- ( ( J e. ( TopOn ` X ) /\\ A C_ X ) -> "
         f"{JA} e. ( TopOn ` A ) )"),
        ("t1", "syl2anc", "j a t"),
        ("u", "toponuni", "", f"|- ( {JA} e. ( TopOn ` A ) -> A = "
         f"U. {JA} )"),
        ("u1", "syl", "t1 u"),
        ("bu", "sseqtrd", "b u1"),
        ("e", "eqid", "", f"|- U. {JA} = U. {JA}"),
        ("c", "cnrest", "e", f"|- ( ( {CA} /\\ B C_ U. {JA} ) -> ( {FA} |` "
         f"B ) e. ( ( {JA} |`t B ) Cn K ) )"),
        ("c1", "syl2anc", "f bu c"),
        ("r", "resabs1", "", f"|- ( B C_ A -> ( {FA} |` B ) = "
         "( F |` B ) )"),
        ("r1", "syl", "b r"),
        ("xm", "toponmax", "", "|- ( J e. ( TopOn ` X ) -> X e. J )"),
        ("xm1", "syl", "j xm"),
        ("av", "ssexd", "xm1 a"),
        ("ra", "restabs", "", f"|- ( ( J e. ( TopOn ` X ) /\\ B C_ A /\\ "
         f"A e. _V ) -> ( {JA} |`t B ) = ( J |`t B ) )"),
        ("ra1", "syl3anc", "j b av ra"),
        ("o", "oveq1d", "ra1", f"|- ( {H7} -> ( ( {JA} |`t B ) Cn K ) = "
         "( ( J |`t B ) Cn K ) )"),
        ("c2", "eleqtrd", "c1 o"),
        ("qed", "eqeltrrd", "r1 c2"),
    ],
    module=CON,
)

PB = "( A i^i ( `' F \" B ) )"
H8 = f"( ( J e. Top /\\ {CA} ) /\\ ( A e. J /\\ B e. K ) )"
cnrestopn = thm(
    "cnrestopn", "ContinuousOn.isOpen__inter__preimage",
    "If the restriction of a function to an open set is continuous, the "
    "part of that set mapped into an open set is open.  Compare ~ cnima .",
    H8, f"{PB} e. J",
    [
        ("j", "simpll", "", f"|- ( {H8} -> J e. Top )"),
        ("f", "simplr", "", f"|- ( {H8} -> {CA} )"),
        ("a", "simprl", "", f"|- ( {H8} -> A e. J )"),
        ("b", "simprr", "", f"|- ( {H8} -> B e. K )"),
        ("i", "cnima", "", f"|- ( ( {CA} /\\ B e. K ) -> ( `' {FA} \" B ) "
         f"e. {JA} )"),
        ("i1", "syl2anc", "f b i"),
        ("cv", "cnvresima", "", f"|- ( `' {FA} \" B ) = ( ( `' F \" B ) "
         "i^i A )"),
        ("ic", "incom", "", f"|- ( ( `' F \" B ) i^i A ) = {PB}"),
        ("c2", "eqtri", "cv ic"),
        ("i3", "eqeltrrid", "c2 i1"),
        ("o", "restopn2", "", f"|- ( ( J e. Top /\\ A e. J ) -> ( {PB} e. "
         f"{JA} <-> ( {PB} e. J /\\ {PB} C_ A ) ) )"),
        ("o1", "syl2anc", "j a o"),
        ("o2", "mpbid", "i3 o1"),
        ("qed", "simpld", "o2"),
    ],
    module=CON,
)

H9 = f"( {CA} /\\ A e. ( Clsd ` J ) /\\ B e. ( Clsd ` K ) )"
cnrestcld = thm(
    "cnrestcld", "ContinuousOn.preimage__isClosed__of__isClosed",
    "If the restriction of a function to a closed set is continuous, the "
    "part of that set mapped into a closed set is closed.  Compare "
    "~ cnclima .",
    H9, f"{PB} e. ( Clsd ` J )",
    [
        ("f", "simp1", "", f"|- ( {H9} -> {CA} )"),
        ("a", "simp2", "", f"|- ( {H9} -> A e. ( Clsd ` J ) )"),
        ("b", "simp3", "", f"|- ( {H9} -> B e. ( Clsd ` K ) )"),
        ("i", "cnclima", "", f"|- ( ( {CA} /\\ B e. ( Clsd ` K ) ) -> "
         f"( `' {FA} \" B ) e. ( Clsd ` {JA} ) )"),
        ("i1", "syl2anc", "f b i"),
        ("cv", "cnvresima", "", f"|- ( `' {FA} \" B ) = ( ( `' F \" B ) "
         "i^i A )"),
        ("ic", "incom", "", f"|- ( ( `' F \" B ) i^i A ) = {PB}"),
        ("c2", "eqtri", "cv ic"),
        ("i3", "eqeltrrid", "c2 i1"),
        ("r", "restcldr", "", f"|- ( ( A e. ( Clsd ` J ) /\\ {PB} e. "
         f"( Clsd ` {JA} ) ) -> {PB} e. ( Clsd ` J ) )"),
        ("qed", "syl2anc", "a i3 r"),
    ],
    module=CON,
)

ALL = [
    restidcn, restopninb, restcldinb, restcldin, restcldcls, restclsel,
    cnrestres, cnrestopn, cnrestcld,
]
