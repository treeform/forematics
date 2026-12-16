"""Binary product topologies, from Mathlib's Constructions.SumProd."""
AUTHOR = "opus"
SP = "Mathlib.Topology.Constructions.SumProd"
HX = ("1", "|- X = U. R")
HY = ("2", "|- Y = U. S")
T = "( R tX S )"
W = f"U. {T}"
Z = "( X X. Y )"
RS = "( R e. Top /\\ S e. Top )"
AB = "( A C_ X /\\ B C_ Y )"


def it(x):
    """Returns the interior of a set in the product."""
    return f"( ( int ` {T} ) ` {x} )"


def ct(x):
    """Returns the closure of a set in the product."""
    return f"( ( cls ` {T} ) ` {x} )"


def ir(x):
    """Returns the interior of a set in the first factor."""
    return f"( ( int ` R ) ` {x} )"


def cr(x):
    """Returns the closure of a set in the first factor."""
    return f"( ( cls ` R ) ` {x} )"


def is_(x):
    """Returns the interior of a set in the second factor."""
    return f"( ( int ` S ) ` {x} )"


def cs(x):
    """Returns the closure of a set in the second factor."""
    return f"( ( cls ` S ) ` {x} )"


def thm(label, lean, text, concl, steps, hyps=None, dv=None):
    """Packs one theorem."""
    d = dict(
        label=label, lean=lean, module=SP, text=text,
        hyps=[HX, HY] if hyps is None else hyps, concl=f"|- {concl}",
        steps=steps,
    )
    if dv:
        d["dvlines"] = dv
    return d


PH = f"( {RS} /\\ {AB} )"
AY = "( A X. Y )"
XB = "( X X. B )"
XA = "( X \\ A )"
YB = "( Y \\ B )"
TON = "( R e. ( TopOn ` X ) /\\ S e. ( TopOn ` Y ) )"
txntr = thm(
    "txntr", "interior__prod__eq",
    "The interior of a product of sets is the product of their "
    "interiors.  Compare ~ txcls .",
    f"( {PH} -> {it('( A X. B )')} = ( {ir('A')} X. {is_('B')} ) )",
    [
        ("rs", "simpl", "", f"|- ( {PH} -> {RS} )"),
        ("r", "simpll", "", f"|- ( {PH} -> R e. Top )"),
        ("s", "simplr", "", f"|- ( {PH} -> S e. Top )"),
        ("ax", "simprl", "", f"|- ( {PH} -> A C_ X )"),
        ("bx", "simprr", "", f"|- ( {PH} -> B C_ Y )"),
        ("t0", "txtop", "", f"|- ( {RS} -> {T} e. Top )"),
        ("t", "syl", "rs t0"),
        ("zw0", "txuni", "1 2", f"|- ( {RS} -> {Z} = {W} )"),
        ("zw", "syl", "rs zw0"),
        ("ro0", "toptopon", "1", "|- ( R e. Top <-> R e. ( TopOn ` X ) )"),
        ("ro", "sylib", "r ro0"),
        ("so0", "toptopon", "2", "|- ( S e. Top <-> S e. ( TopOn ` Y ) )"),
        ("so", "sylib", "s so0"),
        ("ew", "eqid", "", f"|- {W} = {W}"),
        # The interior of A X. Y.
        ("p1a", "xpss1", "", f"|- ( A C_ X -> {AY} C_ {Z} )"),
        ("p1b", "syl", "ax p1a"),
        ("p1c", "sseqtrd", "p1b zw"),
        ("p1d", "ntrval2", "ew", f"|- ( ( {T} e. Top /\\ {AY} C_ {W} ) -> "
         f"{it(AY)} = ( {W} \\ {ct(f'( {W} \\ {AY} )')} ) )"),
        ("p1e", "syl2anc", "t p1c p1d"),
        ("p1f", "difeq1d", "zw", f"|- ( {PH} -> ( {Z} \\ {AY} ) = "
         f"( {W} \\ {AY} ) )"),
        ("p1g", "fveq2d", "p1f", f"|- ( {PH} -> {ct(f'( {Z} \\ {AY} )')} = "
         f"{ct(f'( {W} \\ {AY} )')} )"),
        ("p1h", "difeq12d", "zw p1g"),
        ("p1i", "eqtr4d", "p1e p1h"),
        ("p1j", "difxp1", "", f"|- ( {XA} X. Y ) = ( {Z} \\ {AY} )"),
        ("p1k", "fveq2i", "p1j", f"|- {ct(f'( {XA} X. Y )')} = "
         f"{ct(f'( {Z} \\ {AY} )')}"),
        ("p1l", "txcls", "", f"|- ( ( {TON} /\\ ( {XA} C_ X /\\ Y C_ Y ) ) "
         f"-> {ct(f'( {XA} X. Y )')} = ( {cr(XA)} X. {cs('Y')} ) )"),
        ("p1m0", "difss", "", f"|- {XA} C_ X"),
        ("p1m1", "a1i", "p1m0", f"|- ( {PH} -> {XA} C_ X )"),
        ("p1m2", "ssid", "", "|- Y C_ Y"),
        ("p1m3", "a1i", "p1m2", f"|- ( {PH} -> Y C_ Y )"),
        ("p1m", "syl22anc", "ro so p1m1 p1m3 p1l"),
        ("p1n0", "clstop", "2", f"|- ( S e. Top -> {cs('Y')} = Y )"),
        ("p1n1", "syl", "s p1n0"),
        ("p1n", "xpeq2d", "p1n1", f"|- ( {PH} -> ( {cr(XA)} X. {cs('Y')} ) "
         f"= ( {cr(XA)} X. Y ) )"),
        ("p1o", "eqtrd", "p1m p1n"),
        ("p1p", "eqtr3id", "p1k p1o"),
        ("p1q", "difeq2d", "p1p", f"|- ( {PH} -> ( {Z} \\ "
         f"{ct(f'( {Z} \\ {AY} )')} ) = ( {Z} \\ ( {cr(XA)} X. Y ) ) )"),
        ("p1r", "difxp1", "", f"|- ( ( X \\ {cr(XA)} ) X. Y ) = "
         f"( {Z} \\ ( {cr(XA)} X. Y ) )"),
        ("p1s", "eqtr4di", "p1q p1r"),
        ("p1t", "ntrval2", "1", f"|- ( ( R e. Top /\\ A C_ X ) -> "
         f"{ir('A')} = ( X \\ {cr(XA)} ) )"),
        ("p1u", "syl2anc", "r ax p1t"),
        ("p1v", "xpeq1d", "p1u", f"|- ( {PH} -> ( {ir('A')} X. Y ) = "
         f"( ( X \\ {cr(XA)} ) X. Y ) )"),
        ("p1w", "eqtrd", "p1i p1s"),
        ("p1", "eqtr4d", "p1w p1v"),
        # The interior of X X. B.
        ("p2a", "xpss2", "", f"|- ( B C_ Y -> {XB} C_ {Z} )"),
        ("p2b", "syl", "bx p2a"),
        ("p2c", "sseqtrd", "p2b zw"),
        ("p2d", "ntrval2", "ew", f"|- ( ( {T} e. Top /\\ {XB} C_ {W} ) -> "
         f"{it(XB)} = ( {W} \\ {ct(f'( {W} \\ {XB} )')} ) )"),
        ("p2e", "syl2anc", "t p2c p2d"),
        ("p2f", "difeq1d", "zw", f"|- ( {PH} -> ( {Z} \\ {XB} ) = "
         f"( {W} \\ {XB} ) )"),
        ("p2g", "fveq2d", "p2f", f"|- ( {PH} -> {ct(f'( {Z} \\ {XB} )')} = "
         f"{ct(f'( {W} \\ {XB} )')} )"),
        ("p2h", "difeq12d", "zw p2g"),
        ("p2i", "eqtr4d", "p2e p2h"),
        ("p2j", "difxp2", "", f"|- ( X X. {YB} ) = ( {Z} \\ {XB} )"),
        ("p2k", "fveq2i", "p2j", f"|- {ct(f'( X X. {YB} )')} = "
         f"{ct(f'( {Z} \\ {XB} )')}"),
        ("p2l", "txcls", "", f"|- ( ( {TON} /\\ ( X C_ X /\\ {YB} C_ Y ) ) "
         f"-> {ct(f'( X X. {YB} )')} = ( {cr('X')} X. {cs(YB)} ) )"),
        ("p2m0", "ssid", "", "|- X C_ X"),
        ("p2m1", "a1i", "p2m0", f"|- ( {PH} -> X C_ X )"),
        ("p2m2", "difss", "", f"|- {YB} C_ Y"),
        ("p2m3", "a1i", "p2m2", f"|- ( {PH} -> {YB} C_ Y )"),
        ("p2m", "syl22anc", "ro so p2m1 p2m3 p2l"),
        ("p2n0", "clstop", "1", f"|- ( R e. Top -> {cr('X')} = X )"),
        ("p2n1", "syl", "r p2n0"),
        ("p2n", "xpeq1d", "p2n1", f"|- ( {PH} -> ( {cr('X')} X. {cs(YB)} ) "
         f"= ( X X. {cs(YB)} ) )"),
        ("p2o", "eqtrd", "p2m p2n"),
        ("p2p", "eqtr3id", "p2k p2o"),
        ("p2q", "difeq2d", "p2p", f"|- ( {PH} -> ( {Z} \\ "
         f"{ct(f'( {Z} \\ {XB} )')} ) = ( {Z} \\ ( X X. {cs(YB)} ) ) )"),
        ("p2r", "difxp2", "", f"|- ( X X. ( Y \\ {cs(YB)} ) ) = "
         f"( {Z} \\ ( X X. {cs(YB)} ) )"),
        ("p2s", "eqtr4di", "p2q p2r"),
        ("p2t", "ntrval2", "2", f"|- ( ( S e. Top /\\ B C_ Y ) -> "
         f"{is_('B')} = ( Y \\ {cs(YB)} ) )"),
        ("p2u", "syl2anc", "s bx p2t"),
        ("p2v", "xpeq2d", "p2u", f"|- ( {PH} -> ( X X. {is_('B')} ) = "
         f"( X X. ( Y \\ {cs(YB)} ) ) )"),
        ("p2w", "eqtrd", "p2i p2s"),
        ("p2", "eqtr4d", "p2w p2v"),
        # Put the two halves together.
        ("q1", "inxp", "", f"|- ( {AY} i^i {XB} ) = ( ( A i^i X ) X. "
         "( Y i^i B ) )"),
        ("q2a", "sseqin2", "", "|- ( A C_ X <-> ( X i^i A ) = A )"),
        ("q2b", "sylib", "ax q2a"),
        ("q2c", "incom", "", "|- ( A i^i X ) = ( X i^i A )"),
        ("q2", "eqtrid", "q2c q2b"),
        ("q3a", "sseqin2", "", "|- ( B C_ Y <-> ( Y i^i B ) = B )"),
        ("q3", "sylib", "bx q3a"),
        ("q4", "xpeq12d", "q2 q3"),
        ("q5", "eqtrid", "q1 q4"),
        ("q6", "fveq2d", "q5", f"|- ( {PH} -> {it(f'( {AY} i^i {XB} )')} "
         f"= {it('( A X. B )')} )"),
        ("q7", "ntrin", "ew", f"|- ( ( {T} e. Top /\\ {AY} C_ {W} /\\ "
         f"{XB} C_ {W} ) -> {it(f'( {AY} i^i {XB} )')} = ( {it(AY)} i^i "
         f"{it(XB)} ) )"),
        ("q8", "syl3anc", "t p1c p2c q7"),
        ("q9", "ineq12d", "p1 p2"),
        ("q10", "inxp", "", f"|- ( ( {ir('A')} X. Y ) i^i ( X X. "
         f"{is_('B')} ) ) = ( ( {ir('A')} i^i X ) X. ( Y i^i {is_('B')} ) )"),
        ("q11a", "ntrss3", "1", f"|- ( ( R e. Top /\\ A C_ X ) -> "
         f"{ir('A')} C_ X )"),
        ("q11b", "syl2anc", "r ax q11a"),
        ("q11c", "sseqin2", "", f"|- ( {ir('A')} C_ X <-> ( X i^i "
         f"{ir('A')} ) = {ir('A')} )"),
        ("q11d", "sylib", "q11b q11c"),
        ("q11e", "incom", "", f"|- ( {ir('A')} i^i X ) = ( X i^i "
         f"{ir('A')} )"),
        ("q11", "eqtrid", "q11e q11d"),
        ("q12a", "ntrss3", "2", f"|- ( ( S e. Top /\\ B C_ Y ) -> "
         f"{is_('B')} C_ Y )"),
        ("q12b", "syl2anc", "s bx q12a"),
        ("q12c", "sseqin2", "", f"|- ( {is_('B')} C_ Y <-> ( Y i^i "
         f"{is_('B')} ) = {is_('B')} )"),
        ("q12", "sylib", "q12b q12c"),
        ("q13", "xpeq12d", "q11 q12"),
        ("q14", "eqtrid", "q10 q13"),
        ("z1", "eqtr3d", "q6 q8"),
        ("z2", "eqtrd", "z1 q9"),
        ("qed", "eqtrd", "z2 q14"),
    ],
)

PQ = "<. P , Q >."
PH2 = f"( {RS} /\\ {AB} /\\ ( P e. X /\\ Q e. Y ) )"
NT = f"( ( nei ` {T} ) ` {{ {PQ} }} )"
txneib = thm(
    "txneib", "prod__mem__nhds__iff",
    "A product of sets is a neighborhood of a pair iff each factor is a "
    "neighborhood of the corresponding coordinate.  Compare ~ neitx .",
    f"( {PH2} -> ( ( A X. B ) e. {NT} <-> ( A e. ( ( nei ` R ) ` {{ P }} ) "
    "/\\ B e. ( ( nei ` S ) ` { Q } ) ) ) )",
    [
        ("rs", "simp1", "", f"|- ( {PH2} -> {RS} )"),
        ("r", "simp1l", "", f"|- ( {PH2} -> R e. Top )"),
        ("s", "simp1r", "", f"|- ( {PH2} -> S e. Top )"),
        ("ab", "simp2", "", f"|- ( {PH2} -> {AB} )"),
        ("ax", "simp2l", "", f"|- ( {PH2} -> A C_ X )"),
        ("bx", "simp2r", "", f"|- ( {PH2} -> B C_ Y )"),
        ("px", "simp3l", "", f"|- ( {PH2} -> P e. X )"),
        ("qy", "simp3r", "", f"|- ( {PH2} -> Q e. Y )"),
        ("t0", "txtop", "", f"|- ( {RS} -> {T} e. Top )"),
        ("t", "syl", "rs t0"),
        ("zw0", "txuni", "1 2", f"|- ( {RS} -> {Z} = {W} )"),
        ("zw", "syl", "rs zw0"),
        ("ew", "eqid", "", f"|- {W} = {W}"),
        ("abz0", "xpss12", "", f"|- ( {AB} -> ( A X. B ) C_ {Z} )"),
        ("abz", "syl", "ab abz0"),
        ("abw", "sseqtrd", "abz zw"),
        ("pqz", "opelxpd", "px qy"),
        ("pqw", "eleqtrd", "pqz zw"),
        ("n0", "ntrelnei", "ew", f"|- ( ( {T} e. Top /\\ ( A X. B ) C_ {W} "
         f"/\\ {PQ} e. {W} ) -> ( {PQ} e. {it('( A X. B )')} <-> "
         f"( A X. B ) e. {NT} ) )"),
        ("n1", "syl3anc", "t abw pqw n0"),
        ("i0", "txntr", "1 2", f"|- ( {PH} -> {it('( A X. B )')} = "
         f"( {ir('A')} X. {is_('B')} ) )"),
        ("i1", "syl2anc", "rs ab i0"),
        ("i2", "eleq2d", "i1", f"|- ( {PH2} -> ( {PQ} e. "
         f"{it('( A X. B )')} <-> {PQ} e. ( {ir('A')} X. {is_('B')} ) ) )"),
        ("i3", "opelxp", "", f"|- ( {PQ} e. ( {ir('A')} X. {is_('B')} ) <-> "
         f"( P e. {ir('A')} /\\ Q e. {is_('B')} ) )"),
        ("i4", "bitrdi", "i2 i3"),
        ("e0", "ntrelnei", "1", "|- ( ( R e. Top /\\ A C_ X /\\ P e. X ) -> "
         f"( P e. {ir('A')} <-> A e. ( ( nei ` R ) ` {{ P }} ) ) )"),
        ("e1", "syl3anc", "r ax px e0"),
        ("f0", "ntrelnei", "2", "|- ( ( S e. Top /\\ B C_ Y /\\ Q e. Y ) -> "
         f"( Q e. {is_('B')} <-> B e. ( ( nei ` S ) ` {{ Q }} ) ) )"),
        ("f1", "syl3anc", "s bx qy f0"),
        ("g", "anbi12d", "e1 f1"),
        ("h", "bitrd", "i4 g"),
        ("qed", "bitr3d", "n1 h"),
    ],
)

PH3 = (f"( {RS} /\\ {AB} /\\ ( {cr('A')} = X /\\ {cs('B')} = Y ) )")
txdens = thm(
    "txdens", "Dense.prod",
    "The product of two dense sets is dense in the product topology.  "
    "Compare ~ txcls .",
    f"( {PH3} -> {ct('( A X. B )')} = {Z} )",
    [
        ("r", "simp1l", "", f"|- ( {PH3} -> R e. Top )"),
        ("s", "simp1r", "", f"|- ( {PH3} -> S e. Top )"),
        ("ab", "simp2", "", f"|- ( {PH3} -> {AB} )"),
        ("ro0", "toptopon", "1", "|- ( R e. Top <-> R e. ( TopOn ` X ) )"),
        ("ro", "sylib", "r ro0"),
        ("so0", "toptopon", "2", "|- ( S e. Top <-> S e. ( TopOn ` Y ) )"),
        ("so", "sylib", "s so0"),
        ("o", "jca", "ro so"),
        ("a0", "txcls", "", f"|- ( ( {TON} /\\ {AB} ) -> "
         f"{ct('( A X. B )')} = ( {cr('A')} X. {cs('B')} ) )"),
        ("a", "syl2anc", "o ab a0"),
        ("d1", "simp3l", "", f"|- ( {PH3} -> {cr('A')} = X )"),
        ("d2", "simp3r", "", f"|- ( {PH3} -> {cs('B')} = Y )"),
        ("b", "xpeq12d", "d1 d2"),
        ("qed", "eqtrd", "a b"),
    ],
)

MP = "( x e. X , y e. Y |-> <. ( F ` x ) , ( G ` y ) >. )"
JK = "( J tX K )"
txmapcn = thm(
    "txmapcn", "Continuous.prodMap",
    "Two continuous functions on the factors give a continuous function "
    "of product topologies.  Compare ~ txhmeo .",
    f"( ph -> {MP} e. ( {JK} Cn ( L tX M ) ) )",
    [
        ("j0", "cntop1", "", "|- ( F e. ( J Cn L ) -> J e. Top )"),
        ("j1", "syl", "3 j0"),
        ("j2", "toptopon", "1", "|- ( J e. Top <-> J e. ( TopOn ` X ) )"),
        ("j", "sylib", "j1 j2"),
        ("k0", "cntop1", "", "|- ( G e. ( K Cn M ) -> K e. Top )"),
        ("k1", "syl", "4 k0"),
        ("k2", "toptopon", "2", "|- ( K e. Top <-> K e. ( TopOn ` Y ) )"),
        ("k", "sylib", "k1 k2"),
        ("a1", "cnmpt1st", "j k", "|- ( ph -> ( x e. X , y e. Y |-> x ) e. "
         f"( {JK} Cn J ) )"),
        ("a2", "cnmpt21f", "j k a1 3", "|- ( ph -> ( x e. X , y e. Y |-> "
         f"( F ` x ) ) e. ( {JK} Cn L ) )"),
        ("b1", "cnmpt2nd", "j k", "|- ( ph -> ( x e. X , y e. Y |-> y ) e. "
         f"( {JK} Cn K ) )"),
        ("b2", "cnmpt21f", "j k b1 4", "|- ( ph -> ( x e. X , y e. Y |-> "
         f"( G ` y ) ) e. ( {JK} Cn M ) )"),
        ("qed", "cnmpt2t", "j k a2 b2"),
    ],
    hyps=[
        ("1", "|- X = U. J"),
        ("2", "|- Y = U. K"),
        ("3", "|- ( ph -> F e. ( J Cn L ) )"),
        ("4", "|- ( ph -> G e. ( K Cn M ) )"),
    ],
    dv=["$d x y $.", "$d x y F $.", "$d x y G $.", "$d x y J $.",
        "$d x y K $.", "$d x y L $.", "$d x y M $.", "$d x y X $.",
        "$d x y Y $.", "$d x y ph $."],
)

ALL = [txntr, txneib, txdens, txmapcn]
