r"""Connected products of subsets and components of products.

From Mathlib.Topology.Connected.Basic.  `Conn` is Mathlib's preconnected,
and the connected component of `A` is
`U. { x e. ~P X | ( A e. x /\ ( J |`t x ) e. Conn ) }` (see ~ conncompid ).
"""
AUTHOR = "opus"
BASIC = "Mathlib.Topology.Connected.Basic"

HT = ("( ( R e. Top /\\ S e. Top ) /\\ ( A C_ X /\\ B C_ Y ) /\\ "
      "( ( R |`t A ) e. Conn /\\ ( S |`t B ) e. Conn ) )")
RS = "( ( R |`t A ) tX ( S |`t B ) )"
conntx = dict(
    label="conntx", lean="IsPreconnected.prod", module=BASIC,
    text="The product of two connected subspaces is connected.  Compare "
    "~ txconn .",
    hyps=[("1", "|- X = U. R"), ("2", "|- Y = U. S")],
    concl=f"|- ( {HT} -> ( ( R tX S ) |`t ( A X. B ) ) e. Conn )",
    steps=[
        ("r", "simp1l", "", f"|- ( {HT} -> R e. Top )"),
        ("s", "simp1r", "", f"|- ( {HT} -> S e. Top )"),
        ("a", "simp2l", "", f"|- ( {HT} -> A C_ X )"),
        ("b", "simp2r", "", f"|- ( {HT} -> B C_ Y )"),
        ("xi", "uniexg", "", "|- ( R e. Top -> U. R e. _V )"),
        ("x0", "syl", "r xi"),
        ("x", "eqeltrid", "1 x0"),
        ("yi", "uniexg", "", "|- ( S e. Top -> U. S e. _V )"),
        ("y0", "syl", "s yi"),
        ("y", "eqeltrid", "2 y0"),
        ("av", "ssexd", "x a"),
        ("bv", "ssexd", "y b"),
        ("rs", "jca", "r s"),
        ("ab", "jca", "av bv"),
        ("ti", "txrest", "", "|- ( ( ( R e. Top /\\ S e. Top ) /\\ "
         "( A e. _V /\\ B e. _V ) ) -> ( ( R tX S ) |`t ( A X. B ) ) = "
         f"{RS} )"),
        ("t", "syl2anc", "rs ab ti"),
        ("c", "simp3", "", f"|- ( {HT} -> ( ( R |`t A ) e. Conn /\\ "
         "( S |`t B ) e. Conn ) )"),
        ("ci", "txconn", "", "|- ( ( ( R |`t A ) e. Conn /\\ "
         f"( S |`t B ) e. Conn ) -> {RS} e. Conn )"),
        ("cc", "syl", "c ci"),
        ("qed", "eqeltrd", "t cc"),
    ],
)

NL = "\n          "
XY = "( X X. Y )"
JK = "( J tX K )"
AB = "<. A , B >."
H = ("( ( J e. ( TopOn ` X ) /\\ K e. ( TopOn ` Y ) ) /\\ "
     "( A e. X /\\ B e. Y ) )")
Q = f"( {H} /\\ p e. W )"
F = f"( 1st |` {XY} )"
G = f"( 2nd |` {XY} )"
RA = "{ x e. ~P X | ( A e. x /\\ ( J |`t x ) e. Conn ) }"
RB = "{ x e. ~P Y | ( B e. x /\\ ( K |`t x ) e. Conn ) }"
RW = f"{{ x e. ~P {XY} | ( {AB} e. x /\\ ( {JK} |`t x ) e. Conn ) }}"


def sub(p, s, r, hyp, x):
    """Steps proving the closed fact that the component `s` lies in x."""
    return [
        (f"{p}1", "ssrab2", "", f"|- {r} C_ ~P {x}"),
        (f"{p}2", "sspwuni", "", f"|- ( {r} C_ ~P {x} <-> U. {r} C_ {x} )"),
        (f"{p}3", "mpbi", f"{p}1 {p}2"),
        (p, "eqsstri", f"{hyp} {p}3", f"|- {s} C_ {x}"),
    ]


def proj(n, pr, c, top, base, comp, pt, hyp, opg):
    """Steps proving that a projection maps W into a factor component."""
    fw = f"( {pr} \" W )"
    return [
        (f"{n}f", f"tx{n}cn", "", "|- ( ( J e. ( TopOn ` X ) /\\ "
         f"K e. ( TopOn ` Y ) ) -> {pr} e. ( {JK} Cn {top} ) )"),
        (f"{n}c", "syl2anc", f"j k {n}f"),
        (f"{n}ci", "connima", f"ue {n}c wu wc", f"|- ( {H} -> "
         f"( {top} |`t {fw} ) e. Conn )"),
        (f"{n}ffi", "cnf2", "", f"|- ( ( {JK} e. ( TopOn ` {XY} ) /\\ "
         f"{top} e. ( TopOn ` {base} ) /\\ {pr} e. ( {JK} Cn {top} ) ) -> "
         f"{pr} : {XY} --> {base} )"),
        (f"{n}ff", "syl3anc", f"jk {c} {n}c {n}ffi"),
        (f"{n}fni", "ffn", "", f"|- ( {pr} : {XY} --> {base} -> "
         f"{pr} Fn {XY} )"),
        (f"{n}fn", "syl", f"{n}ff {n}fni"),
        (f"{n}fvi", "fnfvima", "", f"|- ( ( {pr} Fn {XY} /\\ W C_ {XY} /\\ "
         f"{AB} e. W ) -> ( {pr} ` {AB} ) e. {fw} )"),
        (f"{n}fv", "syl3anc", f"{n}fn wxa aw {n}fvi"),
        (f"{n}e1i", "fvres", "", f"|- ( {AB} e. {XY} -> ( {pr} ` {AB} ) = "
         f"( {n}{'st' if n == '1' else 'nd'} ` {AB} ) )"),
        (f"{n}e1", "syl", f"ab {n}e1i"),
        (f"{n}e2i", opg, "", f"|- ( ( A e. X /\\ B e. Y ) -> "
         f"( {n}{'st' if n == '1' else 'nd'} ` {AB} ) = {pt} )"),
        (f"{n}e2", "syl2anc", f"a b {n}e2i"),
        (f"{n}e", "eqtrd", f"{n}e1 {n}e2"),
        (f"{n}ai", "eqeltrrd", f"{n}e {n}fv"),
        (f"{n}im", "imassrn", "", f"|- {fw} C_ ran {pr}"),
        (f"{n}rni", "frn", "", f"|- ( {pr} : {XY} --> {base} -> "
         f"ran {pr} C_ {base} )"),
        (f"{n}rn", "syl", f"{n}ff {n}rni"),
        (f"{n}iy", "sstrid", f"{n}im {n}rn"),
        (f"{n}si", "conncompss", hyp, f"|- ( ( {fw} C_ {base} /\\ "
         f"{pt} e. {fw} /\\ ( {top} |`t {fw} ) e. Conn ) -> {fw} C_ {comp} )"),
        (f"{n}s", "syl3anc", f"{n}iy {n}ai {n}ci {n}si"),
        (f"{n}qf", "adantr", f"{n}fn", f"|- ( {Q} -> {pr} Fn {XY} )"),
        (f"{n}qs", "adantr", f"{n}s", f"|- ( {Q} -> {fw} C_ {comp} )"),
        (f"{n}qvi", "fnfvima", "", f"|- ( ( {pr} Fn {XY} /\\ W C_ {XY} /\\ "
         f"p e. W ) -> ( {pr} ` p ) e. {fw} )"),
        (f"{n}qv", "syl3anc", f"{n}qf qwx pw {n}qvi"),
        (f"{n}qc", "sseldd", f"{n}qs {n}qv"),
        (f"{n}qei", "fvres", "", f"|- ( p e. {XY} -> ( {pr} ` p ) = "
         f"( {n}{'st' if n == '1' else 'nd'} ` p ) )"),
        (f"{n}qe", "syl", f"px {n}qei"),
        (f"{n}q", "eqeltrrd", f"{n}qe {n}qc"),
    ]


conncomptx = dict(
    label="conncomptx", lean="connectedComponent__prod", module=BASIC,
    text="The connected component of a point of a product space is the "
    "product of the connected components of its coordinates.",
    hyps=[("1", f"|- S ={NL}U. {RA}"), ("2", f"|- T ={NL}U. {RB}"),
          ("3", f"|- W = U. {{ x e. ~P {XY} |{NL}( {AB} e. x /\\ "
           f"( {JK} |`t x ) e. Conn ) }}")],
    concl=f"|- ( {H} -> W = ( S X. T ) )",
    dvlines=[f"$d {a} {b} $." for a in "px" for b in "ABJKXY"]
    + ["$d p S $.", "$d p T $.", "$d p W $.", "$d p x $."],
    steps=sub("sx", "S", RA, "1", "X") + sub("tx", "T", RB, "2", "Y")
    + sub("wx", "W", RW, "3", XY) + [
        ("j", "simpll", "", f"|- ( {H} -> J e. ( TopOn ` X ) )"),
        ("k", "simplr", "", f"|- ( {H} -> K e. ( TopOn ` Y ) )"),
        ("a", "simprl", "", f"|- ( {H} -> A e. X )"),
        ("b", "simprr", "", f"|- ( {H} -> B e. Y )"),
        ("jki", "txtopon", "", "|- ( ( J e. ( TopOn ` X ) /\\ "
         f"K e. ( TopOn ` Y ) ) -> {JK} e. ( TopOn ` {XY} ) )"),
        ("jk", "syl2anc", "j k jki"),
        ("abi", "opelxpi", "", f"|- ( ( A e. X /\\ B e. Y ) -> {AB} e. "
         f"{XY} )"),
        ("ab", "syl2anc", "a b abi"),
        ("sci", "conncompconn", "1", "|- ( ( J e. ( TopOn ` X ) /\\ "
         "A e. X ) -> ( J |`t S ) e. Conn )"),
        ("sc", "syl2anc", "j a sci"),
        ("tci", "conncompconn", "2", "|- ( ( K e. ( TopOn ` Y ) /\\ "
         "B e. Y ) -> ( K |`t T ) e. Conn )"),
        ("tc", "syl2anc", "k b tci"),
        ("jti", "topontop", "", "|- ( J e. ( TopOn ` X ) -> J e. Top )"),
        ("jt", "syl", "j jti"),
        ("kti", "topontop", "", "|- ( K e. ( TopOn ` Y ) -> K e. Top )"),
        ("kt", "syl", "k kti"),
        ("jui", "toponuni", "", "|- ( J e. ( TopOn ` X ) -> X = U. J )"),
        ("ju", "syl", "j jui"),
        ("kui", "toponuni", "", "|- ( K e. ( TopOn ` Y ) -> Y = U. K )"),
        ("ku", "syl", "k kui"),
        ("sxa", "a1i", "sx", f"|- ( {H} -> S C_ X )"),
        ("txa", "a1i", "tx", f"|- ( {H} -> T C_ Y )"),
        ("su", "sseqtrd", "sxa ju"),
        ("tu", "sseqtrd", "txa ku"),
        ("p1", "jca", "jt kt"),
        ("p2", "jca", "su tu"),
        ("p3", "jca", "sc tc"),
        ("je", "eqid", "", "|- U. J = U. J"),
        ("ke", "eqid", "", "|- U. K = U. K"),
        ("pci", "conntx", "je ke", "|- ( ( ( J e. Top /\\ K e. Top ) /\\ "
         "( S C_ U. J /\\ T C_ U. K ) /\\ ( ( J |`t S ) e. Conn /\\ "
         f"( K |`t T ) e. Conn ) ) -> ( {JK} |`t ( S X. T ) ) e. Conn )"),
        ("pc", "syl3anc", "p1 p2 p3 pci"),
        ("st0", "pm3.2i", "sx tx"),
        ("st1", "xpss12", "", f"|- ( ( S C_ X /\\ T C_ Y ) -> ( S X. T ) "
         f"C_ {XY} )"),
        ("st2", "ax-mp", "st0 st1"),
        ("sta", "a1i", "st2", f"|- ( {H} -> ( S X. T ) C_ {XY} )"),
        ("asi", "conncompid", "1", "|- ( ( J e. ( TopOn ` X ) /\\ A e. X ) "
         "-> A e. S )"),
        ("as", "syl2anc", "j a asi"),
        ("bti", "conncompid", "2", "|- ( ( K e. ( TopOn ` Y ) /\\ B e. Y ) "
         "-> B e. T )"),
        ("bt", "syl2anc", "k b bti"),
        ("abst", "opelxpi", "", f"|- ( ( A e. S /\\ B e. T ) -> {AB} e. "
         "( S X. T ) )"),
        ("abs", "syl2anc", "as bt abst"),
        ("c1i", "conncompss", "3", f"|- ( ( ( S X. T ) C_ {XY} /\\ "
         f"{AB} e. ( S X. T ) /\\ ( {JK} |`t ( S X. T ) ) e. Conn ) -> "
         "( S X. T ) C_ W )"),
        ("c1", "syl3anc", "sta abs pc c1i"),
        ("wci", "conncompconn", "3", f"|- ( ( {JK} e. ( TopOn ` {XY} ) /\\ "
         f"{AB} e. {XY} ) -> ( {JK} |`t W ) e. Conn )"),
        ("wc", "syl2anc", "jk ab wci"),
        ("awi", "conncompid", "3", f"|- ( ( {JK} e. ( TopOn ` {XY} ) /\\ "
         f"{AB} e. {XY} ) -> {AB} e. W )"),
        ("aw", "syl2anc", "jk ab awi"),
        ("wxa", "a1i", "wx", f"|- ( {H} -> W C_ {XY} )"),
        ("uei", "toponuni", "", f"|- ( {JK} e. ( TopOn ` {XY} ) -> "
         f"{XY} = U. {JK} )"),
        ("uw", "syl", "jk uei"),
        ("wu", "sseqtrd", "wxa uw"),
        ("ue", "eqid", "", f"|- U. {JK} = U. {JK}"),
        ("pw", "simpr", "", f"|- ( {Q} -> p e. W )"),
        ("qwx", "a1i", "wx", f"|- ( {Q} -> W C_ {XY} )"),
        ("px", "sselid", "wx pw"),
    ] + proj("1", F, "j", "J", "X", "S", "A", "1", "op1stg")
    + proj("2", G, "k", "K", "Y", "T", "B", "2", "op2ndg") + [
        ("vv", "xpss", "", f"|- {XY} C_ ( _V X. _V )"),
        ("pv", "sselid", "vv px"),
        ("q12", "jca", "1q 2q"),
        ("ex7", "elxp7", "", "|- ( p e. ( S X. T ) <-> ( p e. ( _V X. _V ) "
         "/\\ ( ( 1st ` p ) e. S /\\ ( 2nd ` p ) e. T ) ) )"),
        ("q", "sylanbrc", "pv q12 ex7"),
        ("qe", "ex", "q"),
        ("c2", "ssrdv", "qe"),
        ("qed", "eqssd", "c2 c1"),
    ],
)

ALL = [conntx, conncomptx]
