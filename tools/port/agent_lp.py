"""Limit points (derived sets) and dense complements, from Mathlib."""
AUTHOR = "opus"
DER = "Mathlib.Topology.DerivedSet"
CLO = "Mathlib.Topology.Closure"
CPT = "Mathlib.Topology.ClusterPt"
HX = ("1", "|- X = U. J")


def c(x):
    """Returns the closure of a set."""
    return f"( ( cls ` J ) ` {x} )"


def i(x):
    """Returns the interior of a set."""
    return f"( ( int ` J ) ` {x} )"


def lp(x):
    """Returns the limit points of a set."""
    return f"( ( limPt ` J ) ` {x} )"


def nei(x):
    """Returns the neighborhoods of a set."""
    return f"( ( nei ` J ) ` {x} )"


def thm(label, lean, text, concl, steps, module=DER, hyps=None, dv=None):
    """Packs one theorem."""
    d = dict(
        label=label, lean=lean, module=module, text=text,
        hyps=[HX] if hyps is None else hyps, concl=f"|- {concl}",
        steps=steps,
    )
    if dv:
        d["dvlines"] = dv
    return d


H1 = "( J e. Top /\\ A C_ X /\\ B C_ X )"
A1 = "( A \\ { x } )"
B1 = "( B \\ { x } )"
U1 = f"( {A1} u. {B1} )"
IA = i(f"( X \\ {A1} )")
IB = i(f"( X \\ {B1} )")
lpun = thm(
    "lpun", "derivedSet__union",
    "The limit points of a union are the limit points of either set.  "
    "Compare ~ lpss3 .",
    f"( {H1} -> {lp('( A u. B )')} = ( {lp('A')} u. {lp('B')} ) )",
    [
        ("j", "simp1", "", f"|- ( {H1} -> J e. Top )"),
        ("ax", "simp2", "", f"|- ( {H1} -> A C_ X )"),
        ("bx", "simp3", "", f"|- ( {H1} -> B C_ X )"),
        ("a1", "difss", "", f"|- {A1} C_ A"),
        ("ax2", "sstrid", "a1 ax"),
        ("b1", "difss", "", f"|- {B1} C_ B"),
        ("bx2", "sstrid", "b1 bx"),
        ("ux", "unssd", "ax2 bx2"),
        ("u0", "clsval2", "1", f"|- ( ( J e. Top /\\ {U1} C_ X ) -> "
         f"{c(U1)} = ( X \\ {i(f'( X \\ {U1} )')} ) )"),
        ("u1", "syl2anc", "j ux u0"),
        ("u2", "difundi", "", f"|- ( X \\ {U1} ) = ( ( X \\ {A1} ) i^i "
         f"( X \\ {B1} ) )"),
        ("u3", "fveq2i", "u2", f"|- {i(f'( X \\ {U1} )')} = "
         f"{i(f'( ( X \\ {A1} ) i^i ( X \\ {B1} ) )')}"),
        ("u4", "ntrin", "1", f"|- ( ( J e. Top /\\ ( X \\ {A1} ) C_ X /\\ "
         f"( X \\ {B1} ) C_ X ) -> "
         f"{i(f'( ( X \\ {A1} ) i^i ( X \\ {B1} ) )')} = ( {IA} i^i {IB} ) )"),
        ("da0", "difss", "", f"|- ( X \\ {A1} ) C_ X"),
        ("da", "a1i", "da0", f"|- ( {H1} -> ( X \\ {A1} ) C_ X )"),
        ("db0", "difss", "", f"|- ( X \\ {B1} ) C_ X"),
        ("db", "a1i", "db0", f"|- ( {H1} -> ( X \\ {B1} ) C_ X )"),
        ("u5", "syl3anc", "j da db u4"),
        ("u6", "eqtrid", "u3 u5"),
        ("u7", "difeq2d", "u6", f"|- ( {H1} -> ( X \\ {i(f'( X \\ {U1} )')} "
         f") = ( X \\ ( {IA} i^i {IB} ) ) )"),
        ("u8", "difindi", "", f"|- ( X \\ ( {IA} i^i {IB} ) ) = "
         f"( ( X \\ {IA} ) u. ( X \\ {IB} ) )"),
        ("u9", "eqtrdi", "u7 u8"),
        ("v0", "clsval2", "1", f"|- ( ( J e. Top /\\ {A1} C_ X ) -> "
         f"{c(A1)} = ( X \\ {IA} ) )"),
        ("v1", "syl2anc", "j ax2 v0"),
        ("v2", "clsval2", "1", f"|- ( ( J e. Top /\\ {B1} C_ X ) -> "
         f"{c(B1)} = ( X \\ {IB} ) )"),
        ("v3", "syl2anc", "j bx2 v2"),
        ("v", "uneq12d", "v1 v3"),
        ("w1", "eqtrd", "u1 u9"),
        ("w", "eqtr4d", "w1 v"),
        ("l0", "islp", "1", f"|- ( ( J e. Top /\\ ( A u. B ) C_ X ) -> "
         f"( x e. {lp('( A u. B )')} <-> x e. "
         f"{c('( ( A u. B ) \\ { x } )')} ) )"),
        ("abx", "unssd", "ax bx"),
        ("l1", "syl2anc", "j abx l0"),
        ("d0", "difundir", "", f"|- ( ( A u. B ) \\ {{ x }} ) = {U1}"),
        ("d1", "fveq2i", "d0", f"|- {c('( ( A u. B ) \\ { x } )')} = "
         f"{c(U1)}"),
        ("d2", "eqtrid", "d1 w"),
        ("d3", "eleq2d", "d2", f"|- ( {H1} -> ( x e. "
         f"{c('( ( A u. B ) \\ { x } )')} <-> x e. ( {c(A1)} u. {c(B1)} "
         ") ) )"),
        ("d4", "elun", "", f"|- ( x e. ( {c(A1)} u. {c(B1)} ) <-> "
         f"( x e. {c(A1)} \\/ x e. {c(B1)} ) )"),
        ("d5", "bitrdi", "d3 d4"),
        ("la0", "islp", "1", f"|- ( ( J e. Top /\\ A C_ X ) -> "
         f"( x e. {lp('A')} <-> x e. {c(A1)} ) )"),
        ("la", "syl2anc", "j ax la0"),
        ("lb0", "islp", "1", f"|- ( ( J e. Top /\\ B C_ X ) -> "
         f"( x e. {lp('B')} <-> x e. {c(B1)} ) )"),
        ("lb", "syl2anc", "j bx lb0"),
        ("o", "orbi12d", "la lb"),
        ("p", "elun", "", f"|- ( x e. ( {lp('A')} u. {lp('B')} ) <-> "
         f"( x e. {lp('A')} \\/ x e. {lp('B')} ) )"),
        ("q1", "bitrd", "l1 d5"),
        ("q2", "bitr4d", "q1 o"),
        ("q3", "bitr4di", "q2 p"),
        ("qed", "eqrdv", "q3"),
    ],
    dv=["$d x A $.", "$d x B $.", "$d x J $.", "$d x X $."],
)

CL = "S e. ( Clsd ` J )"
lpcldin = thm(
    "lpcldin", "IsClosed.relDerivedSet__eq",
    "The limit points of a closed set that lie in the set are all its "
    "limit points.  Compare ~ cldlp .",
    f"( {CL} -> ( {lp('S')} i^i S ) = {lp('S')} )",
    [
        ("j", "cldrcl", "", f"|- ( {CL} -> J e. Top )"),
        ("sx", "cldss", "1", f"|- ( {CL} -> S C_ X )"),
        ("a0", "cldlp", "1", f"|- ( ( J e. Top /\\ S C_ X ) -> ( {CL} <-> "
         f"{lp('S')} C_ S ) )"),
        ("a", "syl2anc", "j sx a0"),
        ("b0", "id", "", f"|- ( {CL} -> {CL} )"),
        ("b", "mpbid", "b0 a"),
        ("c0", "sseqin2", "", f"|- ( {lp('S')} C_ S <-> ( S i^i {lp('S')} "
         f") = {lp('S')} )"),
        ("c1", "sylib", "b c0"),
        ("c2", "incom", "", f"|- ( {lp('S')} i^i S ) = ( S i^i "
         f"{lp('S')} )"),
        ("qed", "eqtrid", "c2 c1"),
    ],
)

NP = nei("{ P }")
SP = "( S \\ { P } )"
NSP = "( ( N i^i S ) \\ { P } )"
H3 = f"( ( J e. Top /\\ S C_ X ) /\\ ( P e. {lp('S')} /\\ N e. {NP} ) )"
D3 = f"( {H3} /\\ n e. {NP} )"
RN = f"A. n e. {NP} ( n i^i {SP} ) =/= (/)"
RM = f"A. m e. {NP} ( m i^i {SP} ) =/= (/)"
NN = "( n i^i N )"
lpnei = thm(
    "lpnei", "AccPt.nhds__inter",
    "A limit point of a set is a limit point of the intersection of the "
    "set with any neighborhood of the point.  Compare ~ islp2 .",
    f"( {H3} -> P e. {lp('( N i^i S )')} )",
    [
        ("j", "simpll", "", f"|- ( {H3} -> J e. Top )"),
        ("sx", "simplr", "", f"|- ( {H3} -> S C_ X )"),
        ("pl", "simprl", "", f"|- ( {H3} -> P e. {lp('S')} )"),
        ("nn", "simprr", "", f"|- ( {H3} -> N e. {NP} )"),
        ("lx0", "lpss", "1", f"|- ( ( J e. Top /\\ S C_ X ) -> {lp('S')} "
         "C_ X )"),
        ("lx", "syl2anc", "j sx lx0"),
        ("px", "sseldd", "lx pl"),
        ("nx0", "neii1", "1", f"|- ( ( J e. Top /\\ N e. {NP} ) -> "
         "N C_ X )"),
        ("nx", "syl2anc", "j nn nx0"),
        ("ns0", "ssinss1", "", "|- ( N C_ X -> ( N i^i S ) C_ X )"),
        ("nsx", "syl", "nx ns0"),
        ("i0", "islp2", "1", "|- ( ( J e. Top /\\ S C_ X /\\ P e. X ) -> "
         f"( P e. {lp('S')} <-> {RN} ) )"),
        ("i1", "syl3anc", "j sx px i0"),
        ("i2", "mpbid", "pl i1"),
        ("cb0", "ineq1", "", f"|- ( n = m -> ( n i^i {SP} ) = "
         f"( m i^i {SP} ) )"),
        ("cb1", "neeq1d", "cb0", f"|- ( n = m -> ( ( n i^i {SP} ) =/= (/) "
         f"<-> ( m i^i {SP} ) =/= (/) ) )"),
        ("cb", "cbvralvw", "cb1", f"|- ( {RN} <-> {RM} )"),
        ("i3", "sylib", "i2 cb"),
        ("di3", "adantr", "i3", f"|- ( {D3} -> {RM} )"),
        ("dj", "adantr", "j", f"|- ( {D3} -> J e. Top )"),
        ("dn", "simpr", "", f"|- ( {D3} -> n e. {NP} )"),
        ("dnn", "adantr", "nn", f"|- ( {D3} -> N e. {NP} )"),
        ("m0", "innei", "", f"|- ( ( J e. Top /\\ n e. {NP} /\\ "
         f"N e. {NP} ) -> {NN} e. {NP} )"),
        ("m", "syl3anc", "dj dn dnn m0"),
        ("r0", "ineq1", "", f"|- ( m = {NN} -> ( m i^i {SP} ) = "
         f"( {NN} i^i {SP} ) )"),
        ("r1", "neeq1d", "r0", f"|- ( m = {NN} -> ( ( m i^i {SP} ) =/= "
         f"(/) <-> ( {NN} i^i {SP} ) =/= (/) ) )"),
        ("r2", "rspcv", "r1", f"|- ( {NN} e. {NP} -> ( {RM} -> "
         f"( {NN} i^i {SP} ) =/= (/) ) )"),
        ("r3", "sylc", "m di3 r2"),
        ("e1", "indif2", "", f"|- ( N i^i {SP} ) = {NSP}"),
        ("e2", "ineq2i", "e1", f"|- ( n i^i ( N i^i {SP} ) ) = "
         f"( n i^i {NSP} )"),
        ("e3", "inass", "", f"|- ( {NN} i^i {SP} ) = ( n i^i ( N i^i {SP} "
         ") )"),
        ("e4", "eqtri", "e3 e2"),
        ("e5", "neeq1i", "e4", f"|- ( ( {NN} i^i {SP} ) =/= (/) <-> "
         f"( n i^i {NSP} ) =/= (/) )"),
        ("r4", "sylib", "r3 e5"),
        ("r5", "ralrimiva", "r4"),
        ("f0", "islp2", "1", "|- ( ( J e. Top /\\ ( N i^i S ) C_ X /\\ "
         f"P e. X ) -> ( P e. {lp('( N i^i S )')} <-> A. n e. {NP} "
         f"( n i^i {NSP} ) =/= (/) ) )"),
        ("f", "syl3anc", "j nsx px f0"),
        ("qed", "mpbird", "r5 f"),
    ],
    module="Mathlib.Topology.Perfect",
    dv=["$d m n $.", "$d m n J $.", "$d m n N $.", "$d m n P $.",
        "$d m n S $.", "$d m n X $."],
)

H4 = "( J e. Top /\\ S C_ X )"
IS = i("S")
densntr0 = thm(
    "densntr0", "interior__eq__empty__iff__dense__compl",
    "A set has empty interior iff its complement is dense.  Compare "
    "~ clsdif .",
    f"( {H4} -> ( {IS} = (/) <-> {c('( X \\ S )')} = X ) )",
    [
        ("a", "clsdif", "1", f"|- ( {H4} -> {c('( X \\ S )')} = "
         f"( X \\ {IS} ) )"),
        ("b", "eqeq1d", "a", f"|- ( {H4} -> ( {c('( X \\ S )')} = X <-> "
         f"( X \\ {IS} ) = X ) )"),
        ("c1", "eqcom", "", f"|- ( ( X \\ {IS} ) = X <-> X = "
         f"( X \\ {IS} ) )"),
        ("c2", "disj3", "", f"|- ( ( X i^i {IS} ) = (/) <-> X = "
         f"( X \\ {IS} ) )"),
        ("c3", "bitr4i", "c1 c2"),
        ("i0", "ntrss3", "1", f"|- ( {H4} -> {IS} C_ X )"),
        ("i1", "sseqin2", "", f"|- ( {IS} C_ X <-> ( X i^i {IS} ) = "
         f"{IS} )"),
        ("i2", "sylib", "i0 i1"),
        ("i3", "eqeq1d", "i2", f"|- ( {H4} -> ( ( X i^i {IS} ) = (/) <-> "
         f"{IS} = (/) ) )"),
        ("c4", "bitrid", "c3 i3"),
        ("qed", "bitr2d", "b c4"),
    ],
    module=CLO,
)

XS = "( X \\ ( X \\ S ) )"
densntrdif = thm(
    "densntrdif", "interior__compl__eq__empty__iff__dense",
    "The complement of a set has empty interior iff the set is dense.  "
    "Compare ~ densntr0 .",
    f"( {H4} -> ( {i('( X \\ S )')} = (/) <-> {c('S')} = X ) )",
    [
        ("j", "simpl", "", f"|- ( {H4} -> J e. Top )"),
        ("dx", "difss", "", "|- ( X \\ S ) C_ X"),
        ("a0", "densntr0", "1", "|- ( ( J e. Top /\\ ( X \\ S ) C_ X ) -> "
         f"( {i('( X \\ S )')} = (/) <-> {c(XS)} = X ) )"),
        ("a", "sylancl", "j dx a0"),
        ("sx", "simpr", "", f"|- ( {H4} -> S C_ X )"),
        ("b0", "dfss4", "", f"|- ( S C_ X <-> {XS} = S )"),
        ("b1", "sylib", "sx b0"),
        ("b2", "fveq2d", "b1", f"|- ( {H4} -> {c(XS)} = {c('S')} )"),
        ("b3", "eqeq1d", "b2", f"|- ( {H4} -> ( {c(XS)} = X <-> "
         f"{c('S')} = X ) )"),
        ("qed", "bitrd", "a b3"),
    ],
    module=CLO,
)

H5 = "( J e. Top /\\ P e. X )"
IP = i("{ P }")
EA = f"{IP} = (/)"
EB = f"{IP} = {{ P }}"
DP = f"{c('( X \\ { P } )')} = X"
densdifsn = thm(
    "densdifsn", "dense__compl__singleton__iff__not__open",
    "The complement of a point is dense iff the singleton of the point is "
    "not open.",
    f"( {H5} -> ( {DP} <-> -. {{ P }} e. J ) )",
    [
        ("j", "simpl", "", f"|- ( {H5} -> J e. Top )"),
        ("px", "simpr", "", f"|- ( {H5} -> P e. X )"),
        ("sx", "snssd", "px"),
        ("a0", "densntr0", "1", "|- ( ( J e. Top /\\ { P } C_ X ) -> "
         f"( {EA} <-> {DP} ) )"),
        ("a", "syl2anc", "j sx a0"),
        ("o0", "isopn3", "1", "|- ( ( J e. Top /\\ { P } C_ X ) -> "
         f"( {{ P }} e. J <-> {EB} ) )"),
        ("o1", "syl2anc", "j sx o0"),
        ("o", "notbid", "o1"),
        ("k0", "ntrss2", "1", "|- ( ( J e. Top /\\ { P } C_ X ) -> "
         f"{IP} C_ {{ P }} )"),
        ("k", "syl2anc", "j sx k0"),
        ("k1", "sssn", "", f"|- ( {IP} C_ {{ P }} <-> ( {EA} \\/ {EB} ) )"),
        ("k2", "sylib", "k k1"),
        ("n0", "snnzg", "", "|- ( P e. X -> { P } =/= (/) )"),
        ("n1", "syl", "px n0"),
        ("n", "neneqd", "n1"),
        ("m0", "eqtr2", "", f"|- ( ( {EA} /\\ {EB} ) -> (/) = {{ P }} )"),
        ("m1", "eqcomd", "m0"),
        ("m", "nsyl", "n m1"),
        ("p0", "jca", "k2 m"),
        ("p1", "pm5.17", "", f"|- ( ( ( {EA} \\/ {EB} ) /\\ -. ( {EA} /\\ "
         f"{EB} ) ) <-> ( {EA} <-> -. {EB} ) )"),
        ("p", "sylib", "p0 p1"),
        ("q", "bitr4d", "p o"),
        ("qed", "bitr3d", "a q"),
    ],
    module=CLO,
)

H6 = f"( J e. Top /\\ P e. {lp('X')} )"
clsdifsnlp = thm(
    "clsdifsnlp", "closure__compl__singleton",
    "The complement of a limit point of the space is dense.  Compare "
    "~ maxlp and ~ densdifsn .",
    f"( {H6} -> {DP} )",
    [
        ("j", "simpl", "", f"|- ( {H6} -> J e. Top )"),
        ("a0", "maxlp", "1", f"|- ( J e. Top -> ( P e. {lp('X')} <-> "
         "( P e. X /\\ -. { P } e. J ) ) )"),
        ("a", "biimpa", "a0"),
        ("px", "simpld", "a"),
        ("nn", "simprd", "a"),
        ("b0", "densdifsn", "1", f"|- ( {H5} -> ( {DP} <-> "
         "-. { P } e. J ) )"),
        ("b", "syl2anc", "j px b0"),
        ("qed", "mpbird", "nn b"),
    ],
    module=CPT,
)

ntrsnlp = thm(
    "ntrsnlp", "interior__singleton",
    "A limit point of the space is not an interior point of its "
    "singleton.  Compare ~ clsdifsnlp .",
    f"( {H6} -> {EA} )",
    [
        ("j", "simpl", "", f"|- ( {H6} -> J e. Top )"),
        ("a0", "maxlp", "1", f"|- ( J e. Top -> ( P e. {lp('X')} <-> "
         "( P e. X /\\ -. { P } e. J ) ) )"),
        ("a", "biimpa", "a0"),
        ("px", "simpld", "a"),
        ("sx", "snssd", "px"),
        ("b0", "densntr0", "1", "|- ( ( J e. Top /\\ { P } C_ X ) -> "
         f"( {EA} <-> {DP} ) )"),
        ("b", "syl2anc", "j sx b0"),
        ("c", "clsdifsnlp", "1", f"|- ( {H6} -> {DP} )"),
        ("qed", "mpbird", "c b"),
    ],
    module=CPT,
)

ALL = [
    lpun, lpcldin, lpnei, densntr0, densntrdif, densdifsn, clsdifsnlp,
    ntrsnlp,
]
