"""Geometric sums of zero and of minus one, from Mathlib."""
AUTHOR = "opus"
GEOM = "Mathlib.Algebra.Ring.GeomSum"
HN = ("n", "|- ( ph -> N e. NN0 )")
IZ = "if ( N = 0 , 0 , 1 )"
SZ = "sum_ k e. ( 0 ..^ N ) ( 0 ^ k )"
V = "( 1 - ( 0 ^ N ) )"
PZ = "( ph /\\ N = 0 )"
PN = "( ph /\\ N =/= 0 )"
geosum0 = dict(
    label="geosum0", lean="zero__geom__sum", module=GEOM,
    text="A geometric sum of zero is zero for zero terms and one "
    "otherwise.  Compare ~ geoserg .",
    hyps=[HN],
    concl=f"|- ( ph -> {SZ} = {IZ} )",
    dvlines=["$d k N $.", "$d k ph $."],
    steps=[
        ("c0", "0cnd", "", "|- ( ph -> 0 e. CC )"),
        ("n10", "0ne1", ""),
        ("n1", "a1i", "n10", "|- ( ph -> 0 =/= 1 )"),
        ("z00", "0nn0", ""),
        ("z0", "a1i", "z00", "|- ( ph -> 0 e. NN0 )"),
        ("uz", "nn0uz", ""),
        ("nu", "eleqtrdi", "n uz"),
        ("gs", "geoserg", "c0 n1 z0 nu",
         f"|- ( ph -> {SZ} = ( ( ( 0 ^ 0 ) - ( 0 ^ N ) ) / ( 1 - 0 ) ) )"),
        ("e0", "exp0d", "c0", "|- ( ph -> ( 0 ^ 0 ) = 1 )"),
        ("nm", "oveq1d", "e0",
         f"|- ( ph -> ( ( 0 ^ 0 ) - ( 0 ^ N ) ) = {V} )"),
        ("dn0", "1m0e1", ""),
        ("dn", "a1i", "dn0", "|- ( ph -> ( 1 - 0 ) = 1 )"),
        ("q", "oveq12d", "nm dn",
         f"|- ( ph -> ( ( ( 0 ^ 0 ) - ( 0 ^ N ) ) / ( 1 - 0 ) ) = "
         f"( {V} / 1 ) )"),
        ("pc", "expcld", "c0 n", "|- ( ph -> ( 0 ^ N ) e. CC )"),
        ("oc", "1cnd", "", "|- ( ph -> 1 e. CC )"),
        ("vc", "subcld", "oc pc"),
        ("d1", "div1d", "vc"),
        ("e1", "3eqtrd", "gs q d1"),
        # Case N = 0.
        ("az", "simpr", "", f"|- ( {PZ} -> N = 0 )"),
        ("pz", "oveq2d", "az", f"|- ( {PZ} -> ( 0 ^ N ) = ( 0 ^ 0 ) )"),
        ("e0z", "adantr", "e0", f"|- ( {PZ} -> ( 0 ^ 0 ) = 1 )"),
        ("pz1", "eqtrd", "pz e0z"),
        ("vz", "oveq2d", "pz1", f"|- ( {PZ} -> {V} = ( 1 - 1 ) )"),
        ("mm", "1m1e0", ""),
        ("vz0", "eqtrdi", "vz mm"),
        ("it", "iftrue", "", f"|- ( N = 0 -> {IZ} = 0 )"),
        ("itz", "syl", "az it"),
        ("cz", "eqtr4d", "vz0 itz"),
        ("czi", "ex", "cz", f"|- ( ph -> ( N = 0 -> {V} = {IZ} ) )"),
        # Case N =/= 0.
        ("an", "simpr", "", f"|- ( {PN} -> N =/= 0 )"),
        ("nn0", "adantr", "n", f"|- ( {PN} -> N e. NN0 )"),
        ("nni", "elnnne0", "", "|- ( N e. NN <-> ( N e. NN0 /\\ N =/= 0 ) )"),
        ("nnj", "jca", "nn0 an", f"|- ( {PN} -> ( N e. NN0 /\\ N =/= 0 ) )"),
        ("nn", "sylibr", "nnj nni"),
        ("p00", "0exp", "", "|- ( N e. NN -> ( 0 ^ N ) = 0 )"),
        ("p0", "syl", "nn p00"),
        ("vn", "oveq2d", "p0", f"|- ( {PN} -> {V} = ( 1 - 0 ) )"),
        ("vn1", "eqtrdi", "vn dn0"),
        ("if0", "ifnefalse", "", f"|- ( N =/= 0 -> {IZ} = 1 )"),
        ("ifn", "syl", "an if0"),
        ("cn", "eqtr4d", "vn1 ifn"),
        ("cni", "ex", "cn", f"|- ( ph -> ( N =/= 0 -> {V} = {IZ} ) )"),
        ("c", "pm2.61dne", "czi cni"),
        ("qed", "eqtrd", "e1 c"),
    ],
)

M1 = "-u 1"
IM = "if ( 2 || N , 0 , 1 )"
SM = f"sum_ k e. ( 0 ..^ N ) ( {M1} ^ k )"
W = f"( 1 - ( {M1} ^ N ) )"
P2 = "( ph /\\ 2 || N )"
Q2 = "( ph /\\ -. 2 || N )"
geosumm1 = dict(
    label="geosumm1", lean="neg__one__geom__sum", module=GEOM,
    text="A geometric sum of minus one is zero for an even number of terms "
    "and one for an odd number.  Compare ~ geoserg .",
    hyps=[HN],
    concl=f"|- ( ph -> {SM} = {IM} )",
    dvlines=["$d k N $.", "$d k ph $."],
    steps=[
        ("mc0", "neg1cn", ""),
        ("mc", "a1i", "mc0", f"|- ( ph -> {M1} e. CC )"),
        ("l1", "neg1lt0", ""),
        ("l2", "0lt1", ""),
        ("l3", "neg1rr", ""),
        ("l4", "0re", ""),
        ("l5", "1re", ""),
        ("l6", "lttr", "",
         f"|- ( ( {M1} e. RR /\\ 0 e. RR /\\ 1 e. RR ) -> "
         f"( ( {M1} < 0 /\\ 0 < 1 ) -> {M1} < 1 ) )"),
        ("l7", "mp3an", "l3 l4 l5 l6"),
        ("l8", "mp2an", "l1 l2 l7"),
        ("ne0", "ltneii", "l3 l8", f"|- {M1} =/= 1"),
        ("ne", "a1i", "ne0", f"|- ( ph -> {M1} =/= 1 )"),
        ("z00", "0nn0", ""),
        ("z0", "a1i", "z00", "|- ( ph -> 0 e. NN0 )"),
        ("uz", "nn0uz", ""),
        ("nu", "eleqtrdi", "n uz"),
        ("gs", "geoserg", "mc ne z0 nu",
         f"|- ( ph -> {SM} = ( ( ( {M1} ^ 0 ) - ( {M1} ^ N ) ) / "
         f"( 1 - {M1} ) ) )"),
        ("e0", "exp0d", "mc", f"|- ( ph -> ( {M1} ^ 0 ) = 1 )"),
        ("nm", "oveq1d", "e0",
         f"|- ( ph -> ( ( {M1} ^ 0 ) - ( {M1} ^ N ) ) = {W} )"),
        ("o1", "ax-1cn", ""),
        ("sn", "subneg", "", f"|- ( ( 1 e. CC /\\ 1 e. CC ) -> "
         f"( 1 - {M1} ) = ( 1 + 1 ) )"),
        ("sn1", "mp2an", "o1 o1 sn"),
        ("pp", "1p1e2", ""),
        ("dn0", "eqtri", "sn1 pp", f"|- ( 1 - {M1} ) = 2"),
        ("dn", "a1i", "dn0", f"|- ( ph -> ( 1 - {M1} ) = 2 )"),
        ("q", "oveq12d", "nm dn",
         f"|- ( ph -> ( ( ( {M1} ^ 0 ) - ( {M1} ^ N ) ) / ( 1 - {M1} ) ) = "
         f"( {W} / 2 ) )"),
        ("e1", "eqtrd", "gs q"),
        # Case 2 || N.
        ("ev", "simpr", "", f"|- ( {P2} -> 2 || N )"),
        ("pe0", "m1expe", "", f"|- ( 2 || N -> ( {M1} ^ N ) = 1 )"),
        ("pe", "syl", "ev pe0"),
        ("we", "oveq2d", "pe", f"|- ( {P2} -> {W} = ( 1 - 1 ) )"),
        ("mm", "1m1e0", ""),
        ("we0", "eqtrdi", "we mm"),
        ("de", "oveq1d", "we0", f"|- ( {P2} -> ( {W} / 2 ) = ( 0 / 2 ) )"),
        ("d00", "div0", "", "|- ( ( 2 e. CC /\\ 2 =/= 0 ) -> ( 0 / 2 ) = 0 )"),
        ("tc", "2cn", ""),
        ("tn", "2ne0", ""),
        ("d0", "mp2an", "tc tn d00"),
        ("de0", "eqtrdi", "de d0"),
        ("it", "iftrue", "", f"|- ( 2 || N -> {IM} = 0 )"),
        ("ite", "syl", "ev it"),
        ("ce", "eqtr4d", "de0 ite"),
        ("cei", "ex", "ce",
         f"|- ( ph -> ( 2 || N -> ( {W} / 2 ) = {IM} ) )"),
        # Case -. 2 || N.
        ("od", "simpr", "", f"|- ( {Q2} -> -. 2 || N )"),
        ("nz", "nn0zd", "n", "|- ( ph -> N e. ZZ )"),
        ("nzo", "adantr", "nz", f"|- ( {Q2} -> N e. ZZ )"),
        ("po0", "m1expo", "",
         f"|- ( ( N e. ZZ /\\ -. 2 || N ) -> ( {M1} ^ N ) = {M1} )"),
        ("po", "syl2anc", "nzo od po0"),
        ("wo", "oveq2d", "po", f"|- ( {Q2} -> {W} = ( 1 - {M1} ) )"),
        ("wo2", "eqtrdi", "wo dn0"),
        ("do", "oveq1d", "wo2", f"|- ( {Q2} -> ( {W} / 2 ) = ( 2 / 2 ) )"),
        ("dd", "2div2e1", ""),
        ("do1", "eqtrdi", "do dd"),
        ("if0", "iffalse", "", f"|- ( -. 2 || N -> {IM} = 1 )"),
        ("ifo", "syl", "od if0"),
        ("co", "eqtr4d", "do1 ifo"),
        ("coi", "ex", "co",
         f"|- ( ph -> ( -. 2 || N -> ( {W} / 2 ) = {IM} ) )"),
        ("c", "pm2.61d", "cei coi"),
        ("qed", "eqtrd", "e1 c"),
    ],
)

ALL = [geosum0, geosumm1]
