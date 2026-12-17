"""Monotone functions and the sign of the derivative, from Mathlib."""
AUTHOR = "opus"
MV = "Mathlib.Analysis.Calculus.Deriv.MeanValue"
SLOPE = "Mathlib.Analysis.Calculus.Deriv.Slope"
MVB = "Mathlib.Analysis.Calculus.MeanValue"

AB = "( A [,] B )"
Q = "( ( ( F ` Y ) - ( F ` X ) ) / ( Y - X ) )"
NP = "( -oo (,] 0 )"
PL = "( ph /\\ X < Y )"
PE = "( ph /\\ X = Y )"

LE0 = dict(
    label="dvle0", lean="antitoneOn__of__deriv__nonpos", module=MV,
    text=("A function on a closed interval with nonpositive derivative is "
          "weakly decreasing.  Mirror of ~ dvge0 ."),
    hyps=[
        ("a", "|- ( ph -> A e. RR )"),
        ("b", "|- ( ph -> B e. RR )"),
        ("f", f"|- ( ph -> F e. ( {AB} -cn-> RR ) )"),
        ("d", f"|- ( ph -> ( RR _D F ) : ( A (,) B ) --> {NP} )"),
        ("x", f"|- ( ph -> X e. {AB} )"),
        ("y", f"|- ( ph -> Y e. {AB} )"),
        ("l", "|- ( ph -> X <_ Y )"),
    ],
    concl="|- ( ph -> ( F ` Y ) <_ ( F ` X ) )",
    steps=[
        ("xy", "jca", "x y"),
        ("lem", "dvgt0lem1", "a b f d",
         f"|- ( ( ( ph /\\ ( X e. {AB} /\\ Y e. {AB} ) ) /\\ X < Y ) -> "
         f"{Q} e. {NP} )"),
        ("lem1", "ex", "lem"),
        ("lem2", "mpdan", "xy lem1"),
        ("qi", "imp", "lem2"),
        ("ab", "iccssre", "",
         f"|- ( ( A e. RR /\\ B e. RR ) -> {AB} C_ RR )"),
        ("ss", "syl2anc", "a b ab"),
        ("xr", "sseldd", "ss x"),
        ("yr", "sseldd", "ss y"),
        ("ff", "cncff", "",
         f"|- ( F e. ( {AB} -cn-> RR ) -> F : {AB} --> RR )"),
        ("fd", "syl", "f ff"),
        ("fx", "ffvelcdmd", "fd x"),
        ("fy", "ffvelcdmd", "fd y"),
        ("fxl", "adantr", "fx", f"|- ( {PL} -> ( F ` X ) e. RR )"),
        ("fyl", "adantr", "fy", f"|- ( {PL} -> ( F ` Y ) e. RR )"),
        ("xrl", "adantr", "xr", f"|- ( {PL} -> X e. RR )"),
        ("yrl", "adantr", "yr", f"|- ( {PL} -> Y e. RR )"),
        ("io", "elioc2", "",
         f"|- ( ( -oo e. RR* /\\ 0 e. RR ) -> ( {Q} e. {NP} <-> "
         f"( {Q} e. RR /\\ -oo < {Q} /\\ {Q} <_ 0 ) ) )"),
        ("mn", "mnfxr", ""),
        ("z", "0re", ""),
        ("io2", "mp2an", "mn z io"),
        ("q0", "sylib", "qi io2"),
        ("q", "simp3d", "q0"),
        ("lt", "simpr", "", f"|- ( {PL} -> X < Y )"),
        ("dp0", "difrp", "",
         "|- ( ( X e. RR /\\ Y e. RR ) -> "
         "( X < Y <-> ( Y - X ) e. RR+ ) )"),
        ("dp1", "syl2anc", "xrl yrl dp0"),
        ("dp2", "mpbid", "lt dp1"),
        ("nd", "resubcld", "fyl fxl"),
        ("z0", "0red", "", f"|- ( {PL} -> 0 e. RR )"),
        ("le1", "ledivmuld", "nd z0 dp2"),
        ("le2", "mpbid", "q le1"),
        ("dc", "rpcnd", "dp2"),
        ("m0", "mul01d", "dc"),
        ("le3", "breqtrd", "le2 m0"),
        ("le4", "suble0d", "fyl fxl"),
        ("c1", "mpbid", "le3 le4"),
        ("e0", "simpr", "", f"|- ( {PE} -> X = Y )"),
        ("e1", "fveq2", "", "|- ( X = Y -> ( F ` X ) = ( F ` Y ) )"),
        ("e2", "syl", "e0 e1"),
        ("e3", "eqcomd", "e2"),
        ("fye", "adantr", "fy", f"|- ( {PE} -> ( F ` Y ) e. RR )"),
        ("c2", "eqled", "fye e3"),
        ("or", "leloed", "xr yr"),
        ("or2", "mpbid", "l or"),
        ("qed", "mpjaodan", "c1 c2 or2"),
    ],
)

FERM = [
    ("a", "|- ( ph -> F : X --> RR )"),
    ("b", "|- ( ph -> X C_ RR )"),
    ("u", "|- ( ph -> U e. ( A (,) B ) )"),
    ("s", "|- ( ph -> ( A (,) B ) C_ X )"),
    ("d", "|- ( ph -> U e. dom ( RR _D F ) )"),
]
FDV = ["$d y z A $.", "$d y z B $.", "$d y z F $.", "$d y z U $.",
       "$d y z X $.", "$d y z ph $."]


def ustep():
    """Returns steps about the point U of the open interval."""
    return [
        ("uo", "eliooord", "",
         "|- ( U e. ( A (,) B ) -> ( A < U /\\ U < B ) )"),
        ("uo1", "syl", "u uo"),
        ("ux", "eliooxr", "",
         "|- ( U e. ( A (,) B ) -> ( A e. RR* /\\ B e. RR* ) )"),
        ("ux1", "syl", "u ux"),
        ("ur", "elioore", "", "|- ( U e. ( A (,) B ) -> U e. RR )"),
        ("ur1", "syl", "u ur"),
        ("urx", "rexrd", "ur1"),
        ("ux2", "sseldd", "s u"),
    ]


PA = "( ph /\\ y e. ( A (,) U ) )"
MON = dict(
    label="dvmonge0", lean="MonotoneOn.derivWithin__nonneg", module=SLOPE,
    text=("A weakly increasing real function has a nonnegative derivative "
          "at every point where it is differentiable.  Converse of "
          "~ dvge0 ."),
    hyps=FERM + [
        ("m", "|- ( ph -> A. y e. X A. z e. X\n      "
              "( y <_ z -> ( F ` y ) <_ ( F ` z ) ) )"),
    ],
    concl="|- ( ph -> 0 <_ ( ( RR _D F ) ` U ) )",
    dvlines=FDV,
    steps=ustep() + [
        ("bx", "simprd", "ux1"),
        ("ub", "simprd", "uo1"),
        ("ubl", "xrltled", "urx bx ub"),
        ("i1", "iooss2", "",
         "|- ( ( B e. RR* /\\ U <_ B ) -> ( A (,) U ) C_ ( A (,) B ) )"),
        ("i2", "syl2anc", "bx ubl i1"),
        ("i3", "sstrd", "i2 s"),
        ("yi", "simpr", "", f"|- ( {PA} -> y e. ( A (,) U ) )"),
        ("yo", "eliooord", "",
         "|- ( y e. ( A (,) U ) -> ( A < y /\\ y < U ) )"),
        ("yo1", "syl", "yi yo"),
        ("ylt", "simprd", "yo1"),
        ("yre", "elioore", "", "|- ( y e. ( A (,) U ) -> y e. RR )"),
        ("yre1", "syl", "yi yre"),
        ("url", "adantr", "ur1", f"|- ( {PA} -> U e. RR )"),
        ("yle", "ltled", "yre1 url ylt"),
        ("m1", "r19.21bi", "m"),
        ("i3l", "adantr", "i3", f"|- ( {PA} -> ( A (,) U ) C_ X )"),
        ("yx", "sseldd", "i3l yi"),
        ("m2", "syldan", "yx m1"),
        ("ux3", "adantr", "ux2", f"|- ( {PA} -> U e. X )"),
        ("sb0", "breq2", "", "|- ( z = U -> ( y <_ z <-> y <_ U ) )"),
        ("sb1", "fveq2", "", "|- ( z = U -> ( F ` z ) = ( F ` U ) )"),
        ("sb2", "breq2d", "sb1",
         "|- ( z = U -> ( ( F ` y ) <_ ( F ` z ) <-> "
         "( F ` y ) <_ ( F ` U ) ) )"),
        ("sb", "imbi12d", "sb0 sb2"),
        ("m3", "rspcdva", "sb m2 ux3"),
        ("m4", "mpd", "yle m3"),
        ("r", "ralrimiva", "m4"),
        ("q", "dvferm2", "a b u s d r"),
    ],
)

PB = "( ph /\\ y e. ( U (,) B ) )"
ANT = dict(
    label="dvantle0", lean="AntitoneOn.derivWithin__nonpos", module=SLOPE,
    text=("A weakly decreasing real function has a nonpositive derivative "
          "at every point where it is differentiable.  Converse of "
          "~ dvle0 ."),
    hyps=FERM + [
        ("m", "|- ( ph -> A. y e. X A. z e. X\n      "
              "( y <_ z -> ( F ` z ) <_ ( F ` y ) ) )"),
    ],
    concl="|- ( ph -> ( ( RR _D F ) ` U ) <_ 0 )",
    dvlines=FDV,
    steps=ustep() + [
        ("ax", "simpld", "ux1"),
        ("au", "simpld", "uo1"),
        ("ual", "xrltled", "ax urx au"),
        ("i1", "iooss1", "",
         "|- ( ( A e. RR* /\\ A <_ U ) -> ( U (,) B ) C_ ( A (,) B ) )"),
        ("i2", "syl2anc", "ax ual i1"),
        ("i3", "sstrd", "i2 s"),
        ("sa0", "breq1", "", "|- ( y = U -> ( y <_ z <-> U <_ z ) )"),
        ("sa1", "fveq2", "", "|- ( y = U -> ( F ` y ) = ( F ` U ) )"),
        ("sa2", "breq2d", "sa1",
         "|- ( y = U -> ( ( F ` z ) <_ ( F ` y ) <-> "
         "( F ` z ) <_ ( F ` U ) ) )"),
        ("sa3", "imbi12d", "sa0 sa2"),
        ("sa", "ralbidv", "sa3",
         "|- ( y = U -> ( A. z e. X ( y <_ z -> ( F ` z ) <_ ( F ` y ) ) "
         "<-> A. z e. X ( U <_ z -> ( F ` z ) <_ ( F ` U ) ) ) )"),
        ("m1", "rspcdva", "sa m ux2"),
        ("yi", "simpr", "", f"|- ( {PB} -> y e. ( U (,) B ) )"),
        ("yo", "eliooord", "",
         "|- ( y e. ( U (,) B ) -> ( U < y /\\ y < B ) )"),
        ("yo1", "syl", "yi yo"),
        ("ylt", "simpld", "yo1"),
        ("yre", "elioore", "", "|- ( y e. ( U (,) B ) -> y e. RR )"),
        ("yre1", "syl", "yi yre"),
        ("url", "adantr", "ur1", f"|- ( {PB} -> U e. RR )"),
        ("yle", "ltled", "url yre1 ylt"),
        ("i3l", "adantr", "i3", f"|- ( {PB} -> ( U (,) B ) C_ X )"),
        ("yx", "sseldd", "i3l yi"),
        ("m2", "adantr", "m1",
         f"|- ( {PB} -> A. z e. X ( U <_ z -> ( F ` z ) <_ ( F ` U ) ) )"),
        ("sb0", "breq2", "", "|- ( z = y -> ( U <_ z <-> U <_ y ) )"),
        ("sb1", "fveq2", "", "|- ( z = y -> ( F ` z ) = ( F ` y ) )"),
        ("sb2", "breq1d", "sb1",
         "|- ( z = y -> ( ( F ` z ) <_ ( F ` U ) <-> "
         "( F ` y ) <_ ( F ` U ) ) )"),
        ("sb", "imbi12d", "sb0 sb2"),
        ("m3", "rspcdva", "sb m2 yx"),
        ("m4", "mpd", "yle m3"),
        ("r", "ralrimiva", "m4"),
        ("q", "dvferm1", "a b u s d r"),
    ],
)


MN = "( M [,] N )"
MO = "( M (,) N )"
FA = f"( x e. {MO} |-> A )"
PO = f"( ph /\\ x e. {MO} )"



EQ = dict(
    label="dv11re", lean="eq__of__derivWithin__eq", module=MVB,
    text=("Two continuous real functions on a closed interval which have "
          "the same derivative on its interior and agree at its lower end "
          "are equal.  Real interval version of ~ dv11cn ."),
    hyps=[
        ("m", "|- ( ph -> M e. RR )"),
        ("n", "|- ( ph -> N e. RR )"),
        ("a", f"|- ( ph ->\n      ( x e. {MN} |-> A ) e. ( {MN} -cn-> RR ) )"),
        ("c", f"|- ( ph ->\n      ( x e. {MN} |-> C ) e. ( {MN} -cn-> RR ) )"),
        ("bv", f"|- ( {PO} -> B e. V )"),
        ("b", f"|- ( ph ->\n      ( RR _D {FA} ) = ( x e. {MO} |-> B ) )"),
        ("d", f"|- ( ph ->\n      ( RR _D ( x e. {MO} |-> C ) ) = "
              f"( x e. {MO} |-> B ) )"),
        ("y", f"|- ( ph -> Y e. {MN} )"),
        ("p", "|- ( x = M -> A = P )"),
        ("q", "|- ( x = M -> C = Q )"),
        ("e", "|- ( ph -> P = Q )"),
        ("r", "|- ( x = Y -> A = R )"),
        ("s", "|- ( x = Y -> C = S )"),
    ],
    concl="|- ( ph -> R = S )",
    dvlines=["$d x M $.", "$d x N $.", "$d x P $.", "$d x Q $.",
             "$d x R $.", "$d x S $.", "$d x V $.", "$d x Y $.",
             "$d x ph $."],
    steps=[
        ("yi0", "elicc2", "",
         f"|- ( ( M e. RR /\\ N e. RR ) -> ( Y e. {MN} <-> "
         "( Y e. RR /\\ M <_ Y /\\ Y <_ N ) ) )"),
        ("yi1", "syl2anc", "m n yi0"),
        ("yi", "mpbid", "y yi1"),
        ("yr", "simp1d", "yi"),
        ("my", "simp2d", "yi"),
        ("yn", "simp3d", "yi"),
        ("mn", "letrd", "m yr n my yn"),
        ("mx", "rexrd", "m"),
        ("nx", "rexrd", "n"),
        ("lb", "lbicc2", "",
         f"|- ( ( M e. RR* /\\ N e. RR* /\\ M <_ N ) -> M e. {MN} )"),
        ("mi", "syl3anc", "mx nx mn lb"),
        ("cf", "cncff", "",
         f"|- ( ( x e. {MN} |-> A ) e. ( {MN} -cn-> RR ) -> "
         f"( x e. {MN} |-> A ) : {MN} --> RR )"),
        ("ff", "syl", "a cf"),
        ("fe", "fvmptelcdm", "ff"),
        ("cf2", "cncff", "",
         f"|- ( ( x e. {MN} |-> C ) e. ( {MN} -cn-> RR ) -> "
         f"( x e. {MN} |-> C ) : {MN} --> RR )"),
        ("ff2", "syl", "c cf2"),
        ("fe2", "fvmptelcdm", "ff2"),
        ("ss", "ioossicc", "", f"|- {MO} C_ {MN}"),
        ("si", "sseli", "ss", f"|- ( x e. {MO} -> x e. {MN} )"),
        ("fo", "sylan2", "si fe"),
        ("fm", "fmpttd", "fo"),
        ("ir", "ioossre", "", f"|- {MO} C_ RR"),
        ("dfr", "dvfre", "",
         f"|- ( ( {FA} : {MO} --> RR /\\ {MO} C_ RR ) -> "
         f"( RR _D {FA} ) : dom ( RR _D {FA} ) --> RR )"),
        ("df", "sylancl", "fm ir dfr"),
        ("bva", "ralrimiva", "bv"),
        ("dm0", "dmmptg", "",
         f"|- ( A. x e. {MO} B e. V -> dom ( x e. {MO} |-> B ) = {MO} )"),
        ("dm1", "syl", "bva dm0"),
        ("dm2", "dmeqd", "b"),
        ("dm3", "eqtrd", "dm2 dm1"),
        ("fq", "feq12d", "b dm3",
         f"|- ( ph -> ( ( RR _D {FA} ) : dom ( RR _D {FA} ) --> RR <-> "
         f"( x e. {MO} |-> B ) : {MO} --> RR ) )"),
        ("bf", "mpbid", "df fq"),
        ("br", "fvmptelcdm", "bf"),
        ("bb", "leidd", "br"),
        ("l1", "dvle", "m n a b c d bb mi y my p q r s"),
        ("l2", "dvle", "m n c d a b bb mi y my q p s r"),
        ("fra", "ralrimiva", "fe"),
        ("fca", "ralrimiva", "fe2"),
        ("rs", "eleq1d", "r", "|- ( x = Y -> ( A e. RR <-> R e. RR ) )"),
        ("rr", "rspcdva", "rs fra y"),
        ("ps", "eleq1d", "p", "|- ( x = M -> ( A e. RR <-> P e. RR ) )"),
        ("pr", "rspcdva", "ps fra mi"),
        ("ss2", "eleq1d", "s", "|- ( x = Y -> ( C e. RR <-> S e. RR ) )"),
        ("sr", "rspcdva", "ss2 fca y"),
        ("qs", "eleq1d", "q", "|- ( x = M -> ( C e. RR <-> Q e. RR ) )"),
        ("qr", "rspcdva", "qs fca mi"),
        ("rp", "resubcld", "rr pr"),
        ("sq", "resubcld", "sr qr"),
        ("lt", "letri3d", "rp sq"),
        ("lj", "jca", "l1 l2"),
        ("eq1", "mpbird", "lj lt"),
        ("eq2", "oveq2d", "e", "|- ( ph -> ( S - P ) = ( S - Q ) )"),
        ("eq3", "eqtr4d", "eq1 eq2"),
        ("rc", "recnd", "rr"),
        ("sc", "recnd", "sr"),
        ("pc", "recnd", "pr"),
        ("qed", "subcan2d", "rc sc pc eq3"),
    ],
)

ALL = [LE0, MON, ANT, EQ]
