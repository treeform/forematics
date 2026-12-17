"""Compact sets in Hausdorff and regular spaces, normal and regular spaces,
from Mathlib.Topology.Separation.Hausdorff, Separation.Regular and
Separation.Basic."""
AUTHOR = "opus"
HAUS = "Mathlib.Topology.Separation.Hausdorff"
REG = "Mathlib.Topology.Separation.Regular"
SEPB = "Mathlib.Topology.Separation.Basic"
HX = ("1", "|- X = U. J")
HY = ("2", "|- Y = U. K")
DV = [
    "$d c d v w x y z J $.", "$d c d v w x y z S $.", "$d c d v w x y z T $.",
    "$d c d v w x y z U $.", "$d c d v w x y z X $.", "$d c d v w x y z A $.",
    "$d c d v w x y z $.",
]


def thm(label, lean, module, text, ante, concl, steps, hyps=(HX,), dv=None):
    """Packs one closed theorem."""
    t = dict(
        label=label, lean=lean, module=module, text=text, hyps=list(hyps),
        concl=f"|- ( {ante} -> {concl} )", steps=steps,
    )
    if dv:
        t["dvlines"] = dv
    return t


def cl(v):
    """Returns the closure of a set in ` J ` ."""
    return f"( ( cls ` J ) ` {v} )"


CMPS = "( S C_ X /\\ ( J |`t S ) e. Comp )"
CMPT = "( T C_ X /\\ ( J |`t T ) e. Comp )"
LOC = f"A. x e. S E. y e. J ( x e. y /\\ {cl('y')} C_ U )"
H = f"( J e. Top /\\ {CMPS} /\\ {LOC} )"
GOALZ = f"E. x e. J ( S C_ x /\\ {cl('x')} C_ U )"
C = f"{{ w e. J | {cl('w')} C_ U }}"
FD = f"( ~P {C} i^i Fin )"
K = f"( {H} /\\ ( d e. {FD} /\\ S C_ U. d ) )"
KW = f"( {K} /\\ v e. d )"
IW = f"U_ v e. d {cl('v')}"
cmpclsss = thm(
    "cmpclsss", None, SEPB,
    "If every point of a compact set ` S ` has an open neighborhood whose "
    "closure is included in ` U ` , then ` S ` has an open neighborhood "
    "whose closure is included in ` U ` .  This is the covering step in "
    "the proofs of \"IsCompact.exists__isOpen__closure__subset\" and "
    "\"SeparatedNhds.of__isCompact__isCompact\" in Mathlib.",
    H, GOALZ,
    [
        ("j", "simp1", "", f"|- ( {H} -> J e. Top )"),
        ("s", "simp2l", "", f"|- ( {H} -> S C_ X )"),
        ("c", "simp2r", "", f"|- ( {H} -> ( J |`t S ) e. Comp )"),
        ("a", "simp3", "", f"|- ( {H} -> {LOC} )"),
        ("cs0", "cmpsub", "1", "|- ( ( J e. Top /\\ S C_ X ) -> ( ( J |`t "
         "S ) e. Comp <-> A. c e. ~P J ( S C_ U. c -> E. d e. ( ~P c i^i "
         "Fin ) S C_ U. d ) ) )"),
        ("cs1", "syl2anc", "j s cs0"),
        ("cs2", "mpbid", "c cs1"),
        # The family C of open sets whose closure lies in U.
        ("r0", "ssrab2", "", f"|- {C} C_ J"),
        ("pw0", "elpw2g", "", f"|- ( J e. Top -> ( {C} e. ~P J <-> "
         f"{C} C_ J ) )"),
        ("pw1", "mpbiri", "r0 pw0"),
        ("pw", "syl", "j pw1"),
        ("e1", "unieq", "", f"|- ( c = {C} -> U. c = U. {C} )"),
        ("e2", "sseq2d", "e1", f"|- ( c = {C} -> ( S C_ U. c <-> "
         f"S C_ U. {C} ) )"),
        ("e3", "pweq", "", f"|- ( c = {C} -> ~P c = ~P {C} )"),
        ("e4", "ineq1d", "e3", f"|- ( c = {C} -> ( ~P c i^i Fin ) = "
         f"{FD} )"),
        ("e5", "rexeqdv", "e4", f"|- ( c = {C} -> ( E. d e. ( ~P c i^i "
         f"Fin ) S C_ U. d <-> E. d e. {FD} S C_ U. d ) )"),
        ("e6", "imbi12d", "e2 e5"),
        ("cs3", "rspcv", "e6", f"|- ( {C} e. ~P J -> ( A. c e. ~P J ( S C_ U. c -> "
         f"E. d e. ( ~P c i^i Fin ) S C_ U. d ) -> ( S C_ U. {C} -> "
         f"E. d e. {FD} S C_ U. d ) ) )"),
        ("cs4", "sylc", "pw cs2 cs3"),
        # S is covered by C.
        ("f2", "ancom", "", f"|- ( ( x e. y /\\ {cl('y')} C_ U ) <-> "
         f"( {cl('y')} C_ U /\\ x e. y ) )"),
        ("f2b", "rexbii", "f2", f"|- ( E. y e. J ( x e. y /\\ {cl('y')} C_ U ) "
         f"<-> E. y e. J ( {cl('y')} C_ U /\\ x e. y ) )"),
        ("f3e", "fveq2", "", f"|- ( w = y -> {cl('w')} = {cl('y')} )"),
        ("f3s", "sseq1d", "f3e", f"|- ( w = y -> ( {cl('w')} C_ U <-> "
         f"{cl('y')} C_ U ) )"),
        ("f3", "rexrab", "f3s", f"|- ( E. y e. {C} x e. y <-> E. y e. J "
         f"( {cl('y')} C_ U /\\ x e. y ) )"),
        ("f4", "eluni2", "", f"|- ( x e. U. {C} <-> E. y e. {C} x e. y )"),
        ("b1", "bitri", "f4 f3"),
        ("b2", "bitr4i", "b1 f2b"),
        ("b3", "biimpri", "b2"),
        ("f6", "ralimi", "b3", f"|- ( {LOC} -> A. x e. S x e. U. {C} )"),
        ("f7", "dfss3", "", f"|- ( S C_ U. {C} <-> A. x e. S x e. U. {C} )"),
        ("f8", "syl", "a f6"),
        ("f9", "sylibr", "f8 f7"),
        ("g", "mpd", "f9 cs4"),
        # A finite subcover d gives the open set U. d.
        ("kj", "adantr", "j", f"|- ( {K} -> J e. Top )"),
        ("kd", "simprl", "", f"|- ( {K} -> d e. {FD} )"),
        ("kd1", "elin", "", f"|- ( d e. {FD} <-> ( d e. ~P {C} /\\ "
         "d e. Fin ) )"),
        ("kd2", "sylib", "kd kd1"),
        ("kd3", "simpld", "kd2"),
        ("kd4", "elpwid", "kd3"),
        ("kf", "simprd", "kd2"),
        ("r0a", "a1i", "r0", f"|- ( {K} -> {C} C_ J )"),
        ("kdj", "sstrd", "kd4 r0a"),
        ("zo0", "uniopn", "", "|- ( ( J e. Top /\\ d C_ J ) -> U. d e. J )"),
        ("zo", "syl2anc", "kj kdj zo0"),
        ("ss", "simprr", "", f"|- ( {K} -> S C_ U. d )"),
        ("wc", "sselda", "kd4", f"|- ( {KW} -> v e. {C} )"),
        ("we1", "fveq2", "", f"|- ( w = v -> {cl('w')} = {cl('v')} )"),
        ("we2", "sseq1d", "we1", f"|- ( w = v -> ( {cl('w')} C_ U <-> "
         f"{cl('v')} C_ U ) )"),
        ("we3", "elrab", "we2", f"|- ( v e. {C} <-> ( v e. J /\\ "
         f"{cl('v')} C_ U ) )"),
        ("wr", "sylib", "wc we3"),
        ("wj", "simpld", "wr"),
        ("wu", "simprd", "wr"),
        ("wx0", "elssuni", "", "|- ( v e. J -> v C_ U. J )"),
        ("wx1", "syl", "wj wx0"),
        ("wx", "sseqtrrdi", "wx1 1"),
        ("kj2", "adantr", "kj", f"|- ( {KW} -> J e. Top )"),
        ("wcl0", "sscls", "1", f"|- ( ( J e. Top /\\ v C_ X ) -> v C_ "
         f"{cl('v')} )"),
        ("wcl", "syl2anc", "kj2 wx wcl0"),
        ("wcc0", "clscld", "1", f"|- ( ( J e. Top /\\ v C_ X ) -> "
         f"{cl('v')} e. ( Clsd ` J ) )"),
        ("wcc", "syl2anc", "kj2 wx wcc0"),
        ("ra1", "ralrimiva", "wcl"),
        ("ra2", "ralrimiva", "wcc"),
        ("ra3", "ralrimiva", "wu"),
        ("u1", "ss2iun", "", f"|- ( A. v e. d v C_ {cl('v')} -> "
         f"U_ v e. d v C_ {IW} )"),
        ("u1a", "syl", "ra1 u1"),
        ("u2", "uniiun", "", "|- U. d = U_ v e. d v"),
        ("u3", "eqsstrid", "u2 u1a"),
        ("cl0", "iuncld", "1", f"|- ( ( J e. Top /\\ d e. Fin /\\ A. v e. d "
         f"{cl('v')} e. ( Clsd ` J ) ) -> {IW} e. ( Clsd ` J ) )"),
        ("cl1", "syl3anc", "kj kf ra2 cl0"),
        ("cl2a", "clsss2", "1", f"|- ( ( {IW} e. ( Clsd ` J ) /\\ U. d C_ "
         f"{IW} ) -> {cl('U. d')} C_ {IW} )"),
        ("cl2", "syl2anc", "cl1 u3 cl2a"),
        ("cl3a", "iunss", "", f"|- ( {IW} C_ U <-> A. v e. d {cl('v')} "
         "C_ U )"),
        ("cl3", "sylibr", "ra3 cl3a"),
        ("cl4", "sstrd", "cl2 cl3"),
        ("s1", "sseq2", "", "|- ( x = U. d -> ( S C_ x <-> S C_ U. d ) )"),
        ("s2", "fveq2", "", f"|- ( x = U. d -> {cl('x')} = {cl('U. d')} )"),
        ("s3", "sseq1d", "s2", f"|- ( x = U. d -> ( {cl('x')} C_ U <-> "
         f"{cl('U. d')} C_ U ) )"),
        ("s4", "anbi12d", "s1 s3"),
        ("rs", "rspcev", "s4", f"|- ( ( U. d e. J /\\ ( S C_ U. d /\\ "
         f"{cl('U. d')} C_ U ) ) -> {GOALZ} )"),
        ("jc", "jca", "ss cl4"),
        ("ex", "syl2anc", "zo jc rs"),
        ("lim", "rexlimdvaa", "ex"),
        ("qed", "mpd", "g lim"),
    ],
    dv=DV,
)


def sep(t, x="x", y="y"):
    """Returns the separation of ` S ` and ` t ` by disjoint open sets."""
    return (f"E. {x} e. J E. {y} e. J ( S C_ {x} /\\ {t} C_ {y} /\\ "
            f"( {x} i^i {y} ) = (/) )")


def zsep(L, t, jt, tx):
    """Steps from an open ` x ` containing ` S ` whose closure misses ` t `
    to two disjoint open sets; the context ` L ` is
    ( ( ph /\\ x e. J ) /\\ ( S C_ x /\\ cl x C_ ( X \\ t ) ) )."""
    cx = cl("x")
    xt = f"( X \\ {t} )"
    y0 = f"( X \\ {cx} )"
    return [
        ("zx", "simplr", "", f"|- ( {L} -> x e. J )"),
        ("zs", "simprl", "", f"|- ( {L} -> S C_ x )"),
        ("zc", "simprr", "", f"|- ( {L} -> {cx} C_ {xt} )"),
        ("zxx0", "elssuni", "", "|- ( x e. J -> x C_ U. J )"),
        ("zxx1", "syl", "zx zxx0"),
        ("zxx", "sseqtrrdi", "zxx1 1"),
        ("zcc0", "clscld", "1", f"|- ( ( J e. Top /\\ x C_ X ) -> {cx} e. "
         "( Clsd ` J ) )"),
        ("zcc", "syl2anc", f"{jt} zxx zcc0"),
        ("zy0", "cldopn", "1", f"|- ( {cx} e. ( Clsd ` J ) -> {y0} e. J )"),
        ("zy", "syl", "zcc zy0"),
        ("zd0", "ssdifin0", "", f"|- ( {cx} C_ {xt} -> ( {cx} i^i {t} ) = "
         "(/) )"),
        ("zd1", "syl", "zc zd0"),
        ("zd2", "incom", "", f"|- ( {t} i^i {cx} ) = ( {cx} i^i {t} )"),
        ("zd", "eqtrid", "zd2 zd1"),
        ("zr0", "reldisj", "", f"|- ( {t} C_ X -> ( ( {t} i^i {cx} ) = (/) "
         f"<-> {t} C_ {y0} ) )"),
        ("zr1", "syl", f"{tx} zr0"),
        ("zty", "mpbid", "zd zr1"),
        ("zxc0", "sscls", "1", f"|- ( ( J e. Top /\\ x C_ X ) -> x C_ {cx} )"),
        ("zxc", "syl2anc", f"{jt} zxx zxc0"),
        ("zi0", "ssrind", "zxc", f"|- ( {L} -> ( x i^i {y0} ) C_ ( {cx} i^i "
         f"{y0} ) )"),
        ("zi1", "disjdif", "", f"|- ( {cx} i^i {y0} ) = (/)"),
        ("zi2", "a1i", "zi1", f"|- ( {L} -> ( {cx} i^i {y0} ) = (/) )"),
        ("zi3", "sseq0", "", f"|- ( ( ( x i^i {y0} ) C_ ( {cx} i^i {y0} ) "
         f"/\\ ( {cx} i^i {y0} ) = (/) ) -> ( x i^i {y0} ) = (/) )"),
        ("zi", "syl2anc", "zi0 zi2 zi3"),
        ("zj", "3jca", "zs zty zi"),
        ("zq1", "sseq2", "", f"|- ( y = {y0} -> ( {t} C_ y <-> {t} C_ "
         f"{y0} ) )"),
        ("zq2", "ineq2", "", f"|- ( y = {y0} -> ( x i^i y ) = ( x i^i "
         f"{y0} ) )"),
        ("zq3", "eqeq1d", "zq2", f"|- ( y = {y0} -> ( ( x i^i y ) = (/) <-> "
         f"( x i^i {y0} ) = (/) ) )"),
        ("zq4", "3anbi23d", "zq1 zq3", f"|- ( y = {y0} -> ( ( S C_ x /\\ "
         f"{t} C_ y /\\ ( x i^i y ) = (/) ) <-> ( S C_ x /\\ {t} C_ {y0} "
         f"/\\ ( x i^i {y0} ) = (/) ) ) )"),
        ("zq5", "rspcev", "zq4", f"|- ( ( {y0} e. J /\\ ( S C_ x /\\ {t} "
         f"C_ {y0} /\\ ( x i^i {y0} ) = (/) ) ) -> E. y e. J ( S C_ x /\\ "
         f"{t} C_ y /\\ ( x i^i y ) = (/) ) )"),
        ("zq", "syl2anc", "zy zj zq5"),
    ]


NS = "( ( nei ` J ) ` S )"
INT = "( ( int ` J ) ` U )"
RA = f"( J e. Reg /\\ {CMPS} /\\ U e. {NS} )"
regcmpcls = thm(
    "regcmpcls", "IsCompact.exists__isOpen__closure__subset", REG,
    "In a regular space, a neighborhood of a compact set contains the "
    "closure of an open set containing the compact set.  Compare "
    "~ regsep and ~ nrmsep3 .",
    RA, f"E. x e. J ( S C_ x /\\ {cl('x')} C_ U )",
    [
        ("r", "simp1", "", f"|- ( {RA} -> J e. Reg )"),
        ("t0", "regtop", "", "|- ( J e. Reg -> J e. Top )"),
        ("t", "syl", "r t0"),
        ("cs", "simp2", "", f"|- ( {RA} -> {CMPS} )"),
        ("s", "simp2l", "", f"|- ( {RA} -> S C_ X )"),
        ("n", "simp3", "", f"|- ( {RA} -> U e. {NS} )"),
        ("ux0", "neii1", "1", f"|- ( ( J e. Top /\\ U e. {NS} ) -> U C_ X )"),
        ("ux", "syl2anc", "t n ux0"),
        ("io0", "ntropn", "1", f"|- ( ( J e. Top /\\ U C_ X ) -> {INT} e. J )"),
        ("io", "syl2anc", "t ux io0"),
        ("si0", "neiint", "1", f"|- ( ( J e. Top /\\ S C_ X /\\ U C_ X ) -> "
         f"( U e. {NS} <-> S C_ {INT} ) )"),
        ("si1", "syl3anc", "t s ux si0"),
        ("si", "mpbid", "n si1"),
        ("is0", "ntrss2", "1", f"|- ( ( J e. Top /\\ U C_ X ) -> {INT} C_ U )"),
        ("is", "syl2anc", "t ux is0"),
        ("lx", "sselda", "si", f"|- ( ( {RA} /\\ x e. S ) -> x e. {INT} )"),
        ("lr", "adantr", "r", f"|- ( ( {RA} /\\ x e. S ) -> J e. Reg )"),
        ("lo", "adantr", "io", f"|- ( ( {RA} /\\ x e. S ) -> {INT} e. J )"),
        ("ls0", "regsep", "", f"|- ( ( J e. Reg /\\ {INT} e. J /\\ x e. "
         f"{INT} ) -> E. y e. J ( x e. y /\\ {cl('y')} C_ {INT} ) )"),
        ("ls", "syl3anc", "lr lo lx ls0"),
        ("la", "ralrimiva", "ls"),
        ("h0", "cmpclsss", "1", f"|- ( ( J e. Top /\\ {CMPS} /\\ A. x e. S "
         f"E. y e. J ( x e. y /\\ {cl('y')} C_ {INT} ) ) -> E. x e. J ( S "
         f"C_ x /\\ {cl('x')} C_ {INT} ) )"),
        ("h", "syl3anc", "t cs la h0"),
        ("m1", "sstr2", "", f"|- ( {cl('x')} C_ {INT} -> ( {INT} C_ U -> "
         f"{cl('x')} C_ U ) )"),
        ("m2", "com12", "m1"),
        ("m3", "syl", "is m2"),
        ("m4", "anim2d", "m3", f"|- ( {RA} -> ( ( S C_ x /\\ {cl('x')} C_ "
         f"{INT} ) -> ( S C_ x /\\ {cl('x')} C_ U ) ) )"),
        ("m5", "reximdv", "m4", f"|- ( {RA} -> ( E. x e. J ( S C_ x /\\ "
         f"{cl('x')} C_ {INT} ) -> E. x e. J ( S C_ x /\\ {cl('x')} C_ U ) ) )"),
        ("qed", "mpd", "h m5"),
    ],
    dv=DV,
)

DJ = "( S i^i T ) = (/)"
XT = "( X \\ T )"
RS = f"( J e. Reg /\\ {CMPS} /\\ ( T e. ( Clsd ` J ) /\\ {DJ} ) )"
LR = f"( ( {RS} /\\ x e. J ) /\\ ( S C_ x /\\ {cl('x')} C_ {XT} ) )"
regcmpsep = thm(
    "regcmpsep", "SeparatedNhds.of__isCompact__isClosed", REG,
    "In a regular space, a compact set and a disjoint closed set have "
    "disjoint open neighborhoods.  Compare ~ regsep2 and ~ nrmsep .",
    RS, sep("T"),
    [
        ("r", "simp1", "", f"|- ( {RS} -> J e. Reg )"),
        ("t0", "regtop", "", "|- ( J e. Reg -> J e. Top )"),
        ("t", "syl", "r t0"),
        ("cs", "simp2", "", f"|- ( {RS} -> {CMPS} )"),
        ("s", "simp2l", "", f"|- ( {RS} -> S C_ X )"),
        ("tc", "simp3l", "", f"|- ( {RS} -> T e. ( Clsd ` J ) )"),
        ("d", "simp3r", "", f"|- ( {RS} -> {DJ} )"),
        ("tx0", "cldss", "1", "|- ( T e. ( Clsd ` J ) -> T C_ X )"),
        ("tx", "syl", "tc tx0"),
        ("o0", "cldopn", "1", f"|- ( T e. ( Clsd ` J ) -> {XT} e. J )"),
        ("o", "syl", "tc o0"),
        ("sx0", "reldisj", "", f"|- ( S C_ X -> ( {DJ} <-> S C_ {XT} ) )"),
        ("sx1", "syl", "s sx0"),
        ("sx", "mpbid", "d sx1"),
        ("n0", "opnneiss", "", f"|- ( ( J e. Top /\\ {XT} e. J /\\ S C_ "
         f"{XT} ) -> {XT} e. {NS} )"),
        ("n", "syl3anc", "t o sx n0"),
        ("a0", "regcmpcls", "1", f"|- ( ( J e. Reg /\\ {CMPS} /\\ {XT} e. "
         f"{NS} ) -> E. x e. J ( S C_ x /\\ {cl('x')} C_ {XT} ) )"),
        ("a", "syl3anc", "r cs n a0"),
        ("jt", "ad2antrr", "t", f"|- ( {LR} -> J e. Top )"),
        ("tx2", "ad2antrr", "tx", f"|- ( {LR} -> T C_ X )"),
    ] + zsep(LR, "T", "jt", "tx2") + [
        ("e", "ex", "zq"),
        ("f", "reximdva", "e"),
        ("qed", "mpd", "a f"),
    ],
    dv=DV,
)

HS = f"( ( J e. Haus /\\ {CMPS} /\\ {CMPT} ) /\\ {DJ} )"
LH = f"( ( {HS} /\\ x e. J ) /\\ ( S C_ x /\\ {cl('x')} C_ {XT} ) )"
OV = f"{{ v e. J | E. w e. J ( x e. w /\\ {cl('w')} C_ ( X \\ v ) ) }}"
HSX = f"( {HS} /\\ x e. S )"
hauscmpsep = thm(
    "hauscmpsep", "SeparatedNhds.of__isCompact__isCompact", HAUS,
    "In a Hausdorff space, two disjoint compact sets have disjoint open "
    "neighborhoods.  Compare ~ hauscmplem and ~ hausnei .",
    HS, sep("T"),
    [
        ("h", "simpl1", "", f"|- ( {HS} -> J e. Haus )"),
        ("t0", "haustop", "", "|- ( J e. Haus -> J e. Top )"),
        ("t", "syl", "h t0"),
        ("cs", "simpl2", "", f"|- ( {HS} -> {CMPS} )"),
        ("s", "simpl2l", "", f"|- ( {HS} -> S C_ X )"),
        ("tx", "simpl3l", "", f"|- ( {HS} -> T C_ X )"),
        ("tc", "simpl3r", "", f"|- ( {HS} -> ( J |`t T ) e. Comp )"),
        ("d", "simpr", "", f"|- ( {HS} -> {DJ} )"),
        # Each point of S is separated from T.
        ("px", "sselda", "s", f"|- ( {HSX} -> x e. X )"),
        ("pd", "adantr", "d", f"|- ( {HSX} -> {DJ} )"),
        ("ps", "simpr", "", f"|- ( {HSX} -> x e. S )"),
        ("pn0", "disjel", "", f"|- ( ( {DJ} /\\ x e. S ) -> -. x e. T )"),
        ("pn", "syl2anc", "pd ps pn0"),
        ("pe0", "eldif", "", f"|- ( x e. {XT} <-> ( x e. X /\\ -. x e. T ) )"),
        ("pe", "sylanbrc", "px pn pe0"),
        ("ph", "adantr", "h", f"|- ( {HSX} -> J e. Haus )"),
        ("pt", "adantr", "tx", f"|- ( {HSX} -> T C_ X )"),
        ("pc", "adantr", "tc", f"|- ( {HSX} -> ( J |`t T ) e. Comp )"),
        ("po", "eqid", "", f"|- {OV} = {OV}"),
        ("pl", "hauscmplem", "1 po ph pt pc pe", f"|- ( {HSX} -> E. y e. J "
         f"( x e. y /\\ {cl('y')} C_ {XT} ) )"),
        ("la", "ralrimiva", "pl"),
        ("a0", "cmpclsss", "1", f"|- ( ( J e. Top /\\ {CMPS} /\\ A. x e. S "
         f"E. y e. J ( x e. y /\\ {cl('y')} C_ {XT} ) ) -> E. x e. J ( S "
         f"C_ x /\\ {cl('x')} C_ {XT} ) )"),
        ("a", "syl3anc", "t cs la a0"),
        ("jt", "ad2antrr", "t", f"|- ( {LH} -> J e. Top )"),
        ("tx2", "ad2antrr", "tx", f"|- ( {LH} -> T C_ X )"),
    ] + zsep(LH, "T", "jt", "tx2") + [
        ("e", "ex", "zq"),
        ("f", "reximdva", "e"),
        ("qed", "mpd", "a f"),
    ],
    dv=DV,
)

XS = "( X \\ S )"
HP = f"( J e. Haus /\\ {CMPS} /\\ A e. {XS} )"
hauscmpsepsn = thm(
    "hauscmpsepsn", "IsCompact.separation__of__notMem", HAUS,
    "In a Hausdorff space, a compact set and a point outside it have "
    "disjoint open neighborhoods.  Compare ~ hauscmplem and ~ regsep2 .",
    HP, f"E. x e. J E. y e. J ( S C_ x /\\ A e. y /\\ ( x i^i y ) = (/) )",
    [
        ("h", "simp1", "", f"|- ( {HP} -> J e. Haus )"),
        ("t0", "haustop", "", "|- ( J e. Haus -> J e. Top )"),
        ("t", "syl", "h t0"),
        ("cs", "simp2", "", f"|- ( {HP} -> {CMPS} )"),
        ("a", "simp3", "", f"|- ( {HP} -> A e. {XS} )"),
        ("ad", "eldif", "", f"|- ( A e. {XS} <-> ( A e. X /\\ -. A e. S ) )"),
        ("ab", "sylib", "a ad"),
        ("ax", "simpld", "ab"),
        ("an", "simprd", "ab"),
        ("sx", "snssd", "ax"),
        ("sc0", "cmprestsn", "", "|- ( J e. Top -> ( J |`t { A } ) e. Comp )"),
        ("sc", "syl", "t sc0"),
        ("st", "jca", "sx sc"),
        ("d0", "disjsn", "", "|- ( ( S i^i { A } ) = (/) <-> -. A e. S )"),
        ("d", "sylibr", "an d0"),
        ("j3", "3jca", "h cs st"),
        ("q0", "hauscmpsep", "1", f"|- ( ( ( J e. Haus /\\ {CMPS} /\\ ( {{ A }} "
         f"C_ X /\\ ( J |`t {{ A }} ) e. Comp ) ) /\\ ( S i^i {{ A }} ) = (/) ) "
         f"-> {sep('{ A }')} )"),
        ("q", "syl2anc", "j3 d q0"),
        ("b0", "snssg", "", "|- ( A e. X -> ( A e. y <-> { A } C_ y ) )"),
        ("b1", "syl", "ax b0"),
        ("b2", "3anbi2d", "b1", f"|- ( {HP} -> ( ( S C_ x /\\ A e. y /\\ "
         "( x i^i y ) = (/) ) <-> ( S C_ x /\\ { A } C_ y /\\ ( x i^i y ) "
         "= (/) ) ) )"),
        ("b3", "2rexbidv", "b2", f"|- ( {HP} -> ( E. x e. J E. y e. J ( S C_ x "
         f"/\\ A e. y /\\ ( x i^i y ) = (/) ) <-> {sep('{ A }')} ) )"),
        ("qed", "mpbird", "q b3"),
    ],
    dv=DV,
)

DV2 = DV + ["$d o p x c J $.", "$d o p X $.", "$d u v x y c d A $.",
            "$d u v J $.", "$d u v X $.", "$d o p $.", "$d u v $."]
CLJ = "( Clsd ` J )"
NRM3 = ("|- ( J e. Nrm <-> ( J e. Top /\\ A. c e. ( Clsd ` J ) A. d e. "
        "( Clsd ` J ) ( ( c i^i d ) = (/) -> E. x e. J E. y e. J ( c C_ x "
        "/\\ d C_ y /\\ ( x i^i y ) = (/) ) ) ) )")
GCD = "E. x e. J E. y e. J ( c C_ x /\\ d C_ y /\\ ( x i^i y ) = (/) )"
CMPC = "( c C_ X /\\ ( J |`t c ) e. Comp )"
CMPD = "( d C_ X /\\ ( J |`t d ) e. Comp )"


def cdsteps(Q, P):
    """Steps that give the closed sets ` c ` and ` d ` and their
    compactness in the context ` Q ` = ( P /\\ ( c e. Clsd /\\ d e. Clsd ) )."""
    return [
        ("qk", "simplr", "", f"|- ( {Q} -> J e. Comp )"),
        ("qc", "simprl", "", f"|- ( {Q} -> c e. {CLJ} )"),
        ("qd", "simprr", "", f"|- ( {Q} -> d e. {CLJ} )"),
        ("cx0", "cldss", "1", f"|- ( c e. {CLJ} -> c C_ X )"),
        ("cx", "syl", "qc cx0"),
        ("cc0", "cmpcld", "", f"|- ( ( J e. Comp /\\ c e. {CLJ} ) -> "
         "( J |`t c ) e. Comp )"),
        ("cc", "syl2anc", "qk qc cc0"),
        ("dx0", "cldss", "1", f"|- ( d e. {CLJ} -> d C_ X )"),
        ("dx", "syl", "qd dx0"),
        ("dc0", "cmpcld", "", f"|- ( ( J e. Comp /\\ d e. {CLJ} ) -> "
         "( J |`t d ) e. Comp )"),
        ("dc", "syl2anc", "qk qd dc0"),
        ("a1", "jca", "cx cc"),
        ("a2", "jca", "dx dc"),
    ]


PH = "( J e. Haus /\\ J e. Comp )"
QH = f"( {PH} /\\ ( c e. {CLJ} /\\ d e. {CLJ} ) )"
cmphausnrm = thm(
    "cmphausnrm", "NormalSpace.of__compactSpace__r1Space", REG,
    "A compact Hausdorff space is normal.  Mathlib states this for compact "
    "R_1 spaces, which include compact Hausdorff spaces.  Compare "
    "~ hauscmpsep .",
    PH, "J e. Nrm",
    [
        ("h", "simpl", "", f"|- ( {PH} -> J e. Haus )"),
        ("t0", "haustop", "", "|- ( J e. Haus -> J e. Top )"),
        ("t", "syl", "h t0"),
        ("qh", "simpll", "", f"|- ( {QH} -> J e. Haus )"),
    ] + cdsteps(QH, PH) + [
        ("j3", "3jca", "qh a1 a2"),
        ("q0", "hauscmpsep", "1", f"|- ( ( ( J e. Haus /\\ {CMPC} /\\ "
         f"{CMPD} ) /\\ ( c i^i d ) = (/) ) -> {GCD} )"),
        ("q1", "ex", "q0"),
        ("q2", "syl", "j3 q1"),
        ("r", "ralrimivva", "q2"),
        ("n", "isnrm3", "", NRM3),
        ("qed", "sylanbrc", "t r n"),
    ],
    dv=DV2,
)

PR = "( J e. Reg /\\ J e. Comp )"
QR = f"( {PR} /\\ ( c e. {CLJ} /\\ d e. {CLJ} ) )"
QR2 = f"( {QR} /\\ ( c i^i d ) = (/) )"
regcmpnrm = thm(
    "regcmpnrm", "NormalSpace.of__regularSpace__lindelofSpace", REG,
    "A compact regular space is normal.  Mathlib states this for regular "
    "Lindelof spaces, which include compact regular spaces.  Compare "
    "~ regcmpsep .",
    PR, "J e. Nrm",
    [
        ("h", "simpl", "", f"|- ( {PR} -> J e. Reg )"),
        ("t0", "regtop", "", "|- ( J e. Reg -> J e. Top )"),
        ("t", "syl", "h t0"),
        ("qh", "simpll", "", f"|- ( {QR} -> J e. Reg )"),
    ] + cdsteps(QR, PR) + [
        ("r2", "adantr", "qh", f"|- ( {QR2} -> J e. Reg )"),
        ("c2", "adantr", "a1", f"|- ( {QR2} -> {CMPC} )"),
        ("d2", "adantr", "qd", f"|- ( {QR2} -> d e. {CLJ} )"),
        ("j2", "simpr", "", f"|- ( {QR2} -> ( c i^i d ) = (/) )"),
        ("j", "jca", "d2 j2"),
        ("q0", "regcmpsep", "1", f"|- ( ( J e. Reg /\\ {CMPC} /\\ ( d e. "
         f"{CLJ} /\\ ( c i^i d ) = (/) ) ) -> {GCD} )"),
        ("q1", "syl3anc", "r2 c2 j q0"),
        ("q2", "ex", "q1"),
        ("r", "ralrimivva", "q2"),
        ("n", "isnrm3", "", NRM3),
        ("qed", "sylanbrc", "t r n"),
    ],
    dv=DV2,
)

QX = f"( {PH} /\\ ( c e. {CLJ} /\\ x e. X ) )"
QX2 = f"( {QX} /\\ -. x e. c )"
GOP = "E. o e. J E. p e. J ( c C_ o /\\ x e. p /\\ ( o i^i p ) = (/) )"
cmphausreg = thm(
    "cmphausreg", None, REG,
    "A compact Hausdorff space is regular.  In Mathlib this follows from "
    "the instances \"NormalSpace.of__compactSpace__r1Space\" and "
    "\"T4Space.t3Space\" .  Compare ~ hauscmpsepsn .",
    PH, "J e. Reg",
    [
        ("h", "simpl", "", f"|- ( {PH} -> J e. Haus )"),
        ("t0", "haustop", "", "|- ( J e. Haus -> J e. Top )"),
        ("t", "syl", "h t0"),
        ("tt0", "toptopon", "1", "|- ( J e. Top <-> J e. ( TopOn ` X ) )"),
        ("tt", "sylib", "t tt0"),
        ("ir0", "isreg2", "", f"|- ( J e. ( TopOn ` X ) -> ( J e. Reg <-> "
         f"A. c e. {CLJ} A. x e. X ( -. x e. c -> {GOP} ) ) )"),
        ("ir", "syl", "tt ir0"),
        ("qh", "simpll", "", f"|- ( {QX} -> J e. Haus )"),
        ("qk", "simplr", "", f"|- ( {QX} -> J e. Comp )"),
        ("qc", "simprl", "", f"|- ( {QX} -> c e. {CLJ} )"),
        ("qx", "simprr", "", f"|- ( {QX} -> x e. X )"),
        ("cx0", "cldss", "1", f"|- ( c e. {CLJ} -> c C_ X )"),
        ("cx", "syl", "qc cx0"),
        ("cc0", "cmpcld", "", f"|- ( ( J e. Comp /\\ c e. {CLJ} ) -> "
         "( J |`t c ) e. Comp )"),
        ("cc", "syl2anc", "qk qc cc0"),
        ("a1", "jca", "cx cc"),
        ("h2", "adantr", "qh", f"|- ( {QX2} -> J e. Haus )"),
        ("c2", "adantr", "a1", f"|- ( {QX2} -> {CMPC} )"),
        ("x2", "adantr", "qx", f"|- ( {QX2} -> x e. X )"),
        ("n2", "simpr", "", f"|- ( {QX2} -> -. x e. c )"),
        ("e0", "eldif", "", "|- ( x e. ( X \\ c ) <-> ( x e. X /\\ -. x e. "
         "c ) )"),
        ("e", "sylanbrc", "x2 n2 e0"),
        ("s0", "hauscmpsepsn", "1", f"|- ( ( J e. Haus /\\ {CMPC} /\\ x e. "
         f"( X \\ c ) ) -> {GOP} )"),
        ("s", "syl3anc", "h2 c2 e s0"),
        ("s1", "ex", "s"),
        ("r", "ralrimivva", "s1"),
        ("qed", "mpbird", "r ir"),
    ],
    dv=DV2,
)

PI = f"( ( J e. Comp /\\ K e. Haus /\\ F e. ( J Cn K ) ) /\\ A e. {CLJ} )"
FA = '( F " A )'
cmpimacld = thm(
    "cmpimacld", "Continuous.isClosedMap", HAUS,
    "A continuous function from a compact space to a Hausdorff space maps "
    "closed sets to closed sets.  Compare ~ cmphaushmeo .",
    PI, f"{FA} e. ( Clsd ` K )",
    [
        ("jc", "simpl1", "", f"|- ( {PI} -> J e. Comp )"),
        ("kh", "simpl2", "", f"|- ( {PI} -> K e. Haus )"),
        ("f", "simpl3", "", f"|- ( {PI} -> F e. ( J Cn K ) )"),
        ("a", "simpr", "", f"|- ( {PI} -> A e. {CLJ} )"),
        ("c0", "cmpcld", "", f"|- ( ( J e. Comp /\\ A e. {CLJ} ) -> "
         "( J |`t A ) e. Comp )"),
        ("c", "syl2anc", "jc a c0"),
        ("i0", "imacmp", "", f"|- ( ( F e. ( J Cn K ) /\\ ( J |`t A ) e. "
         f"Comp ) -> ( K |`t {FA} ) e. Comp )"),
        ("i", "syl2anc", "f c i0"),
        ("g0", "cnf", "1 2", "|- ( F e. ( J Cn K ) -> F : X --> Y )"),
        ("g1", "syl", "f g0"),
        ("g2", "frnd", "g1"),
        ("g3", "imassrn", "", f"|- {FA} C_ ran F"),
        ("g", "sstrid", "g3 g2"),
        ("q0", "hauscmp", "2", f"|- ( ( K e. Haus /\\ {FA} C_ Y /\\ ( K |`t "
         f"{FA} ) e. Comp ) -> {FA} e. ( Clsd ` K ) )"),
        ("qed", "syl3anc", "kh g i q0"),
    ],
    hyps=[HX, HY],
)

PV = ("( ( J e. Comp /\\ K e. Haus /\\ F e. ( J Cn K ) ) /\\ ( S C_ Y /\\ "
      "( K |`t S ) e. Comp ) )")
FS = "( `' F \" S )"
cmpcnvimacmp = thm(
    "cmpcnvimacmp", "IsCompact.preimage__continuous", HAUS,
    "The preimage of a compact set under a continuous function from a "
    "compact space to a Hausdorff space is compact.  Compare ~ imacmp .",
    PV, f"( J |`t {FS} ) e. Comp",
    [
        ("jc", "simpl1", "", f"|- ( {PV} -> J e. Comp )"),
        ("kh", "simpl2", "", f"|- ( {PV} -> K e. Haus )"),
        ("f", "simpl3", "", f"|- ( {PV} -> F e. ( J Cn K ) )"),
        ("s", "simprl", "", f"|- ( {PV} -> S C_ Y )"),
        ("sc", "simprr", "", f"|- ( {PV} -> ( K |`t S ) e. Comp )"),
        ("c0", "hauscmp", "2", "|- ( ( K e. Haus /\\ S C_ Y /\\ ( K |`t S ) "
         "e. Comp ) -> S e. ( Clsd ` K ) )"),
        ("c", "syl3anc", "kh s sc c0"),
        ("p0", "cnclima", "", f"|- ( ( F e. ( J Cn K ) /\\ S e. ( Clsd ` K "
         f") ) -> {FS} e. {CLJ} )"),
        ("p", "syl2anc", "f c p0"),
        ("q0", "cmpcld", "", f"|- ( ( J e. Comp /\\ {FS} e. {CLJ} ) -> "
         f"( J |`t {FS} ) e. Comp )"),
        ("qed", "syl2anc", "jc p q0"),
    ],
    hyps=[HY],
)

CS = cl("S")
FCS = f'( F " {CS} )'
FS2 = '( F " S )'
KFS = f"( ( cls ` K ) ` {FS2} )"
PC = (f"( ( K e. Haus /\\ F e. ( J Cn K ) ) /\\ ( S C_ X /\\ ( J |`t {CS} ) "
      "e. Comp ) )")
hausclsima = thm(
    "hausclsima", "image__closure__of__isCompact", HAUS,
    "If the closure of a set is compact and ` F ` is a continuous function "
    "into a Hausdorff space, then the image of the closure is the closure "
    "of the image.  Mathlib only asks ` F ` to be continuous on the "
    "closure.  Compare ~ cnclsi .",
    PC, f"{FCS} = {KFS}",
    [
        ("kh", "simpll", "", f"|- ( {PC} -> K e. Haus )"),
        ("f", "simplr", "", f"|- ( {PC} -> F e. ( J Cn K ) )"),
        ("s", "simprl", "", f"|- ( {PC} -> S C_ X )"),
        ("c", "simprr", "", f"|- ( {PC} -> ( J |`t {CS} ) e. Comp )"),
        ("a0", "cnclsi", "1", f"|- ( ( F e. ( J Cn K ) /\\ S C_ X ) -> "
         f"{FCS} C_ {KFS} )"),
        ("a", "syl2anc", "f s a0"),
        ("i0", "imacmp", "", f"|- ( ( F e. ( J Cn K ) /\\ ( J |`t {CS} ) e. "
         f"Comp ) -> ( K |`t {FCS} ) e. Comp )"),
        ("i", "syl2anc", "f c i0"),
        ("g0", "cnf", "1 2", "|- ( F e. ( J Cn K ) -> F : X --> Y )"),
        ("g1", "syl", "f g0"),
        ("g2", "frnd", "g1"),
        ("g3", "imassrn", "", f"|- {FCS} C_ ran F"),
        ("g", "sstrid", "g3 g2"),
        ("k0", "hauscmp", "2", f"|- ( ( K e. Haus /\\ {FCS} C_ Y /\\ ( K |`t "
         f"{FCS} ) e. Comp ) -> {FCS} e. ( Clsd ` K ) )"),
        ("k", "syl3anc", "kh g i k0"),
        ("jt0", "cntop1", "", "|- ( F e. ( J Cn K ) -> J e. Top )"),
        ("jt", "syl", "f jt0"),
        ("sc0", "sscls", "1", f"|- ( ( J e. Top /\\ S C_ X ) -> S C_ {CS} )"),
        ("sc", "syl2anc", "jt s sc0"),
        ("m0", "imass2", "", f"|- ( S C_ {CS} -> {FS2} C_ {FCS} )"),
        ("m", "syl", "sc m0"),
        ("b0", "clsss2", "2", f"|- ( ( {FCS} e. ( Clsd ` K ) /\\ {FS2} C_ "
         f"{FCS} ) -> {KFS} C_ {FCS} )"),
        ("b", "syl2anc", "k m b0"),
        ("qed", "eqssd", "a b"),
    ],
    hyps=[HX, HY],
)

PK = f"( J e. Haus /\\ {CMPT} /\\ S C_ T )"
hausclscmp = thm(
    "hausclscmp", "IsCompact.closure__of__subset", SEPB,
    "In a Hausdorff space, the closure of a subset of a compact set is "
    "compact.  Mathlib states this for R_1 spaces.  Compare ~ cmpcldss .",
    PK, f"( J |`t {CS} ) e. Comp",
    [
        ("h", "simp1", "", f"|- ( {PK} -> J e. Haus )"),
        ("tx", "simp2l", "", f"|- ( {PK} -> T C_ X )"),
        ("tc", "simp2r", "", f"|- ( {PK} -> ( J |`t T ) e. Comp )"),
        ("st", "simp3", "", f"|- ( {PK} -> S C_ T )"),
        ("t0", "haustop", "", "|- ( J e. Haus -> J e. Top )"),
        ("jt", "syl", "h t0"),
        ("tl0", "hauscmp", "1", f"|- ( ( J e. Haus /\\ T C_ X /\\ ( J |`t T "
         f") e. Comp ) -> T e. {CLJ} )"),
        ("tl", "syl3anc", "h tx tc tl0"),
        ("sx", "sstrd", "st tx"),
        ("cc0", "clscld", "1", f"|- ( ( J e. Top /\\ S C_ X ) -> {CS} e. "
         f"{CLJ} )"),
        ("cc", "syl2anc", "jt sx cc0"),
        ("cs0", "clsss2", "1", f"|- ( ( T e. {CLJ} /\\ S C_ T ) -> {CS} C_ "
         "T )"),
        ("cs", "syl2anc", "tl st cs0"),
        ("q1", "3jca", "tx tc cc"),
        ("q0", "cmpcldss", "1", f"|- ( ( ( T C_ X /\\ ( J |`t T ) e. Comp "
         f"/\\ {CS} e. {CLJ} ) /\\ {CS} C_ T ) -> ( J |`t {CS} ) e. Comp )"),
        ("qed", "syl2anc", "q1 cs q0"),
    ],
)

KK = "( J |`t A )"
CK = f"( Clsd ` {KK} )"
PN = f"( J e. Nrm /\\ A e. {CLJ} )"
QN = f"( {PN} /\\ ( c e. {CK} /\\ d e. {CK} ) )"
QN2 = f"( {QN} /\\ ( c i^i d ) = (/) )"
CUV = "( c C_ u /\\ d C_ v /\\ ( u i^i v ) = (/) )"
QN3 = f"( {QN2} /\\ ( u e. J /\\ v e. J ) )"
QN4 = f"( {QN3} /\\ {CUV} )"
GK = (f"E. x e. {KK} E. y e. {KK} ( c C_ x /\\ d C_ y /\\ ( x i^i y ) = "
      "(/) )")
UA = "( u i^i A )"
VA = "( v i^i A )"
nrmrestcld = thm(
    "nrmrestcld", None, REG,
    "A closed subspace of a normal space is normal.  In Mathlib this is "
    "\"Topology.IsClosedEmbedding.normalSpace\" applied to "
    "\"IsClosed.isClosedEmbedding__subtypeVal\" .  Compare ~ cnrmi .",
    PN, f"{KK} e. Nrm",
    [
        ("n", "simpl", "", f"|- ( {PN} -> J e. Nrm )"),
        ("a", "simpr", "", f"|- ( {PN} -> A e. {CLJ} )"),
        ("jt0", "nrmtop", "", "|- ( J e. Nrm -> J e. Top )"),
        ("jt", "syl", "n jt0"),
        ("av", "elexd", "a"),
        ("kt0", "resttop", "", f"|- ( ( J e. Top /\\ A e. _V ) -> {KK} e. "
         "Top )"),
        ("kt", "syl2anc", "jt av kt0"),
        ("ax0", "cldss", "1", f"|- ( A e. {CLJ} -> A C_ X )"),
        ("ax", "syl", "a ax0"),
        ("ku0", "restuni", "1", f"|- ( ( J e. Top /\\ A C_ X ) -> A = U. "
         f"{KK} )"),
        ("ku", "syl2anc", "jt ax ku0"),
        ("qn", "simpll", "", f"|- ( {QN} -> J e. Nrm )"),
        ("qa", "simplr", "", f"|- ( {QN} -> A e. {CLJ} )"),
        ("qc", "simprl", "", f"|- ( {QN} -> c e. {CK} )"),
        ("qd", "simprr", "", f"|- ( {QN} -> d e. {CK} )"),
        ("cj0", "restcldr", "", f"|- ( ( A e. {CLJ} /\\ c e. {CK} ) -> "
         f"c e. {CLJ} )"),
        ("cj", "syl2anc", "qa qc cj0"),
        ("dj0", "restcldr", "", f"|- ( ( A e. {CLJ} /\\ d e. {CK} ) -> "
         f"d e. {CLJ} )"),
        ("dj", "syl2anc", "qa qd dj0"),
        ("ke", "eqid", "", f"|- U. {KK} = U. {KK}"),
        ("cu0", "cldss", "ke", f"|- ( c e. {CK} -> c C_ U. {KK} )"),
        ("cu1", "syl", "qc cu0"),
        ("kuq", "adantr", "ku", f"|- ( {QN} -> A = U. {KK} )"),
        ("ca", "sseqtrrd", "cu1 kuq"),
        ("du0", "cldss", "ke", f"|- ( d e. {CK} -> d C_ U. {KK} )"),
        ("du1", "syl", "qd du0"),
        ("da", "sseqtrrd", "du1 kuq"),
        ("n2", "adantr", "qn", f"|- ( {QN2} -> J e. Nrm )"),
        ("cj2", "adantr", "cj", f"|- ( {QN2} -> c e. {CLJ} )"),
        ("dj2", "adantr", "dj", f"|- ( {QN2} -> d e. {CLJ} )"),
        ("ds", "simpr", "", f"|- ( {QN2} -> ( c i^i d ) = (/) )"),
        ("t3", "3jca", "cj2 dj2 ds"),
        ("s0", "nrmsep", "", f"|- ( ( J e. Nrm /\\ ( c e. {CLJ} /\\ d e. "
         f"{CLJ} /\\ ( c i^i d ) = (/) ) ) -> E. u e. J E. v e. J {CUV} )"),
        ("s", "syl2anc", "n2 t3 s0"),
        ("q4n", "ad3antrrr", "qn", f"|- ( {QN4} -> J e. Nrm )"),
        ("q4a", "ad3antrrr", "qa", f"|- ( {QN4} -> A e. {CLJ} )"),
        ("q4c", "ad3antrrr", "ca", f"|- ( {QN4} -> c C_ A )"),
        ("q4d", "ad3antrrr", "da", f"|- ( {QN4} -> d C_ A )"),
        ("q4u", "simplrl", "", f"|- ( {QN4} -> u e. J )"),
        ("q4v", "simplrr", "", f"|- ( {QN4} -> v e. J )"),
        ("cu", "simpr1", "", f"|- ( {QN4} -> c C_ u )"),
        ("dv", "simpr2", "", f"|- ( {QN4} -> d C_ v )"),
        ("uv", "simpr3", "", f"|- ( {QN4} -> ( u i^i v ) = (/) )"),
        ("ui0", "elrestr", "", f"|- ( ( J e. Nrm /\\ A e. {CLJ} /\\ u e. J ) "
         f"-> {UA} e. {KK} )"),
        ("ui", "syl3anc", "q4n q4a q4u ui0"),
        ("vi0", "elrestr", "", f"|- ( ( J e. Nrm /\\ A e. {CLJ} /\\ v e. J ) "
         f"-> {VA} e. {KK} )"),
        ("vi", "syl3anc", "q4n q4a q4v vi0"),
        ("cs", "ssind", "cu q4c"),
        ("dss", "ssind", "dv q4d"),
        ("i1", "inss1", "", f"|- {UA} C_ u"),
        ("i2", "inss1", "", f"|- {VA} C_ v"),
        ("i0", "ss2in", "", f"|- ( ( {UA} C_ u /\\ {VA} C_ v ) -> ( {UA} "
         f"i^i {VA} ) C_ ( u i^i v ) )"),
        ("i3", "mp2an", "i1 i2 i0"),
        ("i4", "sseq0", "", f"|- ( ( ( {UA} i^i {VA} ) C_ ( u i^i v ) /\\ "
         f"( u i^i v ) = (/) ) -> ( {UA} i^i {VA} ) = (/) )"),
        ("i", "sylancr", "i3 uv i4"),
        ("j", "3jca", "cs dss i"),
        ("h1", "sseq2", "", f"|- ( x = {UA} -> ( c C_ x <-> c C_ {UA} ) )"),
        ("h2", "ineq1", "", f"|- ( x = {UA} -> ( x i^i y ) = ( {UA} i^i "
         "y ) )"),
        ("h3", "eqeq1d", "h2", f"|- ( x = {UA} -> ( ( x i^i y ) = (/) <-> "
         f"( {UA} i^i y ) = (/) ) )"),
        ("h4", "3anbi13d", "h1 h3", f"|- ( x = {UA} -> ( ( c C_ x /\\ d C_ "
         f"y /\\ ( x i^i y ) = (/) ) <-> ( c C_ {UA} /\\ d C_ y /\\ ( {UA} "
         "i^i y ) = (/) ) ) )"),
        ("h5", "sseq2", "", f"|- ( y = {VA} -> ( d C_ y <-> d C_ {VA} ) )"),
        ("h6", "ineq2", "", f"|- ( y = {VA} -> ( {UA} i^i y ) = ( {UA} i^i "
         f"{VA} ) )"),
        ("h7", "eqeq1d", "h6", f"|- ( y = {VA} -> ( ( {UA} i^i y ) = (/) "
         f"<-> ( {UA} i^i {VA} ) = (/) ) )"),
        ("h8", "3anbi23d", "h5 h7", f"|- ( y = {VA} -> ( ( c C_ {UA} /\\ d "
         f"C_ y /\\ ( {UA} i^i y ) = (/) ) <-> ( c C_ {UA} /\\ d C_ {VA} "
         f"/\\ ( {UA} i^i {VA} ) = (/) ) ) )"),
        ("rs", "rspc2ev", "h4 h8", f"|- ( ( {UA} e. {KK} /\\ {VA} e. {KK} "
         f"/\\ ( c C_ {UA} /\\ d C_ {VA} /\\ ( {UA} i^i {VA} ) = (/) ) ) -> "
         f"{GK} )"),
        ("g", "syl3anc", "ui vi j rs"),
        ("g1", "ex", "g"),
        ("g2", "rexlimdvva", "g1"),
        ("g3", "mpd", "s g2"),
        ("g4", "ex", "g3"),
        ("r", "ralrimivva", "g4"),
        ("n3", "isnrm3", "", f"|- ( {KK} e. Nrm <-> ( {KK} e. Top /\\ A. c "
         f"e. {CK} A. d e. {CK} ( ( c i^i d ) = (/) -> {GK} ) ) )"),
        ("qed", "sylanbrc", "kt r n3"),
    ],
    dv=DV2,
)

B = "( A i^i X )"
KB = f"( J |`t {B} )"
PG = "( J e. Reg /\\ A e. V )"
QG = f"( {PG} /\\ ( x e. {KB} /\\ y e. x ) )"
QG2 = f"( {QG} /\\ ( u e. J /\\ x = ( u i^i {B} ) ) )"
QG3 = f"( {QG2} /\\ ( w e. J /\\ ( y e. w /\\ {cl('w')} C_ u ) ) )"
WB = f"( w i^i {B} )"
KCL = f"( ( cls ` {KB} ) ` {WB} )"
GZ = f"E. z e. {KB} ( y e. z /\\ ( ( cls ` {KB} ) ` z ) C_ x )"
regrest = thm(
    "regrest", None, REG,
    "A subspace of a regular space is regular.  In Mathlib this is the "
    "instance for subtypes, proved with \"Topology.IsInducing.regularSpace\" "
    ".  Compare ~ resthaus .",
    PG, "( J |`t A ) e. Reg",
    [
        ("r", "simpl", "", f"|- ( {PG} -> J e. Reg )"),
        ("a", "simpr", "", f"|- ( {PG} -> A e. V )"),
        ("jt0", "regtop", "", "|- ( J e. Reg -> J e. Top )"),
        ("jt", "syl", "r jt0"),
        ("e", "restin", "1", f"|- ( {PG} -> ( J |`t A ) = {KB} )"),
        ("bx", "inss2", "", f"|- {B} C_ X"),
        ("bv0", "inex1g", "", f"|- ( A e. V -> {B} e. _V )"),
        ("bv", "syl", "a bv0"),
        ("kt0", "resttop", "", f"|- ( ( J e. Top /\\ {B} e. _V ) -> {KB} e. "
         "Top )"),
        ("kt", "syl2anc", "jt bv kt0"),
        ("qx", "simprl", "", f"|- ( {QG} -> x e. {KB} )"),
        ("qy", "simprr", "", f"|- ( {QG} -> y e. x )"),
        ("qr", "adantr", "r", f"|- ( {QG} -> J e. Reg )"),
        ("qb", "adantr", "bv", f"|- ( {QG} -> {B} e. _V )"),
        ("el0", "elrest", "", f"|- ( ( J e. Reg /\\ {B} e. _V ) -> ( x e. "
         f"{KB} <-> E. u e. J x = ( u i^i {B} ) ) )"),
        ("el1", "syl2anc", "qr qb el0"),
        ("el", "mpbid", "qx el1"),
        ("u2", "simprl", "", f"|- ( {QG2} -> u e. J )"),
        ("xe", "simprr", "", f"|- ( {QG2} -> x = ( u i^i {B} ) )"),
        ("y2", "adantr", "qy", f"|- ( {QG2} -> y e. x )"),
        ("yu0", "eleqtrd", "y2 xe"),
        ("yu1", "elin", "", f"|- ( y e. ( u i^i {B} ) <-> ( y e. u /\\ "
         f"y e. {B} ) )"),
        ("yu2", "sylib", "yu0 yu1"),
        ("yu", "simpld", "yu2"),
        ("yb", "simprd", "yu2"),
        ("r2", "ad2antrr", "r", f"|- ( {QG2} -> J e. Reg )"),
        ("rs0", "regsep", "", f"|- ( ( J e. Reg /\\ u e. J /\\ y e. u ) -> "
         f"E. w e. J ( y e. w /\\ {cl('w')} C_ u ) )"),
        ("rs", "syl3anc", "r2 u2 yu rs0"),
        ("w3", "simprl", "", f"|- ( {QG3} -> w e. J )"),
        ("yw", "simprrl", "", f"|- ( {QG3} -> y e. w )"),
        ("wu", "simprrr", "", f"|- ( {QG3} -> {cl('w')} C_ u )"),
        ("r3", "adantr", "r2", f"|- ( {QG3} -> J e. Reg )"),
        ("jt3", "ad3antrrr", "jt", f"|- ( {QG3} -> J e. Top )"),
        ("bv3", "ad3antrrr", "bv", f"|- ( {QG3} -> {B} e. _V )"),
        ("yb3", "adantr", "yb", f"|- ( {QG3} -> y e. {B} )"),
        ("xe3", "adantr", "xe", f"|- ( {QG3} -> x = ( u i^i {B} ) )"),
        ("z0", "elrestr", "", f"|- ( ( J e. Reg /\\ {B} e. _V /\\ w e. J ) "
         f"-> {WB} e. {KB} )"),
        ("z", "syl3anc", "r3 bv3 w3 z0"),
        ("yz0", "elin", "", f"|- ( y e. {WB} <-> ( y e. w /\\ y e. {B} ) )"),
        ("yz", "sylanbrc", "yw yb3 yz0"),
        ("wx0", "elssuni", "", "|- ( w e. J -> w C_ U. J )"),
        ("wx1", "syl", "w3 wx0"),
        ("wx", "sseqtrrdi", "wx1 1"),
        ("bxa", "a1i", "bx", f"|- ( {QG3} -> {B} C_ X )"),
        ("wb0", "inss2", "", f"|- {WB} C_ {B}"),
        ("wb", "a1i", "wb0", f"|- ( {QG3} -> {WB} C_ {B} )"),
        ("ke", "eqid", "", f"|- {KB} = {KB}"),
        ("c0", "restcls", "1 ke", f"|- ( ( J e. Top /\\ {B} C_ X /\\ {WB} "
         f"C_ {B} ) -> {KCL} = ( {cl(WB)} i^i {B} ) )"),
        ("c1", "syl3anc", "jt3 bxa wb c0"),
        ("ww0", "inss1", "", f"|- {WB} C_ w"),
        ("ww", "a1i", "ww0", f"|- ( {QG3} -> {WB} C_ w )"),
        ("c2a", "clsss", "1", f"|- ( ( J e. Top /\\ w C_ X /\\ {WB} C_ w ) "
         f"-> {cl(WB)} C_ {cl('w')} )"),
        ("c2", "syl3anc", "jt3 wx ww c2a"),
        ("c3", "sstrd", "c2 wu"),
        ("c4", "ssrind", "c3", f"|- ( {QG3} -> ( {cl(WB)} i^i {B} ) C_ ( u "
         f"i^i {B} ) )"),
        ("c5", "eqsstrd", "c1 c4"),
        ("c6", "sseqtrrd", "c5 xe3"),
        ("j", "jca", "yz c6"),
        ("h1", "eleq2", "", f"|- ( z = {WB} -> ( y e. z <-> y e. {WB} ) )"),
        ("h2", "fveq2", "", f"|- ( z = {WB} -> ( ( cls ` {KB} ) ` z ) = "
         f"{KCL} )"),
        ("h3", "sseq1d", "h2", f"|- ( z = {WB} -> ( ( ( cls ` {KB} ) ` z ) "
         f"C_ x <-> {KCL} C_ x ) )"),
        ("h4", "anbi12d", "h1 h3"),
        ("h5", "rspcev", "h4", f"|- ( ( {WB} e. {KB} /\\ ( y e. {WB} /\\ "
         f"{KCL} C_ x ) ) -> {GZ} )"),
        ("g", "syl2anc", "z j h5"),
        ("g1", "rexlimdvaa", "g"),
        ("g2", "mpd", "rs g1"),
        ("g3", "rexlimdvaa", "g2"),
        ("g4", "mpd", "el g3"),
        ("rr", "ralrimivva", "g4"),
        ("ir", "isreg", "", f"|- ( {KB} e. Reg <-> ( {KB} e. Top /\\ A. x e. "
         f"{KB} A. y e. x {GZ} ) )"),
        ("q", "sylanbrc", "kt rr ir"),
        ("e2", "eqcomd", "e"),
        ("qed", "eqeltrrd", "e2 q"),
    ],
    dv=DV2 + ["$d u w x y z V $.", "$d u w x y z $."],
)

ALL = [cmpclsss, regcmpcls, regcmpsep, hauscmpsep, hauscmpsepsn,
       cmphausnrm, regcmpnrm, cmphausreg, cmpimacld, cmpcnvimacmp,
       hausclsima, hausclscmp, nrmrestcld, regrest]
