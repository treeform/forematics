"""Open and closed maps, embeddings and homeomorphisms, second pass.

An open map F from J to K is written as a hypothesis "( ph /\\ x e. J )
implies ( F image x ) e. K", as in qtopomap, and a closed map likewise with
closed sets as in qtopcmap.  Mathlib's embedding F of J into K is a
homeomorphism onto the range, F e. ( J Homeo ( K |`t ran F ) ).
"""
AUTHOR = "opus"
MAPS = "Mathlib.Topology.Maps.Basic"
HDEFS = "Mathlib.Topology.Homeomorph.Defs"
HLEMS = "Mathlib.Topology.Homeomorph.Lemmas"
HAUS = "Mathlib.Topology.Separation.Hausdorff"
SEPB = "Mathlib.Topology.Separation.Basic"
REG = "Mathlib.Topology.Separation.Regular"
CONS = "Mathlib.Topology.Constructions"
HX = ("1", "|- X = U. J")
HY = ("2", "|- Y = U. K")
CJ = "( Clsd ` J )"
CK = "( Clsd ` K )"
CL = "( Clsd ` L )"


def thm(label, lean, module, text, hyps, concl, steps, dv=None):
    """Packs one theorem."""
    t = dict(label=label, lean=lean, module=module, text=text,
             hyps=list(hyps), concl=concl, steps=steps)
    if dv:
        t["dvlines"] = dv
    return t


def dvs(v, *ws):
    """Distinct variable lines for the bound variable v."""
    return [f"$d {v} {w} $." for w in ws]


def comp(label, lean, text, ja, ka, la):
    """The composite of two open (or closed) maps is open (or closed)."""
    gy = f"( G \" y ) e. {la}"
    gfx = f"( G \" ( F \" x ) ) e. {la}"
    ra = f"A. y e. {ka} {gy}"
    return thm(
        label, lean, MAPS, text,
        [("1", f"|- ( ( ph /\\ x e. {ja} ) -> ( F \" x ) e. {ka} )"),
         ("2", f"|- ( ( ph /\\ y e. {ka} ) -> {gy} )")],
        f"|- ( ( ph /\\ x e. {ja} ) -> ( ( G o. F ) \" x ) e. {la} )",
        [
            ("r", "ralrimiva", "2", f"|- ( ph -> {ra} )"),
            ("r1", "adantr", "r", f"|- ( ( ph /\\ x e. {ja} ) -> {ra} )"),
            ("e", "imaeq2", "", "|- ( y = ( F \" x ) -> ( G \" y ) = "
             "( G \" ( F \" x ) ) )"),
            ("e1", "eleq1d", "e", f"|- ( y = ( F \" x ) -> ( {gy} <-> "
             f"{gfx} ) )"),
            ("s", "rspcv", "e1", f"|- ( ( F \" x ) e. {ka} -> ( {ra} -> "
             f"{gfx} ) )"),
            ("s1", "sylc", "1 r1 s"),
            ("c", "imaco", "", "|- ( ( G o. F ) \" x ) = "
             "( G \" ( F \" x ) )"),
            ("qed", "eqeltrid", "c s1"),
        ],
        dv=["$d x y $."] + dvs("y", "F", "G", "K", "L", "ph"),
    )


opnmapco = comp(
    "opnmapco", "IsOpenMap.comp",
    "The composite of two open maps is an open map.  Compare ~ qtopomap .",
    "J", "K", "L",
)
cldmapco = comp(
    "cldmapco", "IsClosedMap.comp",
    "The composite of two closed maps is a closed map.  Compare "
    "~ qtopcmap .",
    CJ, CK, CL,
)

INT = "( ( int ` J ) ` A )"
FI = f"( F \" {INT} )"
opnmapntr = thm(
    "opnmapntr", "IsOpenMap.image__interior__subset", MAPS,
    "An open map sends the interior of a set into the interior of its "
    "image.  Compare ~ hmeontr .",
    [HX, HY, ("3", "|- ( ph -> J e. Top )"), ("4", "|- ( ph -> K e. Top )"),
     ("5", "|- ( ph -> F : X --> Y )"), ("6", "|- ( ph -> A C_ X )"),
     ("7", "|- ( ( ph /\\ x e. J ) -> ( F \" x ) e. K )")],
    f"|- ( ph -> {FI} C_ ( ( int ` K ) ` ( F \" A ) ) )",
    [
        ("o", "ntropn", "1", f"|- ( ( J e. Top /\\ A C_ X ) -> {INT} e. J )"),
        ("o1", "syl2anc", "3 6 o"),
        ("r", "ralrimiva", "7", "|- ( ph -> A. x e. J ( F \" x ) e. K )"),
        ("e", "imaeq2", "", f"|- ( x = {INT} -> ( F \" x ) = {FI} )"),
        ("e1", "eleq1d", "e", f"|- ( x = {INT} -> ( ( F \" x ) e. K <-> "
         f"{FI} e. K ) )"),
        ("m", "rspcdva", "e1 r o1"),
        ("s", "ntrss2", "1", f"|- ( ( J e. Top /\\ A C_ X ) -> {INT} C_ A )"),
        ("s1", "syl2anc", "3 6 s"),
        ("i", "imass2", "", f"|- ( {INT} C_ A -> {FI} C_ ( F \" A ) )"),
        ("i1", "syl", "s1 i"),
        ("y0", "imassrn", "", "|- ( F \" A ) C_ ran F"),
        ("y1", "frn", "", "|- ( F : X --> Y -> ran F C_ Y )"),
        ("y2", "syl", "5 y1"),
        ("y3", "sstrid", "y0 y2"),
        ("n", "ssntr", "2", f"|- ( ( ( K e. Top /\\ ( F \" A ) C_ Y ) /\\ "
         f"( {FI} e. K /\\ {FI} C_ ( F \" A ) ) ) -> {FI} C_ "
         "( ( int ` K ) ` ( F \" A ) ) )"),
        ("qed", "syl22anc", "4 y3 m i1 n"),
    ],
    dv=dvs("x", "A", "F", "J", "K", "ph"),
)

CLS = "( ( cls ` J ) ` A )"
FC = f"( F \" {CLS} )"
cldmapcls = thm(
    "cldmapcls", "IsClosedMap.closure__image__subset", MAPS,
    "The closure of the image of a set under a closed map is contained in "
    "the image of its closure.  Compare ~ hmeocls .",
    [HX, HY, ("3", "|- ( ph -> J e. Top )"), ("4", "|- ( ph -> A C_ X )"),
     ("5", f"|- ( ( ph /\\ x e. {CJ} ) -> ( F \" x ) e. {CK} )")],
    f"|- ( ph -> ( ( cls ` K ) ` ( F \" A ) ) C_ {FC} )",
    [
        ("c", "clscld", "1", f"|- ( ( J e. Top /\\ A C_ X ) -> {CLS} e. "
         f"{CJ} )"),
        ("c1", "syl2anc", "3 4 c"),
        ("r", "ralrimiva", "5", f"|- ( ph -> A. x e. {CJ} ( F \" x ) e. "
         f"{CK} )"),
        ("e", "imaeq2", "", f"|- ( x = {CLS} -> ( F \" x ) = {FC} )"),
        ("e1", "eleq1d", "e", f"|- ( x = {CLS} -> ( ( F \" x ) e. {CK} "
         f"<-> {FC} e. {CK} ) )"),
        ("m", "rspcdva", "e1 r c1"),
        ("s", "sscls", "1", f"|- ( ( J e. Top /\\ A C_ X ) -> A C_ {CLS} )"),
        ("s1", "syl2anc", "3 4 s"),
        ("i", "imass2", "", f"|- ( A C_ {CLS} -> ( F \" A ) C_ {FC} )"),
        ("i1", "syl", "s1 i"),
        ("n", "clsss2", "2", f"|- ( ( {FC} e. {CK} /\\ ( F \" A ) C_ {FC} ) "
         f"-> ( ( cls ` K ) ` ( F \" A ) ) C_ {FC} )"),
        ("qed", "syl2anc", "m i1 n"),
    ],
    dv=dvs("x", "A", "F", "J", "K", "ph"),
)


def inv(label, lean, text, ja, ka, lem):
    """A map with a continuous converse is open (or closed)."""
    return thm(
        label, lean, MAPS, text, [],
        f"|- ( ( `' F e. ( K Cn J ) /\\ A e. {ja} ) -> ( F \" A ) e. {ka} )",
        [
            ("c", lem, "", f"|- ( ( `' F e. ( K Cn J ) /\\ A e. {ja} ) -> "
             f"( `' `' F \" A ) e. {ka} )"),
            ("i", "imacnvcnv", "", "|- ( `' `' F \" A ) = ( F \" A )"),
            ("qed", "eqeltrrid", "i c"),
        ],
    )


opnmapinv = inv(
    "opnmapinv", "IsOpenMap.of__inverse",
    "A function whose converse is continuous is an open map.  Compare "
    "~ hmeoima .",
    "J", "K", "cnima",
)
cldmapinv = inv(
    "cldmapinv", "IsClosedMap.of__inverse",
    "A function whose converse is continuous is a closed map.  Compare "
    "~ hmeocld .",
    CJ, CK, "cnclima",
)


def rng(label, lean, text, ja, ka, top):
    """The range of an open (or closed) map is open (or closed)."""
    fx = f"( F \" x ) e. {ka}"
    return thm(
        label, lean, MAPS, text,
        [HX, ("2", "|- ( ph -> J e. Top )"), ("3", "|- ( ph -> F Fn X )"),
         ("4", f"|- ( ( ph /\\ x e. {ja} ) -> {fx} )")],
        f"|- ( ph -> ran F e. {ka} )",
        [
            ("t", top, "1", f"|- ( J e. Top -> X e. {ja} )"),
            ("t1", "syl", "2 t"),
            ("r", "ralrimiva", "4", f"|- ( ph -> A. x e. {ja} {fx} )"),
            ("e", "imaeq2", "", "|- ( x = X -> ( F \" x ) = ( F \" X ) )"),
            ("e1", "eleq1d", "e", f"|- ( x = X -> ( {fx} <-> ( F \" X ) e. "
             f"{ka} ) )"),
            ("m", "rspcdva", "e1 r t1"),
            ("f", "fnima", "", "|- ( F Fn X -> ( F \" X ) = ran F )"),
            ("f1", "syl", "3 f"),
            ("qed", "eqeltrrd", "f1 m"),
        ],
        dv=dvs("x", "F", "J", "K", "X", "ph"),
    )


opnmaprn = rng(
    "opnmaprn", "IsOpenMap.isOpen__range",
    "The range of an open map is open.",
    "J", "K", "topopn",
)
cldmaprn = rng(
    "cldmaprn", "IsClosedMap.isClosed__range",
    "The range of a closed map is closed.",
    CJ, CK, "topcld",
)

P = "( J e. ( TopOn ` X ) /\\ K e. ( TopOn ` Y ) )"
H = "F e. ( J Homeo K )"
F1O = "F : X -1-1-onto-> Y"


def bij(label, lean, module, text, ja, ka, ilem, cnlem):
    """A homeomorphism is a continuous open (or closed) bijection."""
    m = f"A. x e. {ja} ( F \" x ) e. {ka}"
    r = f"( F e. ( J Cn K ) /\\ {F1O} /\\ {m} )"
    a = f"( {P} /\\ {H} )"
    b = f"( {P} /\\ {r} )"
    return thm(
        label, lean, module, text, [],
        f"|- ( {P} -> ( {H} <-> {r} ) )",
        [
            ("a1", "hmeocn", "", f"|- ( {H} -> F e. ( J Cn K ) )"),
            ("a2", "adantl", "a1", f"|- ( {a} -> F e. ( J Cn K ) )"),
            ("b0", "hmeof1o2", "", "|- ( ( J e. ( TopOn ` X ) /\\ "
             f"K e. ( TopOn ` Y ) /\\ {H} ) -> {F1O} )"),
            ("b1", "3expa", "b0"),
            ("h", "hmeocnvcn", "", f"|- ( {H} -> `' F e. ( K Cn J ) )"),
            ("c0", ilem, "", f"|- ( ( `' F e. ( K Cn J ) /\\ x e. {ja} ) -> "
             f"( F \" x ) e. {ka} )"),
            ("c1", "sylan", "h c0"),
            ("c2", "ralrimiva", "c1", f"|- ( {H} -> {m} )"),
            ("c3", "adantl", "c2", f"|- ( {a} -> {m} )"),
            ("fw1", "3jca", "a2 b1 c3"),
            ("fw", "ex", "fw1"),
            ("d1", "simpr1", "", f"|- ( {b} -> F e. ( J Cn K ) )"),
            ("d2", "simpr2", "", f"|- ( {b} -> {F1O} )"),
            ("d3", "simpr3", "", f"|- ( {b} -> {m} )"),
            ("j", "simpll", "", f"|- ( {b} -> J e. ( TopOn ` X ) )"),
            ("k", "simplr", "", f"|- ( {b} -> K e. ( TopOn ` Y ) )"),
            ("v0", "f1ocnv", "", f"|- ( {F1O} -> `' F : Y -1-1-onto-> X )"),
            ("v1", "f1of", "", "|- ( `' F : Y -1-1-onto-> X -> "
             "`' F : Y --> X )"),
            ("v2", "syl", "d2 v0"),
            ("v3", "syl", "v2 v1"),
            ("w0", "imacnvcnv", "", "|- ( `' `' F \" x ) = ( F \" x )"),
            ("w1", "eleq1i", "w0", f"|- ( ( `' `' F \" x ) e. {ka} <-> "
             f"( F \" x ) e. {ka} )"),
            ("w2", "ralbii", "w1", f"|- ( A. x e. {ja} ( `' `' F \" x ) e. "
             f"{ka} <-> {m} )"),
            ("w3", "sylibr", "d3 w2"),
            ("i0", cnlem, "", "|- ( ( K e. ( TopOn ` Y ) /\\ "
             "J e. ( TopOn ` X ) ) -> ( `' F e. ( K Cn J ) <-> "
             f"( `' F : Y --> X /\\ A. x e. {ja} ( `' `' F \" x ) e. {ka} "
             ") ) )"),
            ("i1", "syl2anc", "k j i0"),
            ("i2", "mpbir2and", "v3 w3 i1"),
            ("is", "ishmeo", "", f"|- ( {H} <-> ( F e. ( J Cn K ) /\\ "
             "`' F e. ( K Cn J ) ) )"),
            ("bw1", "sylanbrc", "d1 i2 is"),
            ("bw", "ex", "bw1"),
            ("qed", "impbid", "fw bw"),
        ],
        dv=dvs("x", "F", "J", "K", "X", "Y"),
    )


ishmeo2 = bij(
    "ishmeo2", None, HDEFS,
    "A homeomorphism is the same as a continuous bijection that is an open "
    "map.  This is the defining property of Mathlib's structure "
    "IsHomeomorph.  Compare ~ ishmeo .",
    "J", "K", "opnmapinv", "iscn",
)
ishmeo3 = bij(
    "ishmeo3", "isHomeomorph__iff__continuous__isClosedMap__bijective", HLEMS,
    "A homeomorphism is the same as a continuous bijection that is a "
    "closed map.  Compare ~ ishmeo2 and ~ cmphaushmeo .",
    CJ, CK, "cldmapinv", "iscncl",
)

E = "F e. ( J Homeo ( K |`t ran F ) )"
Q = f"( {P} /\\ ran F = Y )"
ishmeoemb = thm(
    "ishmeoemb", "isHomeomorph__iff__isEmbedding__surjective", HLEMS,
    "A homeomorphism is the same as an embedding, that is a homeomorphism "
    "onto its range, which is onto.  Compare ~ hmeof1o2 .",
    [],
    f"|- ( {P} -> ( {H} <-> ( {E} /\\ ran F = Y ) ) )",
    [
        ("a0", "hmeof1o2", "", "|- ( ( J e. ( TopOn ` X ) /\\ "
         f"K e. ( TopOn ` Y ) /\\ {H} ) -> {F1O} )"),
        ("a1", "3expa", "a0"),
        ("a2", "f1ofo", "", f"|- ( {F1O} -> F : X -onto-> Y )"),
        ("a3", "forn", "", "|- ( F : X -onto-> Y -> ran F = Y )"),
        ("a4", "syl", "a1 a2"),
        ("a5", "syl", "a4 a3"),
        ("a6", "ex", "a5"),
        ("a7", "pm4.71d", "a6"),
        ("b1", "simpr", "", f"|- ( {Q} -> ran F = Y )"),
        ("b2", "oveq2d", "b1", f"|- ( {Q} -> ( K |`t ran F ) = "
         "( K |`t Y ) )"),
        ("k", "simplr", "", f"|- ( {Q} -> K e. ( TopOn ` Y ) )"),
        ("t0", "toponmax", "", "|- ( K e. ( TopOn ` Y ) -> Y e. K )"),
        ("t1", "syl", "k t0"),
        ("t2", "elexd", "t1"),
        ("g0", "topgele", "", "|- ( K e. ( TopOn ` Y ) -> "
         "( { (/) , Y } C_ K /\\ K C_ ~P Y ) )"),
        ("g1", "syl", "k g0"),
        ("g2", "simprd", "g1"),
        ("r0", "restid2", "", "|- ( ( Y e. _V /\\ K C_ ~P Y ) -> "
         "( K |`t Y ) = K )"),
        ("r1", "syl2anc", "t2 g2 r0"),
        ("b3", "eqtrd", "b2 r1"),
        ("b4", "oveq2d", "b3", f"|- ( {Q} -> ( J Homeo ( K |`t ran F ) ) = "
         "( J Homeo K ) )"),
        ("b5", "eleq2d", "b4", f"|- ( {Q} -> ( {E} <-> {H} ) )"),
        ("b6", "ex", "b5"),
        ("b7", "pm5.32rd", "b6"),
        ("qed", "bitr4d", "a7 b7"),
    ],
)

QT = "K = ( J qTop F )"
B2 = f"( {P} /\\ ( {F1O} /\\ {QT} ) )"
ishmeoqtop = thm(
    "ishmeoqtop", "isHomeomorph__iff__isQuotientMap__injective", HLEMS,
    "A homeomorphism is the same as a bijective quotient map.  Compare "
    "~ hmeoqtop and ~ qtopf1 .",
    [],
    f"|- ( {P} -> ( {H} <-> ( {F1O} /\\ {QT} ) ) )",
    [
        ("a0", "hmeof1o2", "", "|- ( ( J e. ( TopOn ` X ) /\\ "
         f"K e. ( TopOn ` Y ) /\\ {H} ) -> {F1O} )"),
        ("a1", "3expa", "a0"),
        ("q0", "hmeoqtop", "", f"|- ( {H} -> {QT} )"),
        ("q1", "adantl", "q0", f"|- ( ( {P} /\\ {H} ) -> {QT} )"),
        ("fw1", "jca", "a1 q1"),
        ("fw", "ex", "fw1"),
        ("j", "simpll", "", f"|- ( {B2} -> J e. ( TopOn ` X ) )"),
        ("f", "simprl", "", f"|- ( {B2} -> {F1O} )"),
        ("f1", "f1of1", "", f"|- ( {F1O} -> F : X -1-1-> Y )"),
        ("f2", "syl", "f f1"),
        ("h0", "qtopf1", "j f2", f"|- ( {B2} -> F e. ( J Homeo "
         "( J qTop F ) ) )"),
        ("e", "simprr", "", f"|- ( {B2} -> {QT} )"),
        ("e1", "oveq2d", "e", f"|- ( {B2} -> ( J Homeo K ) = "
         "( J Homeo ( J qTop F ) ) )"),
        ("bw1", "eleqtrrd", "h0 e1"),
        ("bw", "ex", "bw1"),
        ("qed", "impbid", "fw bw"),
    ],
)

KR = "( K |`t ran F )"


def emb(label, lean, module, text, cls, rest, hmph, uni=False):
    """A space embedded in a space of a class is of the class."""
    s = f"( K e. {cls} /\\ {E} )"
    steps = [
        ("e", "simpr", "", f"|- ( {s} -> {E} )"),
        ("k", "simpl", "", f"|- ( {s} -> K e. {cls} )"),
        ("v0", "rnexg", "", f"|- ( {E} -> ran F e. _V )"),
        ("v", "syl", "e v0"),
    ]
    if uni:
        steps.append(("u", "eqid", "", "|- U. K = U. K"))
    steps += [
        ("r0", rest, "u" if uni else "", f"|- ( ( K e. {cls} /\\ ran F e. "
         f"_V ) -> {KR} e. {cls} )"),
        ("r", "syl2anc", "k v r0"),
        ("h0", "hmphi", "", f"|- ( {E} -> J ~= {KR} )"),
        ("h1", "hmphsym", "", f"|- ( J ~= {KR} -> {KR} ~= J )"),
        ("h2", "syl", "h0 h1"),
        ("h3", "syl", "e h2"),
        ("c0", hmph, "", f"|- ( {KR} ~= J -> ( {KR} e. {cls} -> "
         f"J e. {cls} ) )"),
        ("c1", "syl", "h3 c0"),
        ("qed", "mpd", "r c1"),
    ]
    return thm(label, lean, module, text, [],
               f"|- ( {s} -> J e. {cls} )", steps)


embhaus = emb(
    "embhaus", "Topology.IsEmbedding.t2Space", HAUS,
    "A space embedded in a Hausdorff space is Hausdorff.  Compare "
    "~ cnhaus .",
    "Haus", "resthaus", "haushmph",
)
embt1 = emb(
    "embt1", "Topology.IsEmbedding.t1Space", SEPB,
    "A space embedded in a T1 space is T1.  Compare ~ cnt1 .",
    "Fre", "restt1", "t1hmph",
)
embt0 = emb(
    "embt0", "Topology.IsEmbedding.t0Space", SEPB,
    "A space embedded in a T0 space is T0.  Compare ~ cnt0 .",
    "Kol2", "restt0", "t0hmph",
)
embreg = emb(
    "embreg", "Topology.IsInducing.regularSpace", REG,
    "A space embedded in a regular space is regular.  Compare ~ regrest .",
    "Reg", "regrest", "reghmph", uni=True,
)

FXR = "( F \" x ) e. ( K |`t ran F )"
embopn = thm(
    "embopn", "Topology.IsInducing.isOpenMap", MAPS,
    "An embedding with open range is an open map.  Compare ~ restopn2 .",
    [("1", "|- ( ph -> K e. Top )"), ("2", f"|- ( ph -> {E} )"),
     ("3", "|- ( ph -> ran F e. K )")],
    "|- ( ( ph /\\ x e. J ) -> ( F \" x ) e. K )",
    [
        ("a0", "hmeoima", "", f"|- ( ( {E} /\\ x e. J ) -> {FXR} )"),
        ("a", "sylan", "2 a0"),
        ("b0", "restopn2", "", "|- ( ( K e. Top /\\ ran F e. K ) -> "
         f"( {FXR} <-> ( ( F \" x ) e. K /\\ ( F \" x ) C_ ran F ) ) )"),
        ("b1", "syl2anc", "1 3 b0"),
        ("b2", "adantr", "b1", f"|- ( ( ph /\\ x e. J ) -> ( {FXR} <-> "
         "( ( F \" x ) e. K /\\ ( F \" x ) C_ ran F ) ) )"),
        ("c", "mpbid", "a b2"),
        ("qed", "simpld", "c"),
    ],
)

CXR = f"( F \" x ) e. ( Clsd ` {KR} )"
CC = f"( ph /\\ x e. {CJ} )"
embcld = thm(
    "embcld", "Topology.IsInducing.isClosedMap", MAPS,
    "An embedding with closed range is a closed map.  Compare ~ restcldr .",
    [HX, ("2", f"|- ( ph -> {E} )"),
     ("3", f"|- ( ph -> ran F e. {CK} )")],
    f"|- ( {CC} -> ( F \" x ) e. {CK} )",
    [
        ("s", "simpr", "", f"|- ( {CC} -> x e. {CJ} )"),
        ("s0", "cldss", "1", f"|- ( x e. {CJ} -> x C_ X )"),
        ("s1", "syl", "s s0"),
        ("e", "adantr", "2", f"|- ( {CC} -> {E} )"),
        ("h0", "hmeocld", "1", f"|- ( ( {E} /\\ x C_ X ) -> ( x e. {CJ} <-> "
         f"{CXR} ) )"),
        ("h1", "syl2anc", "e s1 h0"),
        ("h2", "mpbid", "s h1"),
        ("r", "adantr", "3", f"|- ( {CC} -> ran F e. {CK} )"),
        ("c0", "restcldr", "", f"|- ( ( ran F e. {CK} /\\ {CXR} ) -> "
         f"( F \" x ) e. {CK} )"),
        ("qed", "syl2anc", "r h2 c0"),
    ],
)

S = f"( K e. Top /\\ {E} )"
embcn = thm(
    "embcn", "Topology.IsEmbedding.continuous", MAPS,
    "An embedding is continuous.  Compare ~ hmeocn and ~ cnrest2r .",
    [],
    f"|- ( {S} -> F e. ( J Cn K ) )",
    [
        ("a", "simpr", "", f"|- ( {S} -> {E} )"),
        ("a1", "hmeocn", "", f"|- ( {E} -> F e. ( J Cn {KR} ) )"),
        ("a2", "syl", "a a1"),
        ("b", "simpl", "", f"|- ( {S} -> K e. Top )"),
        ("b1", "cnrest2r", "", f"|- ( K e. Top -> ( J Cn {KR} ) C_ "
         "( J Cn K ) )"),
        ("b2", "syl", "b b1"),
        ("qed", "sseldd", "b2 a2"),
    ],
)

JA = "( J |`t A )"
IA = "( _I |` A )"
restidhmeo = thm(
    "restidhmeo", "Topology.IsEmbedding.subtypeVal", CONS,
    "The inclusion of a subspace is an embedding.  Compare ~ idhmeo .",
    [],
    f"|- ( ( J e. ( TopOn ` X ) /\\ A C_ X ) -> {IA} e. ( {JA} Homeo "
    f"( J |`t ran {IA} ) ) )",
    [
        ("t", "resttopon", "", "|- ( ( J e. ( TopOn ` X ) /\\ A C_ X ) -> "
         f"{JA} e. ( TopOn ` A ) )"),
        ("h0", "idhmeo", "", f"|- ( {JA} e. ( TopOn ` A ) -> {IA} e. "
         f"( {JA} Homeo {JA} ) )"),
        ("h", "syl", "t h0"),
        ("r", "rnresi", "", f"|- ran {IA} = A"),
        ("r1", "oveq2i", "r", f"|- ( J |`t ran {IA} ) = {JA}"),
        ("r2", "oveq2i", "r1", f"|- ( {JA} Homeo ( J |`t ran {IA} ) ) = "
         f"( {JA} Homeo {JA} )"),
        ("qed", "eleqtrrdi", "h r2"),
    ],
)

ALL = [
    opnmapco, cldmapco, opnmapntr, cldmapcls, opnmapinv, cldmapinv,
    opnmaprn, cldmaprn, ishmeo2, ishmeo3, ishmeoemb, ishmeoqtop,
    embhaus, embt1, embt0, embreg, embopn, embcld, embcn, restidhmeo,
]
