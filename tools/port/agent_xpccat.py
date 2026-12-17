"""Sections, inverses and isomorphisms in product categories, from Mathlib."""
AUTHOR = "opus"
PB = "Mathlib.CategoryTheory.Products.Basic"

HT = ("t", "|- T = ( C Xc. D )")
HX = ("x", "|- X = ( Base ` C )")
HY = ("y", "|- Y = ( Base ` D )")
HC = ("c", "|- ( ph -> C e. Cat )")
HD = ("d", "|- ( ph -> D e. Cat )")
HM = ("m", "|- ( ph -> M e. X )")
HN = ("n", "|- ( ph -> N e. Y )")
HP = ("p", "|- ( ph -> P e. X )")
HQ = ("q", "|- ( ph -> Q e. Y )")
BASE = [HT, HX, HY, HC, HD, HM, HN, HP, HQ]

MN, PQ = "<. M , N >.", "<. P , Q >."
FG, KL = "<. F , G >.", "<. K , L >."
HC_, HD_, HT_ = "( Hom ` C )", "( Hom ` D )", "( Hom ` T )"


def eqid(name, cls):
    """Returns a step proving that a class equals itself."""
    return (name, "eqid", "", f"|- {cls} = {cls}")


def co(g, x, y, z, f, o):
    """Returns the composite of ` f : x --> y ` and ` g : y --> z ` ."""
    return f"( {g} ( <. {x} , {y} >. {o} {z} ) {f} )"


def objs():
    """Returns steps for the product category and its two objects."""
    return [
        eqid("eB", "( Base ` T )"),
        ("tc", "xpccat", "t c d"),
        ("xb", "xpcbas", "t x y"),
        ("mn0", "opelxpd", "m n"),
        ("mnb", "eleqtrdi", "mn0 xb"),
        ("pq0", "opelxpd", "p q"),
        ("pqb", "eleqtrdi", "pq0 xb"),
    ]


def ctx(p, ante, names):
    """Returns ` adantr ` steps moving hypotheses into a context."""
    stmts = {
        "c": "C e. Cat", "d": "D e. Cat", "m": "M e. X", "n": "N e. Y",
        "p": "P e. X", "q": "Q e. Y", "tc": "T e. Cat",
        "mnb": f"{MN} e. ( Base ` T )", "pqb": f"{PQ} e. ( Base ` T )",
    }
    return [(p + h, "adantr", h, f"|- ( ( ph /\\ {ante} ) -> {stmts[h]} )")
            for h in names]


def homsteps(p, f, g, a, b, c, d, hyps):
    """Returns steps rewriting membership of ` <. f , g >. ` in a hom-set."""
    hom = f"( ( {a} {HC_} {c} ) X. ( {b} {HD_} {d} ) )"
    return [
        (p + "1", "xpchom2", f"t x y eH eJ {hyps} eK"),
        (p + "2", "eleq2d", p + "1",
         f"|- ( ph -> ( <. {f} , {g} >. e. ( <. {a} , {b} >. {HT_} "
         f"<. {c} , {d} >. ) <-> <. {f} , {g} >. e. {hom} ) )"),
        (p + "3", "opelxp", "",
         f"|- ( <. {f} , {g} >. e. {hom} <-> ( {f} e. ( {a} {HC_} {c} ) "
         f"/\\ {g} e. ( {b} {HD_} {d} ) ) )"),
        (p, "bitrdi", f"{p}2 {p}3"),
    ]


A1, B1 = f"F e. ( M {HC_} P )", f"G e. ( N {HD_} Q )"
C1, D1 = f"K e. ( P {HC_} M )", f"L e. ( Q {HD_} N )"
HOMS = f"( ( {A1} /\\ {B1} ) /\\ ( {C1} /\\ {D1} ) )"
KF = co("K", "M", "P", "M", "F", "( comp ` C )")
LG = co("L", "N", "Q", "N", "G", "( comp ` D )")
E1 = f"{KF} = ( ( Id ` C ) ` M )"
E2 = f"{LG} = ( ( Id ` D ) ` N )"
CT = f"( {KL} ( <. {MN} , {PQ} >. ( comp ` T ) {MN} ) {FG} )"
ET = f"{CT} = ( ( Id ` T ) ` {MN} )"

xpcsect = dict(
    label="xpcsect", lean=None, module=PB,
    text="A morphism of a product category is a section of another one iff "
    "each component is a section of the corresponding component.  Used "
    "for CategoryTheory.isIso__prod__iff and CategoryTheory.Iso.prod in "
    "Mathlib.CategoryTheory.Products.Basic; see ~ xpciso .",
    hyps=BASE + [("s", "|- S = ( Sect ` T )"), ("a", "|- A = ( Sect ` C )"),
                 ("b", "|- B = ( Sect ` D )")],
    concl=f"|- ( ph -> ( {FG} ( {MN} S {PQ} ) {KL} <-> "
    "( F ( M A P ) K /\\ G ( N B Q ) L ) ) )",
    steps=objs() + [
        eqid("eH", HC_), eqid("eJ", HD_), eqid("eK", HT_),
        eqid("eO", "( comp ` T )"), eqid("eOC", "( comp ` C )"),
        eqid("eOD", "( comp ` D )"), eqid("e1", "( Id ` T )"),
        eqid("eIC", "( Id ` C )"), eqid("eID", "( Id ` D )"),
        ("is", "issect", "eB eK eO e1 s tc mnb pqb",
         f"|- ( ph -> ( {FG} ( {MN} S {PQ} ) {KL} <-> "
         f"( {FG} e. ( {MN} {HT_} {PQ} ) /\\ {KL} e. ( {PQ} {HT_} {MN} ) "
         f"/\\ {ET} ) ) )"),
    ] + homsteps("ha", "F", "G", "M", "N", "P", "Q", "m n p q")
      + homsteps("hb", "K", "L", "P", "Q", "M", "N", "p q m n") + [
        ("h3", "3anbi12d", "ha hb",
         f"|- ( ph -> ( ( {FG} e. ( {MN} {HT_} {PQ} ) /\\ "
         f"{KL} e. ( {PQ} {HT_} {MN} ) /\\ {ET} ) <-> "
         f"( ( {A1} /\\ {B1} ) /\\ ( {C1} /\\ {D1} ) /\\ {ET} ) ) )"),
        ("h4", "df-3an", "",
         f"|- ( ( ( {A1} /\\ {B1} ) /\\ ( {C1} /\\ {D1} ) /\\ {ET} ) <-> "
         f"( {HOMS} /\\ {ET} ) )"),
    ] + ctx("a", HOMS, ["c", "d", "m", "n", "p", "q"]) + [
        ("fF", "simprll", "", f"|- ( ( ph /\\ {HOMS} ) -> {A1} )"),
        ("fG", "simprlr", "", f"|- ( ( ph /\\ {HOMS} ) -> {B1} )"),
        ("fK", "simprrl", "", f"|- ( ( ph /\\ {HOMS} ) -> {C1} )"),
        ("fL", "simprrr", "", f"|- ( ( ph /\\ {HOMS} ) -> {D1} )"),
        ("cc", "xpcco2",
         "t x y eH eJ am an ap aq eOC eOD eO am an fF fG fK fL"),
        ("ci", "xpcid", "t ac ad x y eIC eID e1 am an"),
        ("ce", "eqeq12d", "cc ci"),
        ("v1", "ovex", "", f"|- {KF} e. _V"),
        ("v2", "ovex", "", f"|- {LG} e. _V"),
        ("ot", "opth", "v1 v2",
         f"|- ( <. {KF} , {LG} >. = <. ( ( Id ` C ) ` M ) , "
         f"( ( Id ` D ) ` N ) >. <-> ( {E1} /\\ {E2} ) )"),
        ("ce2", "bitrdi", "ce ot"),
        ("p32", "pm5.32da", "ce2"),
        ("l1", "bitrd", "is h3"),
        ("l2", "bitrdi", "l1 h4"),
        ("l3", "bitrd", "l2 p32"),
        ("sc", "issect", "x eH eOC eIC a c m p",
         f"|- ( ph -> ( F ( M A P ) K <-> ( {A1} /\\ {C1} /\\ {E1} ) ) )"),
        ("sd", "issect", "y eJ eOD eID b d n q",
         f"|- ( ph -> ( G ( N B Q ) L <-> ( {B1} /\\ {D1} /\\ {E2} ) ) )"),
        ("r1", "anbi12d", "sc sd"),
        ("r2", "an6", "",
         f"|- ( ( ( {A1} /\\ {C1} /\\ {E1} ) /\\ ( {B1} /\\ {D1} /\\ {E2} ) )"
         f" <-> ( ( {A1} /\\ {B1} ) /\\ ( {C1} /\\ {D1} ) /\\ "
         f"( {E1} /\\ {E2} ) ) )"),
        ("r3", "bitrdi", "r1 r2"),
        ("r4", "df-3an", "",
         f"|- ( ( ( {A1} /\\ {B1} ) /\\ ( {C1} /\\ {D1} ) /\\ "
         f"( {E1} /\\ {E2} ) ) <-> ( {HOMS} /\\ ( {E1} /\\ {E2} ) ) )"),
        ("r5", "bitrdi", "r3 r4"),
        ("qed", "bitr4d", "l3 r5"),
    ],
)


def inv(f, g, k, l, rel="I", u="U", v="V", mn=MN, pq=PQ):
    """Returns the statement of ~ xpcinv for the given morphisms."""
    a, b = mn.split()[1], mn.split()[3]
    c, d = pq.split()[1], pq.split()[3]
    return (f"|- ( ph -> ( <. {f} , {g} >. ( {mn} {rel} {pq} ) <. {k} , {l} >."
            f" <-> ( {f} ( {a} {u} {c} ) {k} /\\ {g} ( {b} {v} {d} ) {l} ) "
            ") )")


ST = "( Sect ` T )"
SC, SD = "( Sect ` C )", "( Sect ` D )"

xpcinv = dict(
    label="xpcinv", lean=None, module=PB,
    text="A morphism of a product category is inverse to another one iff "
    "each component is inverse to the corresponding component.  This is "
    "CategoryTheory.Iso.prod in Mathlib.CategoryTheory.Products.Basic, a "
    "construction, together with its converse.",
    hyps=BASE + [("i", "|- I = ( Inv ` T )"), ("u", "|- U = ( Inv ` C )"),
                 ("v", "|- V = ( Inv ` D )")],
    concl=inv("F", "G", "K", "L"),
    steps=objs() + [
        eqid("eS", ST), eqid("eSC", SC), eqid("eSD", SD),
        ("iT", "isinv", "eB i tc mnb pqb eS",
         f"|- ( ph -> ( {FG} ( {MN} I {PQ} ) {KL} <-> "
         f"( {FG} ( {MN} {ST} {PQ} ) {KL} /\\ "
         f"{KL} ( {PQ} {ST} {MN} ) {FG} ) ) )"),
        ("s1", "xpcsect", "t x y c d m n p q eS eSC eSD",
         inv("F", "G", "K", "L", ST, SC, SD)),
        ("s2", "xpcsect", "t x y c d p q m n eS eSC eSD",
         inv("K", "L", "F", "G", ST, SC, SD, PQ, MN)),
        ("s3", "anbi12d", "s1 s2"),
        ("s4", "an4", "",
         f"|- ( ( ( F ( M {SC} P ) K /\\ G ( N {SD} Q ) L ) /\\ "
         f"( K ( P {SC} M ) F /\\ L ( Q {SD} N ) G ) ) <-> "
         f"( ( F ( M {SC} P ) K /\\ K ( P {SC} M ) F ) /\\ "
         f"( G ( N {SD} Q ) L /\\ L ( Q {SD} N ) G ) ) )"),
        ("l1", "bitrd", "iT s3"),
        ("l2", "bitrdi", "l1 s4"),
        ("iC", "isinv", "x u c m p eSC",
         f"|- ( ph -> ( F ( M U P ) K <-> "
         f"( F ( M {SC} P ) K /\\ K ( P {SC} M ) F ) ) )"),
        ("iD", "isinv", "y v d n q eSD",
         f"|- ( ph -> ( G ( N V Q ) L <-> "
         f"( G ( N {SD} Q ) L /\\ L ( Q {SD} N ) G ) ) )"),
        ("r", "anbi12d", "iC iD"),
        ("qed", "bitr4d", "l2 r"),
    ],
)

NT, NC, ND = "( Inv ` T )", "( Inv ` C )", "( Inv ` D )"
ISO1 = f"{FG} e. ( {MN} I {PQ} )"
ISO2 = "( F e. ( M U P ) /\\ G e. ( N V Q ) )"
W = f"( ( {MN} {NT} {PQ} ) ` {FG} )"
W1, W2 = f"( 1st ` {W} )", f"( 2nd ` {W} )"
FI, GI = f"( ( M {NC} P ) ` F )", f"( ( N {ND} Q ) ` G )"
HOMW = f"( ( P {HC_} M ) X. ( Q {HD_} N ) )"
CTXN = ["c", "d", "m", "n", "p", "q", "tc", "mnb", "pqb"]

xpciso = dict(
    label="xpciso", lean="CategoryTheory.isIso__prod__iff", module=PB,
    text="A morphism of a product category is an isomorphism iff both of "
    "its components are isomorphisms.",
    hyps=BASE + [("i", "|- I = ( Iso ` T )"), ("u", "|- U = ( Iso ` C )"),
                 ("v", "|- V = ( Iso ` D )")],
    concl=f"|- ( ph -> ( {ISO1} <-> {ISO2} ) )",
    steps=objs() + [
        eqid("eH", HC_), eqid("eJ", HD_), eqid("eK", HT_),
        eqid("eNT", NT), eqid("eNC", NC), eqid("eND", ND),
    ] + ctx("a", ISO1, CTXN) + [
        ("f1", "simpr", "", f"|- ( ( ph /\\ {ISO1} ) -> {ISO1} )"),
        ("w1", "invisoinvr", "eB i eNT atc amnb apqb f1"),
        ("w2", "invf", "eB eNT atc amnb apqb i"),
        ("w3", "ffvelcdmd", "w2 f1"),
        ("w4", "isohom", "eB eK i atc apqb amnb"),
        ("w5", "sseldd", "w4 w3"),
        ("w6", "xpchom2", "t x y eH eJ ap aq am an eK"),
        ("w7", "eleqtrd", "w5 w6"),
        ("w8", "1st2nd2", "",
         f"|- ( {W} e. {HOMW} -> {W} = <. {W1} , {W2} >. )"),
        ("w9", "syl", "w7 w8"),
        ("w10", "breqtrd", "w1 w9"),
        ("w11", "xpcinv", "t x y ac ad am an ap aq eNT eNC eND",
         inv("F", "G", W1, W2, NT, NC, ND).replace(
             "( ph ->", f"( ( ph /\\ {ISO1} ) ->", 1)),
        ("w12", "mpbid", "w10 w11"),
        ("w13", "simpld", "w12"),
        ("w14", "simprd", "w12"),
        ("w15", "inviso1", "x eNC ac am ap u w13"),
        ("w16", "inviso1", "y eND ad an aq v w14"),
        ("fwd", "jca", "w15 w16"),
    ] + ctx("b", ISO2, CTXN) + [
        ("g1", "simprl", "", f"|- ( ( ph /\\ {ISO2} ) -> F e. ( M U P ) )"),
        ("g2", "simprr", "", f"|- ( ( ph /\\ {ISO2} ) -> G e. ( N V Q ) )"),
        ("g3", "invisoinvr", "x u eNC bc bm bp g1"),
        ("g4", "invisoinvr", "y v eND bd bn bq g2"),
        ("g5", "jca", "g3 g4"),
        ("g6", "xpcinv", "t x y bc bd bm bn bp bq eNT eNC eND",
         inv("F", "G", FI, GI, NT, NC, ND).replace(
             "( ph ->", f"( ( ph /\\ {ISO2} ) ->", 1)),
        ("g7", "mpbird", "g5 g6"),
        ("bwd", "inviso1", "eB eNT btc bmnb bpqb i g7"),
        ("qed", "impbida", "fwd bwd"),
    ],
)

FACH = BASE + [
    ("h", "|- H = ( Hom ` C )"), ("j", "|- J = ( Hom ` D )"),
    ("o", "|- O = ( comp ` T )"), ("i", "|- I = ( Id ` C )"),
    ("e", "|- E = ( Id ` D )"),
    ("f", "|- ( ph -> F e. ( M H P ) )"),
    ("g", "|- ( ph -> G e. ( N J Q ) )"),
]


def fac(left):
    """Returns ` Prod.fac ` (identity on the left first) or ` Prod.fac' ` ."""
    if left:
        first, second, mid = "<. ( I ` M ) , G >.", "<. F , ( E ` Q ) >.", \
            "<. M , Q >."
        cc = "t x y h j m n m q eOC eOD o p q iM g f eQ"
        c1 = ("c1", "catrid", "x h i c m eOC p f")
        c2 = ("c2", "catlid", "y j e d n eOD q g")
    else:
        first, second, mid = "<. F , ( E ` N ) >.", "<. ( I ` P ) , G >.", \
            "<. P , N >."
        cc = "t x y h j m n p n eOC eOD o p q f eN iP g"
        c1 = ("c1", "catlid", "x h i c m eOC p f")
        c2 = ("c2", "catrid", "y j e d n eOD q g")
    word = "left" if left else "right"
    other = "right" if left else "left"
    return dict(
        label="xpcfac" if left else "xpcfac2",
        lean="CategoryTheory.Prod.fac" if left else "CategoryTheory.Prod.fac'",
        module=PB,
        text="Any morphism of a product category factors as a morphism whose "
        f"{word} component is an identity followed by a morphism whose "
        f"{other} component is an identity.",
        hyps=FACH,
        concl=f"|- ( ph -> {FG} = ( {second} ( <. {MN} , {mid} >. O {PQ} ) "
        f"{first} ) )",
        steps=[
            eqid("eOC", "( comp ` C )"), eqid("eOD", "( comp ` D )"),
            ("iM", "catidcl", "x h i c m"), ("iP", "catidcl", "x h i c p"),
            ("eN", "catidcl", "y j e d n"), ("eQ", "catidcl", "y j e d q"),
            ("cc", "xpcco2", cc), c1, c2,
            ("op", "opeq12d", "c1 c2"),
            ("eq", "eqtrd", "cc op"),
            ("qed", "eqcomd", "eq"),
        ],
    )


xpcfac = fac(True)
xpcfac2 = fac(False)

ALL = [xpcsect, xpcinv, xpciso, xpcfac, xpcfac2]
