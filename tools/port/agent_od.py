"""Order of an element of a monoid or group (Mathlib OrderOfElement)."""
AUTHOR = "opus"
OOE = "Mathlib.GroupTheory.OrderOfElement"
NAMES = {
    "b": "|- X = ( Base ` G )",
    "o": "|- O = ( od ` G )",
    "t": "|- .x. = ( .g ` G )",
    "z": "|- .0. = ( 0g ` G )",
    "p": "|- P = ( od ` H )",
}
OA = "( O ` A )"
TG, TH = "( .g ` G )", "( .g ` H )"
ZG, ZH = "( 0g ` G )", "( 0g ` H )"
YB = "( Base ` H )"


def thm(label, lean, text, hyps, concl, steps, dv=None):
    """Packs one theorem with hypotheses named by single letters."""
    out = dict(
        label=label, lean=lean, module=OOE, text=text,
        hyps=[(c, NAMES[c]) for c in hyps], concl=concl, steps=steps,
    )
    if dv:
        out["dvlines"] = dv
    return out


def eqid(name, cls):
    """Returns an ` eqid ` step for a class."""
    return (name, "eqid", "", f"|- {cls} = {cls}")


ALLY = "A. y e. NN ( y .x. A ) =/= .0."

odeq0 = thm(
    "odeq0", "orderOf__eq__zero__iff'",
    "An element has order zero exactly when no positive multiple of it is "
    "the identity.  Compare ~ odlem1 .",
    "botz", f"|- ( A e. X -> ( {OA} = 0 <-> {ALLY} ) )",
    [
        ("l2", "odlem2", "b o t z", "|- ( ( A e. X /\\ y e. NN /\\ "
         f"( y .x. A ) = .0. ) -> {OA} e. ( 1 ... y ) )"),
        ("l3", "elfznn", "", f"|- ( {OA} e. ( 1 ... y ) -> {OA} e. NN )"),
        ("l4", "nnne0", "", f"|- ( {OA} e. NN -> {OA} =/= 0 )"),
        ("l5", "3syl", "l2 l3 l4"),
        ("l6", "3expia", "l5"),
        ("l7", "necon2d", "l6"),
        ("fw", "ralrimdva", "l7"),
        ("s", "oveq1", "", f"|- ( y = {OA} -> ( y .x. A ) = "
         f"( {OA} .x. A ) )"),
        ("s2", "neeq1d", "s", f"|- ( y = {OA} -> ( ( y .x. A ) =/= .0. <-> "
         f"( {OA} .x. A ) =/= .0. ) )"),
        ("r", "rspcv", "s2", f"|- ( {OA} e. NN -> ( {ALLY} -> "
         f"( {OA} .x. A ) =/= .0. ) )"),
        ("r2", "com12", "r"),
        ("r3", "necon2bd", "r2"),
        ("d", "odid", "b o t z", f"|- ( A e. X -> ( {OA} .x. A ) = .0. )"),
        ("r4", "syl5com", "d r3"),
        ("c", "odcl", "b o", f"|- ( A e. X -> {OA} e. NN0 )"),
        ("e", "elnn0", "", f"|- ( {OA} e. NN0 <-> ( {OA} e. NN \\/ "
         f"{OA} = 0 ) )"),
        ("c2", "sylib", "c e"),
        ("c3", "ord", "c2"),
        ("bw", "syld", "r4 c3"),
        ("qed", "impbid", "fw bw"),
    ],
    ["$d y A $.", "$d y G $.", "$d y O $.", "$d y X $.", "$d y .x. $.",
     "$d y .0. $."],
)

L3 = "( A e. X /\\ N e. NN /\\ ( N .x. A ) = .0. )"

odle = thm(
    "odle", "orderOf__le__of__pow__eq__one",
    "The order of an element is at most any positive multiplier that "
    "annihilates it.  Compare ~ odlem2 .",
    "botz", f"|- ( {L3} -> {OA} <_ N )",
    [
        ("l", "odlem2", "b o t z", f"|- ( {L3} -> {OA} e. ( 1 ... N ) )"),
        ("e", "elfzle2", "", f"|- ( {OA} e. ( 1 ... N ) -> {OA} <_ N )"),
        ("qed", "syl", "l e"),
    ],
)

C2 = "( A e. X /\\ N e. NN )"

odmulgne0 = thm(
    "odmulgne0", "pow__ne__one__of__lt__orderOf",
    "A positive multiple of an element by less than its order is not the "
    "identity.  Compare ~ odle .",
    "botz", f"|- ( ( A e. X /\\ N e. NN /\\ N < {OA} ) -> "
    "( N .x. A ) =/= .0. )",
    [
        ("l", "odle", "b o t z", f"|- ( {L3} -> {OA} <_ N )"),
        ("l1", "3expia", "l"),
        ("l2", "con3d", "l1"),
        ("a", "simpl", "", f"|- ( {C2} -> A e. X )"),
        ("c", "odcl", "b o", f"|- ( A e. X -> {OA} e. NN0 )"),
        ("c1", "syl", "a c"),
        ("c2", "nn0red", "c1"),
        ("n", "simpr", "", f"|- ( {C2} -> N e. NN )"),
        ("nr", "nnred", "n"),
        ("lt", "ltnled", "nr c2"),
        ("l3", "sylbid", "lt l2"),
        ("dn", "df-ne", "", "|- ( ( N .x. A ) =/= .0. <-> "
         "-. ( N .x. A ) = .0. )"),
        ("l4", "imbitrrdi", "l3 dn"),
        ("qed", "3impia", "l4"),
    ],
)

ALLL = "A. y e. NN ( y < N -> ( y .x. A ) =/= .0. )"
FC = f"( {C2} /\\ {OA} = N )"
FY = f"( {FC} /\\ y e. NN )"
BC = f"( {C2} /\\ ( ( N .x. A ) = .0. /\\ {ALLL} ) )"

odeqnn = thm(
    "odeqnn", "orderOf__eq__iff",
    "The order of an element is a given positive integer ` N ` exactly when "
    "the multiple by ` N ` is the identity and no smaller positive multiple "
    "is.  Compare ~ odeq .",
    "botz", f"|- ( {C2} -> ( {OA} = N <-> ( ( N .x. A ) = .0. /\\ "
    f"{ALLL} ) ) )",
    [
        ("fa", "simpll", "", f"|- ( {FC} -> A e. X )"),
        ("fe", "simpr", "", f"|- ( {FC} -> {OA} = N )"),
        ("fd0", "odid", "b o t z", f"|- ( A e. X -> ( {OA} .x. A ) = .0. )"),
        ("fd", "syl", "fa fd0"),
        ("fo", "oveq1d", "fe", f"|- ( {FC} -> ( {OA} .x. A ) = "
         "( N .x. A ) )"),
        ("f1", "eqtr3d", "fo fd"),
        ("g0", "odmulgne0", "b o t z", "|- ( ( A e. X /\\ y e. NN /\\ "
         f"y < {OA} ) -> ( y .x. A ) =/= .0. )"),
        ("g1", "3expia", "g0"),
        ("ga", "simplll", "", f"|- ( {FY} -> A e. X )"),
        ("gy", "simpr", "", f"|- ( {FY} -> y e. NN )"),
        ("g2", "syl2anc", "ga gy g1"),
        ("ge", "simplr", "", f"|- ( {FY} -> {OA} = N )"),
        ("ge2", "breq2d", "ge", f"|- ( {FY} -> ( y < {OA} <-> y < N ) )"),
        ("g3", "sylbird", "ge2 g2"),
        ("g4", "ralrimiva", "g3"),
        ("fw0", "jca", "f1 g4"),
        ("fw", "ex", "fw0"),
        ("ba", "simpll", "", f"|- ( {BC} -> A e. X )"),
        ("bn", "simplr", "", f"|- ( {BC} -> N e. NN )"),
        ("bz", "simprl", "", f"|- ( {BC} -> ( N .x. A ) = .0. )"),
        ("bl", "simprr", "", f"|- ( {BC} -> {ALLL} )"),
        ("p0", "odlem2", "b o t z", f"|- ( {L3} -> {OA} e. ( 1 ... N ) )"),
        ("p1", "syl3anc", "ba bn bz p0"),
        ("p2i", "elfznn", "", f"|- ( {OA} e. ( 1 ... N ) -> {OA} e. NN )"),
        ("p2", "syl", "p1 p2i"),
        ("p3i", "elfzle2", "", f"|- ( {OA} e. ( 1 ... N ) -> {OA} <_ N )"),
        ("p3", "syl", "p1 p3i"),
        ("s1", "breq1", "", f"|- ( y = {OA} -> ( y < N <-> {OA} < N ) )"),
        ("s2", "oveq1", "", f"|- ( y = {OA} -> ( y .x. A ) = "
         f"( {OA} .x. A ) )"),
        ("s3", "neeq1d", "s2", f"|- ( y = {OA} -> ( ( y .x. A ) =/= .0. <-> "
         f"( {OA} .x. A ) =/= .0. ) )"),
        ("s4", "imbi12d", "s1 s3"),
        ("r", "rspcv", "s4", f"|- ( {OA} e. NN -> ( {ALLL} -> "
         f"( {OA} < N -> ( {OA} .x. A ) =/= .0. ) ) )"),
        ("r1", "sylc", "p2 bl r"),
        ("r2", "necon2bd", "r1"),
        ("d", "syl", "ba fd0"),
        ("r3", "mpd", "d r2"),
        ("or", "nnred", "p2"),
        ("nr", "nnred", "bn"),
        ("q0", "eqlelt", "", f"|- ( ( {OA} e. RR /\\ N e. RR ) -> "
         f"( {OA} = N <-> ( {OA} <_ N /\\ -. {OA} < N ) ) )"),
        ("q1", "syl2anc", "or nr q0"),
        ("bw0", "mpbir2and", "p3 r3 q1"),
        ("bw", "ex", "bw0"),
        ("qed", "impbid", "fw bw"),
    ],
    ["$d y A $.", "$d y G $.", "$d y N $.", "$d y O $.", "$d y X $.",
     "$d y .x. $.", "$d y .0. $."],
)

O0 = "( O ` .0. )"

mndod1 = thm(
    "mndod1", "orderOf__one",
    "The order of the identity of a monoid is one.  Compare ~ od1 , which "
    "is stated for groups.",
    "oz", f"|- ( G e. Mnd -> {O0} = 1 )",
    [
        eqid("be", "( Base ` G )"),
        eqid("te", TG),
        ("i", "mndidcl", "be z", "|- ( G e. Mnd -> .0. e. ( Base ` G ) )"),
        ("one", "1nn", "", "|- 1 e. NN"),
        ("n", "a1i", "one", "|- ( G e. Mnd -> 1 e. NN )"),
        ("m0", "mulg1", "be te", f"|- ( .0. e. ( Base ` G ) -> "
         f"( 1 {TG} .0. ) = .0. )"),
        ("m", "syl", "i m0"),
        ("l0", "odlem2", "be o te z", f"|- ( ( .0. e. ( Base ` G ) /\\ "
         f"1 e. NN /\\ ( 1 {TG} .0. ) = .0. ) -> {O0} e. ( 1 ... 1 ) )"),
        ("l", "syl3anc", "i n m l0"),
        ("e0", "elfz1eq", "", f"|- ( {O0} e. ( 1 ... 1 ) -> {O0} = 1 )"),
        ("qed", "syl", "l e0"),
    ],
)

MC = "( G e. Mnd /\\ A e. X )"
MC2 = f"( {MC} /\\ {OA} = 1 )"

mndodeq1 = thm(
    "mndodeq1", "orderOf__eq__one__iff",
    "The identity is the only element of a monoid with order one.  Compare "
    "~ odeq1 , which is stated for groups.",
    "ozb", f"|- ( {MC} -> ( {OA} = 1 <-> A = .0. ) )",
    [
        eqid("te", TG),
        ("d0", "odid", "b o te z", f"|- ( A e. X -> ( {OA} {TG} A ) = .0. )"),
        ("d", "adantl", "d0", f"|- ( {MC} -> ( {OA} {TG} A ) = .0. )"),
        ("u0", "mulg1", "b te", f"|- ( A e. X -> ( 1 {TG} A ) = A )"),
        ("u", "adantl", "u0", f"|- ( {MC} -> ( 1 {TG} A ) = A )"),
        ("x1", "simpr", "", f"|- ( {MC2} -> {OA} = 1 )"),
        ("x2", "oveq1d", "x1", f"|- ( {MC2} -> ( {OA} {TG} A ) = "
         f"( 1 {TG} A ) )"),
        ("x3", "adantr", "d", f"|- ( {MC2} -> ( {OA} {TG} A ) = .0. )"),
        ("x4", "adantr", "u", f"|- ( {MC2} -> ( 1 {TG} A ) = A )"),
        ("x5", "eqtr3d", "x2 x3"),
        ("x6", "eqtr3d", "x4 x5"),
        ("fw", "ex", "x6"),
        ("y1", "mndod1", "o z", f"|- ( G e. Mnd -> {O0} = 1 )"),
        ("y2", "fveq2", "", f"|- ( A = .0. -> {OA} = {O0} )"),
        ("y4", "eqeq1d", "y2", f"|- ( A = .0. -> ( {OA} = 1 <-> "
         f"{O0} = 1 ) )"),
        ("y5", "syl5ibrcom", "y1 y4"),
        ("bw", "adantr", "y5", f"|- ( {MC} -> ( A = .0. -> {OA} = 1 ) )"),
        ("qed", "impbid", "fw bw"),
    ],
)

M3 = "( G e. Mnd /\\ A e. X /\\ N e. NN0 )"
NA = "( N .x. A )"
ONA = f"( O ` {NA} )"

mndodmulg2 = thm(
    "mndodmulg2", "orderOf__pow__dvd",
    "The order of a multiple of an element of a monoid divides the order of "
    "the element.  Compare ~ odmulg2 , which is stated for groups.",
    "bot", f"|- ( {M3} -> {ONA} || {OA} )",
    [
        ("g", "simp1", "", f"|- ( {M3} -> G e. Mnd )"),
        ("a", "simp2", "", f"|- ( {M3} -> A e. X )"),
        ("n", "simp3", "", f"|- ( {M3} -> N e. NN0 )"),
        ("c0", "odcl", "b o", f"|- ( A e. X -> {OA} e. NN0 )"),
        ("c", "syl", "a c0"),
        ("na0", "mulgnn0cl", "b t", f"|- ( ( G e. Mnd /\\ N e. NN0 /\\ "
         f"A e. X ) -> {NA} e. X )"),
        ("na", "syl3anc", "g n a na0"),
        eqid("ze", ZG),
        ("v0", "oddvdsnn0", "b o t ze", f"|- ( ( G e. Mnd /\\ {NA} e. X /\\ "
         f"{OA} e. NN0 ) -> ( {ONA} || {OA} <-> ( {OA} .x. {NA} ) = {ZG} ) )"),
        ("v", "syl3anc", "g na c v0"),
        ("e10", "mulgnn0ass", "b t", f"|- ( ( G e. Mnd /\\ ( {OA} e. NN0 /\\ "
         f"N e. NN0 /\\ A e. X ) ) -> ( ( {OA} x. N ) .x. A ) = "
         f"( {OA} .x. {NA} ) )"),
        ("e1", "syl13anc", "g c n a e10"),
        ("e20", "mulgnn0ass", "b t", f"|- ( ( G e. Mnd /\\ ( N e. NN0 /\\ "
         f"{OA} e. NN0 /\\ A e. X ) ) -> ( ( N x. {OA} ) .x. A ) = "
         f"( N .x. ( {OA} .x. A ) ) )"),
        ("e2", "syl13anc", "g n c a e20"),
        ("cc", "nn0cnd", "c"),
        ("nc", "nn0cnd", "n"),
        ("mc", "mulcomd", "cc nc"),
        ("mo", "oveq1d", "mc", f"|- ( {M3} -> ( ( {OA} x. N ) .x. A ) = "
         f"( ( N x. {OA} ) .x. A ) )"),
        ("d0", "odid", "b o t ze", f"|- ( A e. X -> ( {OA} .x. A ) = {ZG} )"),
        ("d", "syl", "a d0"),
        ("do", "oveq2d", "d", f"|- ( {M3} -> ( N .x. ( {OA} .x. A ) ) = "
         f"( N .x. {ZG} ) )"),
        ("z0", "mulgnn0z", "b t ze", f"|- ( ( G e. Mnd /\\ N e. NN0 ) -> "
         f"( N .x. {ZG} ) = {ZG} )"),
        ("z", "syl2anc", "g n z0"),
        ("k1", "eqtr3d", "e1 mo"),
        ("k2", "3eqtrd", "k1 e2 do"),
        ("k3", "eqtrd", "k2 z"),
        ("qed", "mpbird", "k3 v"),
    ],
)

HC = "( F e. ( G MndHom H ) /\\ A e. X )"
FA = "( F ` A )"
PF = f"( P ` {FA} )"

odmhmdvds = thm(
    "odmhmdvds", "orderOf__map__dvd",
    "The order of the image of an element under a monoid homomorphism "
    "divides the order of the element.",
    "bop", f"|- ( {HC} -> {PF} || {OA} )",
    [
        ("f", "simpl", "", f"|- ( {HC} -> F e. ( G MndHom H ) )"),
        ("a", "simpr", "", f"|- ( {HC} -> A e. X )"),
        ("h0", "mhmrcl2", "", "|- ( F e. ( G MndHom H ) -> H e. Mnd )"),
        ("h", "syl", "f h0"),
        eqid("yb", YB),
        ("ff0", "mhmf", "b yb", f"|- ( F e. ( G MndHom H ) -> "
         f"F : X --> {YB} )"),
        ("ff", "syl", "f ff0"),
        ("fa0", "ffvelcdm", "", f"|- ( ( F : X --> {YB} /\\ A e. X ) -> "
         f"{FA} e. {YB} )"),
        ("fa", "syl2anc", "ff a fa0"),
        ("c0", "odcl", "b o", f"|- ( A e. X -> {OA} e. NN0 )"),
        ("c", "syl", "a c0"),
        eqid("tg", TG), eqid("th", TH), eqid("zg", ZG), eqid("zh", ZH),
        ("v0", "oddvdsnn0", "yb p th zh", f"|- ( ( H e. Mnd /\\ {FA} e. {YB} "
         f"/\\ {OA} e. NN0 ) -> ( {PF} || {OA} <-> ( {OA} {TH} {FA} ) = "
         f"{ZH} ) )"),
        ("v", "syl3anc", "h fa c v0"),
        ("m0", "mhmmulg", "b tg th", f"|- ( ( F e. ( G MndHom H ) /\\ "
         f"{OA} e. NN0 /\\ A e. X ) -> ( F ` ( {OA} {TG} A ) ) = "
         f"( {OA} {TH} {FA} ) )"),
        ("m", "syl3anc", "f c a m0"),
        ("d0", "odid", "b o tg zg", f"|- ( A e. X -> ( {OA} {TG} A ) = "
         f"{ZG} )"),
        ("d", "syl", "a d0"),
        ("df", "fveq2d", "d", f"|- ( {HC} -> ( F ` ( {OA} {TG} A ) ) = "
         f"( F ` {ZG} ) )"),
        ("z0", "mhm0", "zg zh", f"|- ( F e. ( G MndHom H ) -> "
         f"( F ` {ZG} ) = {ZH} )"),
        ("z", "syl", "f z0"),
        ("k1", "eqtr3d", "m df"),
        ("k2", "eqtrd", "k1 z"),
        ("qed", "mpbird", "k2 v"),
    ],
)

IC = "( F e. ( G MndHom H ) /\\ F : X -1-1-> Y /\\ A e. X )"
U = f"( {PF} {TG} A )"

odmhmf1 = thm(
    "odmhmf1", "orderOf__injective",
    "An injective monoid homomorphism preserves the order of elements.  "
    "Compare ~ odmhmdvds .",
    "bop", f"|- ( {IC} -> {PF} = {OA} )",
    [
        ("f", "simp1", "", f"|- ( {IC} -> F e. ( G MndHom H ) )"),
        ("fi", "simp2", "", f"|- ( {IC} -> F : X -1-1-> Y )"),
        ("a", "simp3", "", f"|- ( {IC} -> A e. X )"),
        ("g0", "mhmrcl1", "", "|- ( F e. ( G MndHom H ) -> G e. Mnd )"),
        ("g", "syl", "f g0"),
        eqid("yb", YB),
        ("ff0", "mhmf", "b yb", f"|- ( F e. ( G MndHom H ) -> "
         f"F : X --> {YB} )"),
        ("ff", "syl", "f ff0"),
        ("fa0", "ffvelcdm", "", f"|- ( ( F : X --> {YB} /\\ A e. X ) -> "
         f"{FA} e. {YB} )"),
        ("fa", "syl2anc", "ff a fa0"),
        ("c0", "odcl", "b o", f"|- ( A e. X -> {OA} e. NN0 )"),
        ("c", "syl", "a c0"),
        ("pc0", "odcl", "yb p", f"|- ( {FA} e. {YB} -> {PF} e. NN0 )"),
        ("pc", "syl", "fa pc0"),
        ("dv0", "odmhmdvds", "b o p", f"|- ( {HC} -> {PF} || {OA} )"),
        ("dv", "syl2anc", "f a dv0"),
        eqid("tg", TG), eqid("th", TH), eqid("zg", ZG), eqid("zh", ZH),
        ("w0", "oddvdsnn0", "b o tg zg", f"|- ( ( G e. Mnd /\\ A e. X /\\ "
         f"{PF} e. NN0 ) -> ( {OA} || {PF} <-> {U} = {ZG} ) )"),
        ("w", "syl3anc", "g a pc w0"),
        ("uc0", "mulgnn0cl", "b tg", f"|- ( ( G e. Mnd /\\ {PF} e. NN0 /\\ "
         f"A e. X ) -> {U} e. X )"),
        ("uc", "syl3anc", "g pc a uc0"),
        ("zc0", "mndidcl", "b zg", f"|- ( G e. Mnd -> {ZG} e. X )"),
        ("zc", "syl", "g zc0"),
        ("q0", "f1fveq", "", f"|- ( ( F : X -1-1-> Y /\\ ( {U} e. X /\\ "
         f"{ZG} e. X ) ) -> ( ( F ` {U} ) = ( F ` {ZG} ) <-> "
         f"{U} = {ZG} ) )"),
        ("q", "syl12anc", "fi uc zc q0"),
        ("m0", "mhmmulg", "b tg th", f"|- ( ( F e. ( G MndHom H ) /\\ "
         f"{PF} e. NN0 /\\ A e. X ) -> ( F ` {U} ) = ( {PF} {TH} {FA} ) )"),
        ("m", "syl3anc", "f pc a m0"),
        ("d0", "odid", "yb p th zh", f"|- ( {FA} e. {YB} -> "
         f"( {PF} {TH} {FA} ) = {ZH} )"),
        ("d", "syl", "fa d0"),
        ("z0", "mhm0", "zg zh", f"|- ( F e. ( G MndHom H ) -> "
         f"( F ` {ZG} ) = {ZH} )"),
        ("z", "syl", "f z0"),
        ("k1", "eqtrd", "m d"),
        ("k2", "eqtr4d", "k1 z"),
        ("k3", "mpbid", "k2 q"),
        ("k4", "mpbird", "k3 w"),
        ("e0", "dvdseq", "", f"|- ( ( ( {PF} e. NN0 /\\ {OA} e. NN0 ) /\\ "
         f"( {PF} || {OA} /\\ {OA} || {PF} ) ) -> {PF} = {OA} )"),
        ("qed", "syl22anc", "pc c dv k4 e0"),
    ],
)

PC = "( G e. Mnd /\\ A e. X /\\ P e. Prime )"
PFW = f"( {PC} /\\ {OA} = P )"
PBW = f"( {PC} /\\ ( ( P .x. A ) = .0. /\\ A =/= .0. ) )"

odeqprm = thm(
    "odeqprm", "orderOf__eq__prime__iff",
    "An element of a monoid has prime order ` P ` exactly when its multiple "
    "by ` P ` is the identity and it is not the identity itself.",
    "botz", f"|- ( {PC} -> ( {OA} = P <-> ( ( P .x. A ) = .0. /\\ "
    "A =/= .0. ) ) )",
    [
        ("g", "simp1", "", f"|- ( {PC} -> G e. Mnd )"),
        ("a", "simp2", "", f"|- ( {PC} -> A e. X )"),
        ("e10", "mndodeq1", "o z b", f"|- ( {MC} -> ( {OA} = 1 <-> "
         "A = .0. ) )"),
        ("e1", "syl2anc", "g a e10"),
        ("fa", "simpl2", "", f"|- ( {PFW} -> A e. X )"),
        ("fe", "simpr", "", f"|- ( {PFW} -> {OA} = P )"),
        ("fd0", "odid", "b o t z", f"|- ( A e. X -> ( {OA} .x. A ) = .0. )"),
        ("fd", "syl", "fa fd0"),
        ("fo", "oveq1d", "fe", f"|- ( {PFW} -> ( {OA} .x. A ) = "
         "( P .x. A ) )"),
        ("f1", "eqtr3d", "fo fd"),
        ("fb", "adantr", "e1", f"|- ( {PFW} -> ( {OA} = 1 <-> A = .0. ) )"),
        ("fq", "eqeq1d", "fe", f"|- ( {PFW} -> ( {OA} = 1 <-> P = 1 ) )"),
        ("fr", "bitr3d", "fb fq"),
        ("fs", "necon3bid", "fr"),
        ("np0", "nelne2", "", "|- ( ( P e. Prime /\\ -. 1 e. Prime ) -> "
         "P =/= 1 )"),
        ("n1", "1nprm", "", "|- -. 1 e. Prime"),
        ("np1", "mpan2", "n1 np0"),
        ("fp", "simpl3", "", f"|- ( {PFW} -> P e. Prime )"),
        ("fn", "syl", "fp np1"),
        ("f2", "mpbird", "fn fs"),
        ("fw0", "jca", "f1 f2"),
        ("fw", "ex", "fw0"),
        ("bg", "simpl1", "", f"|- ( {PBW} -> G e. Mnd )"),
        ("ba", "simpl2", "", f"|- ( {PBW} -> A e. X )"),
        ("bp", "simpl3", "", f"|- ( {PBW} -> P e. Prime )"),
        ("bz", "simprl", "", f"|- ( {PBW} -> ( P .x. A ) = .0. )"),
        ("bn", "simprr", "", f"|- ( {PBW} -> A =/= .0. )"),
        ("pn0", "prmnn", "", "|- ( P e. Prime -> P e. NN )"),
        ("pn", "syl", "bp pn0"),
        ("l0", "odlem2", "b o t z", "|- ( ( A e. X /\\ P e. NN /\\ "
         f"( P .x. A ) = .0. ) -> {OA} e. ( 1 ... P ) )"),
        ("l", "syl3anc", "ba pn bz l0"),
        ("on0", "elfznn", "", f"|- ( {OA} e. ( 1 ... P ) -> {OA} e. NN )"),
        ("on", "syl", "l on0"),
        ("p0", "nnnn0d", "pn"),
        ("v0", "oddvdsnn0", "b o t z", "|- ( ( G e. Mnd /\\ A e. X /\\ "
         f"P e. NN0 ) -> ( {OA} || P <-> ( P .x. A ) = .0. ) )"),
        ("v", "syl3anc", "bg ba p0 v0"),
        ("vd", "mpbird", "bz v"),
        ("w0", "dvdsprime", "", f"|- ( ( P e. Prime /\\ {OA} e. NN ) -> "
         f"( {OA} || P <-> ( {OA} = P \\/ {OA} = 1 ) ) )"),
        ("w", "syl2anc", "bp on w0"),
        ("wd", "mpbid", "vd w"),
        ("wc", "orcomd", "wd"),
        ("wo", "ord", "wc"),
        ("bb", "adantr", "e1", f"|- ( {PBW} -> ( {OA} = 1 <-> A = .0. ) )"),
        ("bb2", "necon3bid", "bb"),
        ("bb3", "mpbird", "bn bb2"),
        ("bb4", "neneqd", "bb3"),
        ("bw0", "mpd", "bb4 wo"),
        ("bw", "ex", "bw0"),
        ("qed", "impbid", "fw bw"),
    ],
)

G3 = "( G e. Grp /\\ A e. X /\\ N e. ZZ )"
OAN = f"( {OA} x. N )"

odidmulg = thm(
    "odidmulg", "zpow__pow__orderOf",
    "Any integer multiple of a group element, multiplied by the order of "
    "the element, is the identity.  Compare ~ odid and ~ odmulg2 .",
    "botz", f"|- ( {G3} -> ( {OA} .x. {NA} ) = .0. )",
    [
        ("g", "simp1", "", f"|- ( {G3} -> G e. Grp )"),
        ("a", "simp2", "", f"|- ( {G3} -> A e. X )"),
        ("n", "simp3", "", f"|- ( {G3} -> N e. ZZ )"),
        ("c0", "odcl", "b o", f"|- ( A e. X -> {OA} e. NN0 )"),
        ("c", "syl", "a c0"),
        ("cz", "nn0zd", "c"),
        ("s0", "mulgass", "b t", f"|- ( ( G e. Grp /\\ ( {OA} e. ZZ /\\ "
         f"N e. ZZ /\\ A e. X ) ) -> ( {OAN} .x. A ) = ( {OA} .x. {NA} ) )"),
        ("s", "syl13anc", "g cz n a s0"),
        ("dv0", "dvdsmul1", "", f"|- ( ( {OA} e. ZZ /\\ N e. ZZ ) -> "
         f"{OA} || {OAN} )"),
        ("dv", "syl2anc", "cz n dv0"),
        ("i0", "oddvdsi", "b o t z", f"|- ( ( G e. Grp /\\ A e. X /\\ "
         f"{OA} || {OAN} ) -> ( {OAN} .x. A ) = .0. )"),
        ("i", "syl3anc", "g a dv i0"),
        ("qed", "eqtr3d", "s i"),
    ],
)

CG = f"( {G3} /\\ ( {OA} gcd N ) = 1 )"

odmulgcop = thm(
    "odmulgcop", "Nat.Coprime.orderOf__pow",
    "A multiple of a group element by an integer coprime to its order has "
    "the same order.  Unlike ~ odmulgeq , the order may be zero.",
    "bot", f"|- ( {CG} -> {ONA} = {OA} )",
    [
        ("g", "simpl1", "", f"|- ( {CG} -> G e. Grp )"),
        ("a", "simpl2", "", f"|- ( {CG} -> A e. X )"),
        ("n", "simpl3", "", f"|- ( {CG} -> N e. ZZ )"),
        ("h", "simpr", "", f"|- ( {CG} -> ( {OA} gcd N ) = 1 )"),
        ("m0", "odmulg", "b o t", f"|- ( {G3} -> {OA} = "
         f"( ( N gcd {OA} ) x. {ONA} ) )"),
        ("m", "syl3anc", "g a n m0"),
        ("c0", "odcl", "b o", f"|- ( A e. X -> {OA} e. NN0 )"),
        ("c", "syl", "a c0"),
        ("cz", "nn0zd", "c"),
        ("gc0", "gcdcom", "", f"|- ( ( {OA} e. ZZ /\\ N e. ZZ ) -> "
         f"( {OA} gcd N ) = ( N gcd {OA} ) )"),
        ("gc", "syl2anc", "cz n gc0"),
        ("g1", "eqtr3d", "gc h"),
        ("mo", "oveq1d", "g1", f"|- ( {CG} -> ( ( N gcd {OA} ) x. {ONA} ) = "
         f"( 1 x. {ONA} ) )"),
        ("na0", "mulgcl", "b t", f"|- ( ( G e. Grp /\\ N e. ZZ /\\ A e. X ) "
         f"-> {NA} e. X )"),
        ("na", "syl3anc", "g n a na0"),
        ("oc0", "odcl", "b o", f"|- ( {NA} e. X -> {ONA} e. NN0 )"),
        ("oc", "syl", "na oc0"),
        ("occ", "nn0cnd", "oc"),
        ("ml", "mullidd", "occ"),
        ("k", "3eqtrd", "m mo ml"),
        ("qed", "eqcomd", "k"),
    ],
)

IJ = (f"( ( G e. Mnd /\\ A e. X ) /\\ ( M e. NN0 /\\ N e. NN0 ) /\\ "
      f"( M < {OA} /\\ N < {OA} ) )")
MA, NA2 = "( M .x. A )", "( N .x. A )"
PH = f"( {IJ} /\\ {MA} = {NA2} )"

mndodinj = thm(
    "mndodinj", "pow__injOn__Iio__orderOf",
    "Multiples of a monoid element by distinct nonnegative integers below "
    "its order are distinct.  Compare ~ mndodconglem .",
    "bot", f"|- ( {IJ} -> ( {MA} = {NA2} <-> M = N ) )",
    [
        eqid("ze", ZG),
        ("g", "simpl1l", "", f"|- ( {PH} -> G e. Mnd )"),
        ("a", "simpl1r", "", f"|- ( {PH} -> A e. X )"),
        ("m", "simpl2l", "", f"|- ( {PH} -> M e. NN0 )"),
        ("n", "simpl2r", "", f"|- ( {PH} -> N e. NN0 )"),
        ("ml", "simpl3l", "", f"|- ( {PH} -> M < {OA} )"),
        ("nl", "simpl3r", "", f"|- ( {PH} -> N < {OA} )"),
        ("eq", "simpr", "", f"|- ( {PH} -> {MA} = {NA2} )"),
        ("c0", "odcl", "b o", f"|- ( A e. X -> {OA} e. NN0 )"),
        ("c", "syl", "a c0"),
        ("cr", "nn0red", "c"),
        ("mr", "nn0red", "m"),
        ("nr", "nn0red", "n"),
        ("z", "0red", "", f"|- ( {PH} -> 0 e. RR )"),
        ("mg", "nn0ge0d", "m"),
        ("pos", "lelttrd", "z mr cr mg ml"),
        ("ne", "elnnnn0b", "", f"|- ( {OA} e. NN <-> ( {OA} e. NN0 /\\ "
         f"0 < {OA} ) )"),
        ("on", "sylanbrc", "c pos ne"),
        ("l1", "mndodconglem", "b o t ze g a on m n ml nl eq"),
        ("eqc", "eqcomd", "eq"),
        ("l2", "mndodconglem", "b o t ze g a on n m nl ml eqc"),
        ("l3", "eqcomd", "l2"),
        ("r0", "letric", "", "|- ( ( M e. RR /\\ N e. RR ) -> "
         "( M <_ N \\/ N <_ M ) )"),
        ("r", "syl2anc", "mr nr r0"),
        ("fw0", "mpjaodan", "l1 l3 r"),
        ("fw", "ex", "fw0"),
        ("bw0", "oveq1", "", f"|- ( M = N -> {MA} = {NA2} )"),
        ("bw", "a1i", "bw0", f"|- ( {IJ} -> ( M = N -> {MA} = {NA2} ) )"),
        ("qed", "impbid", "fw bw"),
    ],
)

IG = (f"( ( G e. Grp /\\ A e. X /\\ {OA} = 0 ) /\\ "
      "( M e. ZZ /\\ N e. ZZ ) )")

odinfmulgeq = thm(
    "odinfmulgeq", "pow__inj__iff__of__orderOf__eq__zero",
    "Multiples of a group element of order zero by distinct integers are "
    "distinct.  Compare ~ odf1 .",
    "bot", f"|- ( {IG} -> ( {MA} = {NA2} <-> M = N ) )",
    [
        eqid("ze", ZG),
        ("g", "simpl1", "", f"|- ( {IG} -> G e. Grp )"),
        ("a", "simpl2", "", f"|- ( {IG} -> A e. X )"),
        ("h", "simpl3", "", f"|- ( {IG} -> {OA} = 0 )"),
        ("mn", "simpr", "", f"|- ( {IG} -> ( M e. ZZ /\\ N e. ZZ ) )"),
        ("m", "simprl", "", f"|- ( {IG} -> M e. ZZ )"),
        ("n", "simprr", "", f"|- ( {IG} -> N e. ZZ )"),
        ("c0", "odcong", "b o t ze", "|- ( ( G e. Grp /\\ A e. X /\\ "
         f"( M e. ZZ /\\ N e. ZZ ) ) -> ( {OA} || ( M - N ) <-> "
         f"{MA} = {NA2} ) )"),
        ("c", "syl3anc", "g a mn c0"),
        ("b1", "breq1d", "h", f"|- ( {IG} -> ( {OA} || ( M - N ) <-> "
         "0 || ( M - N ) ) )"),
        ("sz", "zsubcld", "m n"),
        ("d0", "0dvds", "", "|- ( ( M - N ) e. ZZ -> ( 0 || ( M - N ) <-> "
         "( M - N ) = 0 ) )"),
        ("d", "syl", "sz d0"),
        ("mc", "zcnd", "m"),
        ("nc", "zcnd", "n"),
        ("s0", "subeq0", "", "|- ( ( M e. CC /\\ N e. CC ) -> "
         "( ( M - N ) = 0 <-> M = N ) )"),
        ("s", "syl2anc", "mc nc s0"),
        ("k", "3bitrd", "b1 d s"),
        ("qed", "bitr3d", "c k"),
    ],
)

IM = (f"( ( G e. Mnd /\\ A e. X ) /\\ ( M e. NN0 /\\ N e. NN0 ) /\\ "
      f"{OA} e. NN )")

mndodmodeq = thm(
    "mndodmodeq", "IsOfFinOrder.pow__inj__mod",
    "Two multiples of a monoid element of positive order are equal exactly "
    "when the multipliers agree modulo the order.  Compare ~ mndodcong .",
    "bot", f"|- ( {IM} -> ( {MA} = {NA2} <-> ( M mod {OA} ) = "
    f"( N mod {OA} ) ) )",
    [
        eqid("ze", ZG),
        ("c", "mndodcong", "b o t ze", f"|- ( {IM} -> ( {OA} || ( M - N ) "
         f"<-> {MA} = {NA2} ) )"),
        ("on", "simp3", "", f"|- ( {IM} -> {OA} e. NN )"),
        ("m", "simp2l", "", f"|- ( {IM} -> M e. NN0 )"),
        ("n", "simp2r", "", f"|- ( {IM} -> N e. NN0 )"),
        ("mz", "nn0zd", "m"),
        ("nz", "nn0zd", "n"),
        ("d0", "moddvds", "", f"|- ( ( {OA} e. NN /\\ M e. ZZ /\\ N e. ZZ ) "
         f"-> ( ( M mod {OA} ) = ( N mod {OA} ) <-> {OA} || ( M - N ) ) )"),
        ("d", "syl3anc", "on mz nz d0"),
        ("qed", "bitr2d", "d c"),
    ],
)

KC = "( G e. Mnd /\\ A e. X /\\ ( K e. NN0 /\\ M e. NN0 /\\ N e. NN0 ) )"
KH = "( K || ( M - N ) /\\ ( K .x. A ) = .0. )"
KCC = f"( {KC} /\\ {KH} )"
OD = "( ( od ` G ) ` A )"

mndmulgcong = thm(
    "mndmulgcong", "pow__eq__pow__of__modEq",
    "If a multiple of a monoid element by ` K ` is the identity, then "
    "multipliers congruent modulo ` K ` give the same multiple.  Compare "
    "~ mndodcongi .",
    "btz", f"|- ( {KC} -> ( {KH} -> {MA} = {NA2} ) )",
    [
        eqid("oe", "( od ` G )"),
        ("g", "simpl1", "", f"|- ( {KCC} -> G e. Mnd )"),
        ("a", "simpl2", "", f"|- ( {KCC} -> A e. X )"),
        ("k", "simpl31", "", f"|- ( {KCC} -> K e. NN0 )"),
        ("m", "simpl32", "", f"|- ( {KCC} -> M e. NN0 )"),
        ("n", "simpl33", "", f"|- ( {KCC} -> N e. NN0 )"),
        ("hd", "simprl", "", f"|- ( {KCC} -> K || ( M - N ) )"),
        ("hz", "simprr", "", f"|- ( {KCC} -> ( K .x. A ) = .0. )"),
        ("v0", "oddvdsnn0", "b oe t z", "|- ( ( G e. Mnd /\\ A e. X /\\ "
         f"K e. NN0 ) -> ( {OD} || K <-> ( K .x. A ) = .0. ) )"),
        ("v", "syl3anc", "g a k v0"),
        ("vd", "mpbird", "hz v"),
        ("c0", "odcl", "b oe", f"|- ( A e. X -> {OD} e. NN0 )"),
        ("c", "syl", "a c0"),
        ("cz", "nn0zd", "c"),
        ("kz", "nn0zd", "k"),
        ("mz", "nn0zd", "m"),
        ("nz", "nn0zd", "n"),
        ("sz", "zsubcld", "mz nz"),
        ("r0", "dvdstr", "", f"|- ( ( {OD} e. ZZ /\\ K e. ZZ /\\ "
         f"( M - N ) e. ZZ ) -> ( ( {OD} || K /\\ K || ( M - N ) ) -> "
         f"{OD} || ( M - N ) ) )"),
        ("r", "syl3anc", "cz kz sz r0"),
        ("td", "mp2and", "vd hd r"),
        ("mn", "jca", "m n"),
        ("i0", "mndodcongi", "b oe t z", "|- ( ( G e. Mnd /\\ A e. X /\\ "
         f"( M e. NN0 /\\ N e. NN0 ) ) -> ( {OD} || ( M - N ) -> "
         f"{MA} = {NA2} ) )"),
        ("i", "syl3anc", "g a mn i0"),
        ("e", "mpd", "td i"),
        ("qed", "ex", "e"),
    ],
)

ALL = [
    odeq0, odle, odmulgne0, odeqnn, mndod1, mndodeq1, mndodmulg2, odmhmdvds,
    odmhmf1, odeqprm, odidmulg, odmulgcop, mndodinj, odinfmulgeq, mndodmodeq,
    mndmulgcong,
]
