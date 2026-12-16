"""Images and preimages, from Mathlib.Data.Set.Image and Function."""
AUTHOR = "opus"
IMG = "Mathlib.Data.Set.Image"
FUN = "Mathlib.Data.Set.Function"


def thm(label, lean, text, concl, steps, hyps=(), module=IMG):
    """Packs one theorem, expanding imass2 steps that name a hypothesis."""
    out = []
    for s in steps:
        if s[1] == "imass2" and s[2]:
            # The subclass step itself is ( X C_ Y ); prefix it as antecedent.
            sub = next(t for t in out if t[0] == s[2])
            ante = sub[3][3:] if len(sub) > 3 else None
            out.append((s[0] + "m", "imass2", "",
                        f"|- ( {ante} -> {s[3][3:]} )"))
            out.append((s[0], "ax-mp", f"{s[2]} {s[0]}m"))
        else:
            out.append(s)
    steps = out
    return dict(
        label=label, lean=lean, module=module, text=text, hyps=list(hyps),
        concl=concl, steps=steps,
    )


PA = "( `' F \" A )"
PB = "( `' F \" B )"
FPA = f"( F \" {PA} )"
FPB = f"( F \" {PB} )"

funimacnvss = thm(
    "funimacnvss", "image__preimage__subset",
    "The image of the preimage of a class under a function is a subclass "
    "of it.  Compare ~ funimacnv .",
    f"|- ( Fun F -> {FPA} C_ A )",
    [
        ("a", "funimacnv", "", f"|- ( Fun F -> {FPA} = ( A i^i ran F ) )"),
        ("b", "inss1", "", "|- ( A i^i ran F ) C_ A"),
        ("qed", "eqsstrdi", "a b"),
    ],
)

funimacnvb = thm(
    "funimacnvb", "image__preimage__eq__iff",
    "The image of the preimage of a class under a function is the class "
    "itself iff the class is a subclass of the range.  Compare "
    "~ funimacnv and ~ foimacnv .",
    f"|- ( Fun F -> ( {FPA} = A <-> A C_ ran F ) )",
    [
        ("a", "funimacnv", "", f"|- ( Fun F -> {FPA} = ( A i^i ran F ) )"),
        ("b", "eqeq1d", "a", f"|- ( Fun F -> ( {FPA} = A <-> "
         "( A i^i ran F ) = A ) )"),
        ("c", "dfss2", "", "|- ( A C_ ran F <-> ( A i^i ran F ) = A )"),
        ("qed", "bitr4di", "b c"),
    ],
)

funpreimaima = thm(
    "funpreimaima", "preimage__image__preimage",
    "The preimage of the image of a preimage under a function is the "
    "preimage.  Compare ~ funimacnv and ~ fimacnvinrn .",
    f"|- ( Fun F -> ( `' F \" {FPA} ) = {PA} )",
    [
        ("a", "funimacnv", "", f"|- ( Fun F -> {FPA} = ( A i^i ran F ) )"),
        ("b", "imaeq2d", "a", f"|- ( Fun F -> ( `' F \" {FPA} ) = "
         "( `' F \" ( A i^i ran F ) ) )"),
        ("c", "fimacnvinrn", "", f"|- ( Fun F -> {PA} = "
         "( `' F \" ( A i^i ran F ) ) )"),
        ("qed", "eqtr4d", "b c"),
    ],
)

AIP = f"( A i^i {PB} )"
funimainpreima = thm(
    "funimainpreima", "image__inter__preimage",
    "The image under a function of the intersection of a class with a "
    "preimage.  Compare ~ imainss .",
    f"|- ( Fun F -> ( F \" {AIP} ) = ( ( F \" A ) i^i B ) )",
    [
        ("s1", "inss1", "", f"|- {AIP} C_ A"),
        ("s2", "imass2", "s1", f"|- ( F \" {AIP} ) C_ ( F \" A )"),
        ("s3", "a1i", "s2", f"|- ( Fun F -> ( F \" {AIP} ) C_ "
         "( F \" A ) )"),
        ("t1", "inss2", "", f"|- {AIP} C_ {PB}"),
        ("t2", "imass2", "t1", f"|- ( F \" {AIP} ) C_ {FPB}"),
        ("t3", "funimacnvss", "", f"|- ( Fun F -> {FPB} C_ B )"),
        ("t4", "sstrid", "t2 t3"),
        ("u", "ssind", "s3 t4"),
        ("v", "imainss", "", f"|- ( ( F \" A ) i^i B ) C_ ( F \" {AIP} )"),
        ("v1", "a1i", "v", f"|- ( Fun F -> ( ( F \" A ) i^i B ) C_ "
         f"( F \" {AIP} ) )"),
        ("qed", "eqssd", "u v1"),
    ],
)

ADP = f"( A \\ {PB} )"
FADP = f"( F \" {ADP} )"
funimadifpreima = thm(
    "funimadifpreima", "image__sdiff__preimage",
    "The image under a function of the difference of a class and a "
    "preimage.  Compare ~ funimainpreima .",
    f"|- ( Fun F -> {FADP} = ( ( F \" A ) \\ B ) )",
    [
        ("d1", "funimainpreima", "", f"|- ( Fun F -> ( F \" ( {ADP} i^i "
         f"{PB} ) ) = ( {FADP} i^i B ) )"),
        ("e1", "disjdifr", "", f"|- ( {ADP} i^i {PB} ) = (/)"),
        ("e2", "imaeq2i", "e1", f"|- ( F \" ( {ADP} i^i {PB} ) ) = "
         "( F \" (/) )"),
        ("e3", "ima0", "", "|- ( F \" (/) ) = (/)"),
        ("e4", "eqtri", "e2 e3"),
        ("f", "eqtr3di", "d1 e4", f"|- ( Fun F -> ( {FADP} i^i B ) = (/) )"),
        ("g1", "difss", "", f"|- {ADP} C_ A"),
        ("g2", "imass2", "g1", f"|- {FADP} C_ ( F \" A )"),
        ("g3", "reldisj", "", f"|- ( {FADP} C_ ( F \" A ) -> ( ( {FADP} "
         f"i^i B ) = (/) <-> {FADP} C_ ( ( F \" A ) \\ B ) ) )"),
        ("g4", "ax-mp", "g2 g3"),
        ("sub", "sylib", "f g4"),
        ("h1", "inundif", "", f"|- ( ( A i^i {PB} ) u. {ADP} ) = A"),
        ("h2", "imaeq2i", "h1", f"|- ( F \" ( ( A i^i {PB} ) u. {ADP} ) ) "
         "= ( F \" A )"),
        ("h3", "imaundi", "", f"|- ( F \" ( ( A i^i {PB} ) u. {ADP} ) ) = "
         f"( ( F \" {AIP} ) u. {FADP} )"),
        ("h4", "eqtr3i", "h2 h3"),
        ("i1", "inss2", "", f"|- {AIP} C_ {PB}"),
        ("i2", "imass2", "i1", f"|- ( F \" {AIP} ) C_ {FPB}"),
        ("i3", "funimacnvss", "", f"|- ( Fun F -> {FPB} C_ B )"),
        ("i4", "sstrid", "i2 i3"),
        ("i5", "unss1", "", f"|- ( ( F \" {AIP} ) C_ B -> ( ( F \" {AIP} ) "
         f"u. {FADP} ) C_ ( B u. {FADP} ) )"),
        ("i6", "syl", "i4 i5"),
        ("i7", "eqsstrid", "h4 i6"),
        ("j", "ssundif", "", f"|- ( ( F \" A ) C_ ( B u. {FADP} ) <-> "
         f"( ( F \" A ) \\ B ) C_ {FADP} )"),
        ("sup", "sylib", "i7 j"),
        ("qed", "eqssd", "sub sup"),
    ],
)

DP = f"( dom F \\ {PA} )"
funimadmdifpreima = thm(
    "funimadmdifpreima", "image__compl__preimage",
    "The image under a function of the complement of a preimage in the "
    "domain is the complement in the range.  Compare ~ funimadifpreima .",
    f"|- ( Fun F -> ( F \" {DP} ) = ( ran F \\ A ) )",
    [
        ("a", "funimadifpreima", "", f"|- ( Fun F -> ( F \" {DP} ) = "
         "( ( F \" dom F ) \\ A ) )"),
        ("b", "imadmrn", "", "|- ( F \" dom F ) = ran F"),
        ("c", "difeq1i", "b", "|- ( ( F \" dom F ) \\ A ) = ( ran F \\ A )"),
        ("qed", "eqtrdi", "a c"),
    ],
)

PC = "( `' F \" C )"
fimacnvdif = thm(
    "fimacnvdif", "preimage__compl",
    "The preimage of a complement under a mapping is the complement of "
    "the preimage.  Compare ~ difpreima and ~ fimacnv .",
    f"|- ( F : A --> B -> ( `' F \" ( B \\ C ) ) = ( A \\ {PC} ) )",
    [
        ("a", "ffun", "", "|- ( F : A --> B -> Fun F )"),
        ("b", "difpreima", "", f"|- ( Fun F -> ( `' F \" ( B \\ C ) ) = "
         f"( {PB} \\ {PC} ) )"),
        ("c", "syl", "a b"),
        ("d", "fimacnv", "", f"|- ( F : A --> B -> {PB} = A )"),
        ("e", "difeq1d", "d", f"|- ( F : A --> B -> ( {PB} \\ {PC} ) = "
         f"( A \\ {PC} ) )"),
        ("qed", "eqtrd", "c e"),
    ],
)

imadifdmrn = thm(
    "imadifdmrn", "image__compl__eq__range__sdiff__image",
    "The image under a one-to-one function of the complement of a class "
    "in the domain is the complement of its image in the range.  Compare "
    "~ imadif .",
    "|- ( Fun `' F -> ( F \" ( dom F \\ A ) ) = ( ran F \\ ( F \" A ) ) )",
    [
        ("a", "imadif", "", "|- ( Fun `' F -> ( F \" ( dom F \\ A ) ) = "
         "( ( F \" dom F ) \\ ( F \" A ) ) )"),
        ("b", "imadmrn", "", "|- ( F \" dom F ) = ran F"),
        ("c", "difeq1i", "b", "|- ( ( F \" dom F ) \\ ( F \" A ) ) = "
         "( ran F \\ ( F \" A ) )"),
        ("qed", "eqtrdi", "a c"),
    ],
)

F1O = "F : A -1-1-onto-> B"
f1oimadif = thm(
    "f1oimadif", "image__compl__eq",
    "The image under a bijection of a complement is the complement of the "
    "image.  Compare ~ imadif .",
    f"|- ( {F1O} -> ( F \" ( A \\ C ) ) = ( B \\ ( F \" C ) ) )",
    [
        ("a", "f1ocnv", "", f"|- ( {F1O} -> `' F : B -1-1-onto-> A )"),
        ("b", "f1ofun", "", "|- ( `' F : B -1-1-onto-> A -> Fun `' F )"),
        ("c", "syl", "a b"),
        ("d", "imadif", "", "|- ( Fun `' F -> ( F \" ( A \\ C ) ) = "
         "( ( F \" A ) \\ ( F \" C ) ) )"),
        ("e", "syl", "c d"),
        ("f", "f1ofo", "", f"|- ( {F1O} -> F : A -onto-> B )"),
        ("g", "foima", "", "|- ( F : A -onto-> B -> ( F \" A ) = B )"),
        ("h", "syl", "f g"),
        ("i", "difeq1d", "h", f"|- ( {F1O} -> ( ( F \" A ) \\ ( F \" C ) ) "
         "= ( B \\ ( F \" C ) ) )"),
        ("qed", "eqtrd", "e i"),
    ],
)

H10 = "( Fun F /\\ A C_ ran F )"
sspreimab = thm(
    "sspreimab", "preimage__subset__preimage__iff",
    "For a subclass of the range of a function, inclusion of preimages is "
    "equivalent to inclusion.  Compare ~ sspreima and ~ funimass1 .",
    f"|- ( {H10} -> ( {PA} C_ {PB} <-> A C_ B ) )",
    [
        ("a", "funimass1", "", f"|- ( {H10} -> ( {PA} C_ {PB} -> "
         f"A C_ {FPB} ) )"),
        ("a1", "imp", "a"),
        ("b", "funimacnvss", "", f"|- ( Fun F -> {FPB} C_ B )"),
        ("b1", "adantr", "b", f"|- ( {H10} -> {FPB} C_ B )"),
        ("b2", "adantr", "b1", f"|- ( ( {H10} /\\ {PA} C_ {PB} ) -> "
         f"{FPB} C_ B )"),
        ("c", "sstrd", "a1 b2"),
        ("c1", "ex", "c"),
        ("d", "sspreima", "", f"|- ( ( Fun F /\\ A C_ B ) -> {PA} C_ {PB} )"),
        ("d1", "ex", "d"),
        ("d2", "adantr", "d1", f"|- ( {H10} -> ( A C_ B -> "
         f"{PA} C_ {PB} ) )"),
        ("qed", "impbid", "c1 d2"),
    ],
)

FO = "F : A -onto-> B"
H11 = f"( {FO} /\\ ( C C_ B /\\ D C_ B ) )"
PD = "( `' F \" D )"
fopreimaeq = thm(
    "fopreimaeq", "preimage__eq__preimage",
    "Under an onto function, preimages of subclasses of the codomain are "
    "equal iff the subclasses are.  Compare ~ foimacnv and ~ f1imaeq .",
    f"|- ( {H11} -> ( {PC} = {PD} <-> C = D ) )",
    [
        ("a", "foimacnv", "", f"|- ( ( {FO} /\\ C C_ B ) -> "
         f"( F \" {PC} ) = C )"),
        ("a1", "adantrr", "a", f"|- ( {H11} -> ( F \" {PC} ) = C )"),
        ("b", "foimacnv", "", f"|- ( ( {FO} /\\ D C_ B ) -> "
         f"( F \" {PD} ) = D )"),
        ("b1", "adantrl", "b", f"|- ( {H11} -> ( F \" {PD} ) = D )"),
        ("c", "eqeq12d", "a1 b1"),
        ("d", "imaeq2", "", f"|- ( {PC} = {PD} -> ( F \" {PC} ) = "
         f"( F \" {PD} ) )"),
        ("e", "imbitrid", "d c"),
        ("f", "imaeq2", "", f"|- ( C = D -> {PC} = {PD} )"),
        ("f1", "a1i", "f", f"|- ( {H11} -> ( C = D -> {PC} = {PD} ) )"),
        ("qed", "impbid", "e f1"),
    ],
)

DA = "( dom F \\ A )"
imaundifrn = thm(
    "imaundifrn", "image__union__image__compl__eq__range",
    "The images of a class and of its complement in the domain together "
    "make up the range.  Compare ~ imaundi and ~ imadmrn .",
    f"|- ( ( F \" A ) u. ( F \" {DA} ) ) = ran F",
    [
        ("a", "imaundi", "", f"|- ( F \" ( A u. {DA} ) ) = "
         f"( ( F \" A ) u. ( F \" {DA} ) )"),
        ("b0", "undif2", "", f"|- ( A u. {DA} ) = ( A u. dom F )"),
        ("b", "imaeq2i", "b0", f"|- ( F \" ( A u. {DA} ) ) = "
         "( F \" ( A u. dom F ) )"),
        ("c", "imaundi", "", "|- ( F \" ( A u. dom F ) ) = "
         "( ( F \" A ) u. ( F \" dom F ) )"),
        ("d0", "imadmrn", "", "|- ( F \" dom F ) = ran F"),
        ("d", "uneq2i", "d0", "|- ( ( F \" A ) u. ( F \" dom F ) ) = "
         "( ( F \" A ) u. ran F )"),
        ("e0", "imassrn", "", "|- ( F \" A ) C_ ran F"),
        ("e1", "ssequn1", "", "|- ( ( F \" A ) C_ ran F <-> "
         "( ( F \" A ) u. ran F ) = ran F )"),
        ("e", "mpbi", "e0 e1"),
        ("f1", "eqtri", "b c"),
        ("f2", "eqtri", "f1 d"),
        ("f3", "eqtri", "f2 e"),
        ("qed", "eqtr3i", "a f3"),
    ],
)

preimadisj = thm(
    "preimadisj", "preimage__eq__empty__iff",
    "The preimage of a class is empty iff the class is disjoint from the "
    "range.  Compare ~ imadisj .",
    f"|- ( {PA} = (/) <-> ( A i^i ran F ) = (/) )",
    [
        ("a", "imadisj", "", f"|- ( {PA} = (/) <-> ( dom `' F i^i A ) "
         "= (/) )"),
        ("b0", "df-rn", "", "|- ran F = dom `' F"),
        ("b1", "ineq2i", "b0", "|- ( A i^i ran F ) = ( A i^i dom `' F )"),
        ("b2", "incom", "", "|- ( dom `' F i^i A ) = ( A i^i dom `' F )"),
        ("b", "eqtr4i", "b2 b1"),
        ("c", "eqeq1i", "b", "|- ( ( dom `' F i^i A ) = (/) <-> "
         "( A i^i ran F ) = (/) )"),
        ("qed", "bitri", "a c"),
    ],
)

FAB = "( ( F \" A ) i^i B )"
imadisjpreima = thm(
    "imadisjpreima", "disjoint__image__left",
    "The image of a class is disjoint from a class iff the first class is "
    "disjoint from the preimage of the second.  Compare ~ imainss .",
    f"|- ( {FAB} = (/) <-> {AIP} = (/) )",
    [
        ("r0", "imainss", "", f"|- ( {PB} i^i A ) C_ ( `' F \" ( B i^i "
         "( `' `' F \" A ) ) )"),
        ("r1", "imacnvcnv", "", "|- ( `' `' F \" A ) = ( F \" A )"),
        ("r2", "ineq2i", "r1", "|- ( B i^i ( `' `' F \" A ) ) = "
         "( B i^i ( F \" A ) )"),
        ("r3", "imaeq2i", "r2", "|- ( `' F \" ( B i^i ( `' `' F \" A ) ) ) "
         "= ( `' F \" ( B i^i ( F \" A ) ) )"),
        ("r4", "sseqtri", "r0 r3"),
        ("r5", "incom", "", f"|- {AIP} = ( {PB} i^i A )"),
        ("r6", "eqsstri", "r5 r4"),
        ("s0", "incom", "", f"|- ( B i^i ( F \" A ) ) = {FAB}"),
        ("s1", "id", "", f"|- ( {FAB} = (/) -> {FAB} = (/) )"),
        ("s2", "eqtrid", "s0 s1"),
        ("s3", "imaeq2d", "s2", f"|- ( {FAB} = (/) -> ( `' F \" ( B i^i "
         "( F \" A ) ) ) = ( `' F \" (/) ) )"),
        ("s4", "ima0", "", "|- ( `' F \" (/) ) = (/)"),
        ("s5", "eqtrdi", "s3 s4"),
        ("s6", "sseq0", "", f"|- ( ( {AIP} C_ ( `' F \" ( B i^i "
         f"( F \" A ) ) ) /\\ ( `' F \" ( B i^i ( F \" A ) ) ) = (/) ) -> "
         f"{AIP} = (/) )"),
        ("s7", "mpan", "r6 s6"),
        ("fwd", "syl", "s5 s7"),
        ("t0", "imaeq2", "", f"|- ( {AIP} = (/) -> ( F \" {AIP} ) = "
         "( F \" (/) ) )"),
        ("t1", "ima0", "", "|- ( F \" (/) ) = (/)"),
        ("t2", "eqtrdi", "t0 t1"),
        ("t3", "imainss", "", f"|- {FAB} C_ ( F \" {AIP} )"),
        ("t4", "sseq0", "", f"|- ( ( {FAB} C_ ( F \" {AIP} ) /\\ "
         f"( F \" {AIP} ) = (/) ) -> {FAB} = (/) )"),
        ("t5", "mpan", "t3 t4"),
        ("bwd", "syl", "t2 t5"),
        ("qed", "impbii", "fwd bwd"),
    ],
)

imaindiss = thm(
    "imaindiss", "image__inter__subset",
    "The image of an intersection is a subclass of the intersection of the "
    "images.  Compare ~ imain and ~ inimass .",
    "|- ( A \" ( B i^i C ) ) C_ ( ( A \" B ) i^i ( A \" C ) )",
    [
        ("a", "inss1", "", "|- ( B i^i C ) C_ B"),
        ("a1", "imass2", "a", "|- ( A \" ( B i^i C ) ) C_ ( A \" B )"),
        ("b", "inss2", "", "|- ( B i^i C ) C_ C"),
        ("b1", "imass2", "b", "|- ( A \" ( B i^i C ) ) C_ ( A \" C )"),
        ("qed", "ssini", "a1 b1"),
    ],
)

H16 = f"{PA} = dom F"
preimaeqdm = thm(
    "preimaeqdm", "preimage__eq__univ__iff",
    "The preimage of a class under a function is the whole domain iff the "
    "range is a subclass of it.  Compare ~ cnvimassrndm .",
    f"|- ( Fun F -> ( {H16} <-> ran F C_ A ) )",
    [
        ("x1", "imaeq2", "", f"|- ( {H16} -> {FPA} = ( F \" dom F ) )"),
        ("x2", "imadmrn", "", "|- ( F \" dom F ) = ran F"),
        ("x3", "eqtrdi", "x1 x2"),
        ("x4", "sseq1d", "x3", f"|- ( {H16} -> ( {FPA} C_ A <-> "
         "ran F C_ A ) )"),
        ("x5", "biimpcd", "x4"),
        ("x6", "funimacnvss", "", f"|- ( Fun F -> {FPA} C_ A )"),
        ("fwd", "syl", "x6 x5"),
        ("y", "cnvimassrndm", "", f"|- ( ran F C_ A -> {H16} )"),
        ("bwd", "a1i", "y", f"|- ( Fun F -> ( ran F C_ A -> {H16} ) )"),
        ("qed", "impbid", "fwd bwd"),
    ],
)

GFA = "( ( G o. F ) \" A )"
imacoss = thm(
    "imacoss", "MapsTo.comp",
    "If ` F ` maps ` A ` into ` B ` and ` G ` maps ` B ` into ` C ` , then "
    "the composition maps ` A ` into ` C ` .  Compare ~ imaco .",
    f"|- ( ( ( F \" A ) C_ B /\\ ( G \" B ) C_ C ) -> {GFA} C_ C )",
    [
        ("a", "imaco", "", f"|- {GFA} = ( G \" ( F \" A ) )"),
        ("b", "imass2", "", "|- ( ( F \" A ) C_ B -> ( G \" ( F \" A ) ) "
         "C_ ( G \" B ) )"),
        ("c", "sstr", "", "|- ( ( ( G \" ( F \" A ) ) C_ ( G \" B ) /\\ "
         "( G \" B ) C_ C ) -> ( G \" ( F \" A ) ) C_ C )"),
        ("d", "sylan", "b c"),
        ("qed", "eqsstrid", "a d"),
    ],
    module=FUN,
)

ssimaco = thm(
    "ssimaco", "SurjOn.comp",
    "If the image of ` A ` under ` F ` includes ` B ` and the image of "
    "` B ` under ` G ` includes ` C ` , then the image of ` A ` under the "
    "composition includes ` C ` .  Compare ~ imaco .",
    f"|- ( ( B C_ ( F \" A ) /\\ C C_ ( G \" B ) ) -> C C_ {GFA} )",
    [
        ("a", "imass2", "", "|- ( B C_ ( F \" A ) -> ( G \" B ) C_ "
         "( G \" ( F \" A ) ) )"),
        ("b", "sstr", "", "|- ( ( C C_ ( G \" B ) /\\ ( G \" B ) C_ "
         "( G \" ( F \" A ) ) ) -> C C_ ( G \" ( F \" A ) ) )"),
        ("c", "sylan2", "a b"),
        ("d", "ancoms", "c"),
        ("e", "imaco", "", f"|- {GFA} = ( G \" ( F \" A ) )"),
        ("qed", "sseqtrrdi", "d e"),
    ],
    module=FUN,
)

ALL = [
    funimacnvss, funimacnvb, funpreimaima, funimainpreima, funimadifpreima,
    funimadmdifpreima, fimacnvdif, imadifdmrn, f1oimadif, sspreimab,
    fopreimaeq, imaundifrn, preimadisj, imadisjpreima, imaindiss, preimaeqdm,
    imacoss, ssimaco,
]
