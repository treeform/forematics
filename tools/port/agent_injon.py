"""Functions restricted to sets: Mathlib's InjOn, SurjOn, BijOn, EqOn and
LeftInvOn (Data.Set.Function).  InjOn is ` Fun `' ( F |` A ) `, MapsTo is
` ( F " A ) C_ B `, SurjOn is ` B C_ ( F " A ) `, BijOn is
` ( F |` A ) : A -1-1-onto-> B `, EqOn is ` ( F |` A ) = ( G |` A ) ` and
LeftInvOn is ` ( ( G o. F ) |` A ) = ( _I |` A ) `."""
AUTHOR = "opus"
FUN = "Mathlib.Data.Set.Function"


def thm(label, lean, text, concl, steps, hyps=(), module=FUN):
    """Packs one theorem."""
    return dict(
        label=label, lean=lean, module=module, text=text, hyps=list(hyps),
        concl=concl, steps=steps,
    )


FA = "( F |` A )"
FB = "( F |` B )"
FC = "( F |` C )"
IA = f"Fun `' {FA}"

# InjOn.mono
T = f"( {IA} /\\ B C_ A )"
funcnvresss = thm(
    "funcnvresss", "Set.InjOn.mono",
    "A function one-to-one on a set is one-to-one on every subset.  "
    "Compare ~ funres11 .",
    f"|- ( {T} -> Fun `' {FB} )",
    [
        ("a", "funres11", "", f"|- ( {IA} -> Fun `' ( {FA} |` B ) )"),
        ("a1", "adantr", "a", f"|- ( {T} -> Fun `' ( {FA} |` B ) )"),
        ("b", "resabs1", "", f"|- ( B C_ A -> ( {FA} |` B ) = {FB} )"),
        ("c", "cnveqd", "b"),
        ("d", "funeqd", "c"),
        ("d1", "adantl", "d", f"|- ( {T} -> ( Fun `' ( {FA} |` B ) <-> "
         f"Fun `' {FB} ) )"),
        ("qed", "mpbid", "a1 d1"),
    ],
)

# injOn_empty
funcnvres0 = thm(
    "funcnvres0", "Set.injOn__empty",
    "Every class is one-to-one on the empty set.",
    "|- Fun `' ( F |` (/) )",
    [
        ("a", "res0", "", "|- ( F |` (/) ) = (/)"),
        ("b", "cnveqi", "a"),
        ("c", "funeqi", "b"),
        ("d", "funcnv0", ""),
        ("qed", "mpbir", "d c"),
    ],
)

# injOn_singleton
K = '( F " { A } )'
KX = f"( {K} X. {{ A }} )"
funcnvressn = thm(
    "funcnvressn", "Set.injOn__singleton",
    "Every class is one-to-one on a singleton.  Compare ~ funcnvsn .",
    "|- Fun `' ( F |` { A } )",
    [
        ("a", "ressn", "", f"|- ( F |` {{ A }} ) = ( {{ A }} X. {K} )"),
        ("b", "cnveqi", "a"),
        ("c", "cnvxp", "", f"|- `' ( {{ A }} X. {K} ) = {KX}"),
        ("d", "eqtri", "b c"),
        ("e", "funeqi", "d"),
        ("f", "fconstg", "", f"|- ( A e. _V -> {KX} : {K} --> {{ A }} )"),
        ("f1", "ffun", "", f"|- ( {KX} : {K} --> {{ A }} -> Fun {KX} )"),
        ("g", "syl", "f f1"),
        ("h0", "snprc", "", "|- ( -. A e. _V <-> { A } = (/) )"),
        ("h", "biimpi", "h0"),
        ("i", "xpeq2d", "h", f"|- ( -. A e. _V -> {KX} = ( {K} X. (/) ) )"),
        ("j", "xp0", "", f"|- ( {K} X. (/) ) = (/)"),
        ("k", "eqtrdi", "i j"),
        ("l", "funeqd", "k"),
        ("m", "fun0", ""),
        ("n", "mpbiri", "m l"),
        ("o", "pm2.61i", "g n"),
        ("qed", "mpbir", "o e"),
    ],
)

# Disjoint.image
T3 = f"( Fun `' {FC} /\\ A C_ C /\\ B C_ C )"
Z = "( A i^i B ) = (/)"
IAB = '( ( F " A ) i^i ( F " B ) )'
imadisjres = thm(
    "imadisjres", "Disjoint.image",
    "The images of disjoint subsets of a set on which a function is "
    "one-to-one are disjoint.  Compare ~ imainres .",
    f"|- ( {T3} -> ( {Z} -> {IAB} = (/) ) )",
    [
        ("a", "imainres", "", f"|- ( {T3} -> ( F \" ( A i^i B ) ) = {IAB} )"),
        ("a1", "adantr", "a", f"|- ( ( {T3} /\\ {Z} ) -> "
         f"( F \" ( A i^i B ) ) = {IAB} )"),
        ("b", "imaeq2", "", f"|- ( {Z} -> ( F \" ( A i^i B ) ) = "
         "( F \" (/) ) )"),
        ("c", "ima0", "", "|- ( F \" (/) ) = (/)"),
        ("d", "eqtrdi", "b c"),
        ("d1", "adantl", "d", f"|- ( ( {T3} /\\ {Z} ) -> "
         "( F \" ( A i^i B ) ) = (/) )"),
        ("e", "eqtr3d", "a1 d1"),
        ("qed", "ex", "e"),
    ],
)

# InjOn.image_sdiff_subset
D = "( A \\ B )"
imadifres = thm(
    "imadifres", "Set.InjOn.image__sdiff__subset",
    "The image of a difference under a function one-to-one on the larger "
    "set.  Compare ~ imadif .",
    f"|- ( {T} -> ( F \" {D} ) = ( ( F \" A ) \\ ( F \" B ) ) )",
    [
        ("a", "imadif", "", f"|- ( {IA} -> ( {FA} \" {D} ) = "
         f"( ( {FA} \" A ) \\ ( {FA} \" B ) ) )"),
        ("h", "adantr", "a", f"|- ( {T} -> ( {FA} \" {D} ) = "
         f"( ( {FA} \" A ) \\ ( {FA} \" B ) ) )"),
        ("b", "difss", "", f"|- {D} C_ A"),
        ("c0", "resima2", "", f"|- ( {D} C_ A -> ( {FA} \" {D} ) = "
         f"( F \" {D} ) )"),
        ("c", "ax-mp", "b c0"),
        ("d", "ssid", "", "|- A C_ A"),
        ("e", "resima2", "", f"|- ( A C_ A -> ( {FA} \" A ) = "
         "( F \" A ) )"),
        ("f", "ax-mp", "d e"),
        ("g", "resima2", "", f"|- ( B C_ A -> ( {FA} \" B ) = "
         "( F \" B ) )"),
        ("i", "adantl", "g", f"|- ( {T} -> ( {FA} \" B ) = ( F \" B ) )"),
        ("j", "difeq2d", "i", f"|- ( {T} -> ( ( {FA} \" A ) \\ "
         f"( {FA} \" B ) ) = ( ( {FA} \" A ) \\ ( F \" B ) ) )"),
        ("k", "difeq1i", "f", f"|- ( ( {FA} \" A ) \\ ( F \" B ) ) = "
         "( ( F \" A ) \\ ( F \" B ) )"),
        ("l", "eqtrdi", "j k"),
        ("m", "eqtrd", "h l"),
        ("qed", "eqtr3id", "c m"),
    ],
)

# SurjOn.inter_inter
FU = "( F |` ( A u. B ) )"
TS = f"( Fun `' {FU} /\\ C C_ ( F \" A ) /\\ D C_ ( F \" B ) )"
ssimainres = thm(
    "ssimainres", "Set.SurjOn.inter__inter",
    "If ` C ` is covered by the image of ` A ` , ` D ` by the image of "
    "` B ` , and the function is one-to-one on ` ( A u. B ) ` , then "
    "` ( C i^i D ) ` is covered by the image of ` ( A i^i B ) ` .",
    f"|- ( {TS} -> ( C i^i D ) C_ ( F \" ( A i^i B ) ) )",
    [
        ("s1", "ssun1", "", "|- A C_ ( A u. B )"),
        ("s2", "ssun2", "", "|- B C_ ( A u. B )"),
        ("e0", "imainres", "", f"|- ( ( Fun `' {FU} /\\ A C_ ( A u. B ) "
         f"/\\ B C_ ( A u. B ) ) -> ( F \" ( A i^i B ) ) = {IAB} )"),
        ("e1", "mp3an23", "s1 s2 e0"),
        ("e2", "3ad2ant1", "e1", f"|- ( {TS} -> ( F \" ( A i^i B ) ) = "
         f"{IAB} )"),
        ("f", "ss2in", "", "|- ( ( C C_ ( F \" A ) /\\ D C_ ( F \" B ) ) "
         f"-> ( C i^i D ) C_ {IAB} )"),
        ("g", "3adant1", "f", f"|- ( {TS} -> ( C i^i D ) C_ {IAB} )"),
        ("qed", "sseqtrrd", "g e2"),
    ],
)

# InjOn.bijOn_image
TF = f"( F Fn A /\\ C C_ A /\\ Fun `' {FC} )"
IC = '( F " C )'
fncnvresf1o = thm(
    "fncnvresf1o", "Set.InjOn.bijOn__image",
    "A function one-to-one on a subset of its domain maps it bijectively "
    "onto its image.  Compare ~ f1ores .",
    f"|- ( {TF} -> {FC} : C -1-1-onto-> {IC} )",
    [
        ("a", "fnssres", "", f"|- ( ( F Fn A /\\ C C_ A ) -> {FC} Fn C )"),
        ("a1", "3adant3", "a", f"|- ( {TF} -> {FC} Fn C )"),
        ("b", "simp3", "", f"|- ( {TF} -> Fun `' {FC} )"),
        ("c", "f1orn", "", f"|- ( {FC} : C -1-1-onto-> ran {FC} <-> "
         f"( {FC} Fn C /\\ Fun `' {FC} ) )"),
        ("d", "sylanbrc", "a1 b c"),
        ("e", "df-ima", "", f"|- {IC} = ran {FC}"),
        ("f0", "f1oeq3", "", f"|- ( {IC} = ran {FC} -> ( {FC} : C "
         f"-1-1-onto-> {IC} <-> {FC} : C -1-1-onto-> ran {FC} ) )"),
        ("f", "ax-mp", "e f0"),
        ("qed", "sylibr", "d f"),
    ],
)

# BijOn.mk
H3 = f"( {IC} C_ D /\\ Fun `' {FC} /\\ D C_ {IC} )"
TM = f"( ( F Fn A /\\ C C_ A ) /\\ {H3} )"
fnresf1o = thm(
    "fnresf1o", "Set.BijOn.mk",
    "A function that maps ` C ` into ` D ` , is one-to-one on ` C ` and "
    "covers ` D ` maps ` C ` bijectively onto ` D ` .",
    f"|- ( {TM} -> {FC} : C -1-1-onto-> D )",
    [
        ("a", "simpll", "", f"|- ( {TM} -> F Fn A )"),
        ("b", "simplr", "", f"|- ( {TM} -> C C_ A )"),
        ("c", "simpr2", "", f"|- ( {TM} -> Fun `' {FC} )"),
        ("d", "fncnvresf1o", "", f"|- ( {TF} -> {FC} : C -1-1-onto-> {IC} )"),
        ("d1", "syl3anc", "a b c d"),
        ("e", "simpr1", "", f"|- ( {TM} -> {IC} C_ D )"),
        ("f", "simpr3", "", f"|- ( {TM} -> D C_ {IC} )"),
        ("g", "eqssd", "e f"),
        ("h", "f1oeq3d", "g", f"|- ( {TM} -> ( {FC} : C -1-1-onto-> {IC} "
         f"<-> {FC} : C -1-1-onto-> D ) )"),
        ("qed", "mpbid", "d1 h"),
    ],
)

# BijOn.image_eq
BA = f"{FA} : A -1-1-onto-> B"
f1oresima = thm(
    "f1oresima", "Set.BijOn.image__eq",
    "If ` F ` maps ` A ` bijectively onto ` B ` , then the image of ` A ` "
    "is ` B ` .  Compare ~ foima .",
    f"|- ( {BA} -> ( F \" A ) = B )",
    [
        ("a", "f1ofo", "", f"|- ( {BA} -> {FA} : A -onto-> B )"),
        ("b", "forn", "", f"|- ( {FA} : A -onto-> B -> ran {FA} = B )"),
        ("c", "syl", "a b"),
        ("d", "df-ima", "", f"|- ( F \" A ) = ran {FA}"),
        ("qed", "eqtrid", "d c"),
    ],
)

# BijOn.injOn
f1orescnvfun = thm(
    "f1orescnvfun", "Set.BijOn.injOn",
    "If ` F ` maps ` A ` bijectively onto ` B ` , then it is one-to-one "
    "on ` A ` .",
    f"|- ( {BA} -> {IA} )",
    [
        ("a", "f1of1", "", f"|- ( {BA} -> {FA} : A -1-1-> B )"),
        ("b0", "df-f1", "", f"|- ( {FA} : A -1-1-> B <-> "
         f"( {FA} : A --> B /\\ {IA} ) )"),
        ("b", "simprbi", "b0"),
        ("qed", "syl", "a b"),
    ],
)

# bijOn_empty
f1ores0 = thm(
    "f1ores0", "Set.bijOn__empty",
    "Every class maps the empty set bijectively onto the empty set.",
    "|- ( F |` (/) ) : (/) -1-1-onto-> (/)",
    [
        ("a", "res0", "", "|- ( F |` (/) ) = (/)"),
        ("b0", "f1oeq1", "", "|- ( ( F |` (/) ) = (/) -> ( ( F |` (/) ) : "
         "(/) -1-1-onto-> (/) <-> (/) : (/) -1-1-onto-> (/) ) )"),
        ("b", "ax-mp", "a b0"),
        ("c", "f1o0", ""),
        ("qed", "mpbir", "c b"),
    ],
)

# BijOn.subset_left
FAC = f"( {FA} |` C )"
TL = f"( {BA} /\\ C C_ A )"
f1oresres = thm(
    "f1oresres", "Set.BijOn.subset__left",
    "If ` F ` maps ` A ` bijectively onto ` B ` , it maps every subset of "
    "` A ` bijectively onto its image.  Compare ~ f1ores .",
    f"|- ( {TL} -> {FC} : C -1-1-onto-> {IC} )",
    [
        ("a", "f1of1", "", f"|- ( {BA} -> {FA} : A -1-1-> B )"),
        ("b", "f1ores", "", f"|- ( ( {FA} : A -1-1-> B /\\ C C_ A ) -> "
         f"{FAC} : C -1-1-onto-> ( {FA} \" C ) )"),
        ("c", "sylan", "a b"),
        ("d", "resabs1", "", f"|- ( C C_ A -> {FAC} = {FC} )"),
        ("e", "resima2", "", f"|- ( C C_ A -> ( {FA} \" C ) = {IC} )"),
        ("f", "f1oeq1d", "d", f"|- ( C C_ A -> ( {FAC} : C -1-1-onto-> "
         f"( {FA} \" C ) <-> {FC} : C -1-1-onto-> ( {FA} \" C ) ) )"),
        ("g", "f1oeq3d", "e", f"|- ( C C_ A -> ( {FC} : C -1-1-onto-> "
         f"( {FA} \" C ) <-> {FC} : C -1-1-onto-> {IC} ) )"),
        ("h", "bitrd", "f g"),
        ("i", "adantl", "h", f"|- ( {TL} -> ( {FAC} : C -1-1-onto-> "
         f"( {FA} \" C ) <-> {FC} : C -1-1-onto-> {IC} ) )"),
        ("qed", "mpbid", "c i"),
    ],
)

# EqOn.mono
GA = "( G |` A )"
GB = "( G |` B )"
EA = f"{FA} = {GA}"
TE = f"( {EA} /\\ B C_ A )"
reseqss = thm(
    "reseqss", "Set.EqOn.mono",
    "Two classes that agree on a set agree on every subset.",
    f"|- ( {TE} -> {FB} = {GB} )",
    [
        ("a", "reseq1", "", f"|- ( {EA} -> ( {FA} |` B ) = ( {GA} |` B ) )"),
        ("a1", "adantr", "a", f"|- ( {TE} -> ( {FA} |` B ) = "
         f"( {GA} |` B ) )"),
        ("b", "resabs1", "", f"|- ( B C_ A -> ( {FA} |` B ) = {FB} )"),
        ("b1", "adantl", "b", f"|- ( {TE} -> ( {FA} |` B ) = {FB} )"),
        ("c", "resabs1", "", f"|- ( B C_ A -> ( {GA} |` B ) = {GB} )"),
        ("c1", "adantl", "c", f"|- ( {TE} -> ( {GA} |` B ) = {GB} )"),
        ("qed", "3eqtr3d", "a1 b1 c1"),
    ],
)

# EqOn.image_eq
reseqima = thm(
    "reseqima", "Set.EqOn.image__eq",
    "Two classes that agree on a set have the same image of it.",
    f"|- ( {EA} -> ( F \" A ) = ( G \" A ) )",
    [
        ("a", "rneq", "", f"|- ( {EA} -> ran {FA} = ran {GA} )"),
        ("b", "df-ima", "", f"|- ( F \" A ) = ran {FA}"),
        ("c", "df-ima", "", f"|- ( G \" A ) = ran {GA}"),
        ("qed", "3eqtr4g", "a b c"),
    ],
)

# eqOn_union
FU2 = "( F |` ( A u. B ) )"
GU2 = "( G |` ( A u. B ) )"
EU = f"{FU2} = {GU2}"
EB = f"{FB} = {GB}"
resequn = thm(
    "resequn", "Set.eqOn__union",
    "Two classes agree on a union if and only if they agree on both sets.  "
    "Compare ~ eqfnun .",
    f"|- ( {EU} <-> ( {EA} /\\ {EB} ) )",
    [
        ("s1", "ssun1", "", "|- A C_ ( A u. B )"),
        ("r1", "reseqss", "", f"|- ( ( {EU} /\\ A C_ ( A u. B ) ) -> "
         f"{EA} )"),
        ("a", "mpan2", "s1 r1"),
        ("s2", "ssun2", "", "|- B C_ ( A u. B )"),
        ("r2", "reseqss", "", f"|- ( ( {EU} /\\ B C_ ( A u. B ) ) -> "
         f"{EB} )"),
        ("b", "mpan2", "s2 r2"),
        ("c", "jca", "a b"),
        ("d", "uneq12", "", f"|- ( ( {EA} /\\ {EB} ) -> ( {FA} u. {FB} ) "
         f"= ( {GA} u. {GB} ) )"),
        ("e", "resundi", "", f"|- {FU2} = ( {FA} u. {FB} )"),
        ("f", "resundi", "", f"|- {GU2} = ( {GA} u. {GB} )"),
        ("g", "3eqtr4g", "d e f"),
        ("qed", "impbii", "c g"),
    ],
)

# EqOn.comp_left
reseqco2 = thm(
    "reseqco2", "Set.EqOn.comp__left",
    "If two classes agree on a set, so do their composites with a third "
    "class on the left.",
    f"|- ( {EA} -> ( ( H o. F ) |` A ) = ( ( H o. G ) |` A ) )",
    [
        ("a", "coeq2", "", f"|- ( {EA} -> ( H o. {FA} ) = ( H o. {GA} ) )"),
        ("b", "resco", "", f"|- ( ( H o. F ) |` A ) = ( H o. {FA} )"),
        ("c", "resco", "", f"|- ( ( H o. G ) |` A ) = ( H o. {GA} )"),
        ("qed", "3eqtr4g", "a b c"),
    ],
)

# EqOn.comp_right
GBH = f"{GB} = ( H |` B )"
TR = f"( {GBH} /\\ ( F \" A ) C_ B )"
reseqco1 = thm(
    "reseqco1", "Set.EqOn.comp__right",
    "If two classes agree on ` B ` and ` F ` maps ` A ` into ` B ` , their "
    "composites with ` F ` agree on ` A ` .",
    f"|- ( {TR} -> ( ( G o. F ) |` A ) = ( ( H o. F ) |` A ) )",
    [
        ("a", "df-ima", "", f"|- ( F \" A ) = ran {FA}"),
        ("b", "sseq1i", "a", f"|- ( ( F \" A ) C_ B <-> ran {FA} C_ B )"),
        ("c0", "cores", "", f"|- ( ran {FA} C_ B -> ( {GB} o. {FA} ) = "
         f"( G o. {FA} ) )"),
        ("c", "sylbi", "b c0"),
        ("c1", "adantl", "c", f"|- ( {TR} -> ( {GB} o. {FA} ) = "
         f"( G o. {FA} ) )"),
        ("d0", "cores", "", f"|- ( ran {FA} C_ B -> ( ( H |` B ) o. {FA} ) "
         f"= ( H o. {FA} ) )"),
        ("d", "sylbi", "b d0"),
        ("d1", "adantl", "d", f"|- ( {TR} -> ( ( H |` B ) o. {FA} ) = "
         f"( H o. {FA} ) )"),
        ("e", "coeq1", "", f"|- ( {GBH} -> ( {GB} o. {FA} ) = "
         f"( ( H |` B ) o. {FA} ) )"),
        ("e1", "adantr", "e", f"|- ( {TR} -> ( {GB} o. {FA} ) = "
         f"( ( H |` B ) o. {FA} ) )"),
        ("g", "3eqtr3d", "e1 c1 d1"),
        ("h", "resco", "", f"|- ( ( G o. F ) |` A ) = ( G o. {FA} )"),
        ("i", "resco", "", f"|- ( ( H o. F ) |` A ) = ( H o. {FA} )"),
        ("qed", "3eqtr4g", "g h i"),
    ],
)

# LeftInvOn.image_image
L = "( ( G o. F ) |` A ) = ( _I |` A )"
GFA = '( G " ( F " A ) )'
imacoresid = thm(
    "imacoresid", "Set.LeftInvOn.image__image",
    "If ` G ` is a left inverse of ` F ` on ` A ` , then ` G ` maps the "
    "image of ` A ` under ` F ` back onto ` A ` .",
    f"|- ( {L} -> {GFA} = A )",
    [
        ("a", "rneq", "", f"|- ( {L} -> ran ( ( G o. F ) |` A ) = "
         "ran ( _I |` A ) )"),
        ("b", "rnresi", "", "|- ran ( _I |` A ) = A"),
        ("c", "eqtrdi", "a b"),
        ("d", "df-ima", "", "|- ( ( G o. F ) \" A ) = "
         "ran ( ( G o. F ) |` A )"),
        ("e", "imaco", "", f"|- ( ( G o. F ) \" A ) = {GFA}"),
        ("f", "eqtr3i", "e d"),
        ("qed", "eqtrid", "f c"),
    ],
)

# LeftInvOn.image_image'
LB = "( ( G o. F ) |` B ) = ( _I |` B )"
TB = f"( {L} /\\ B C_ A )"
imacoresidss = thm(
    "imacoresidss", "Set.LeftInvOn.image__image'",
    "If ` G ` is a left inverse of ` F ` on ` A ` , then ` G ` maps the "
    "image of a subset of ` A ` back onto it.",
    f"|- ( {TB} -> ( G \" ( F \" B ) ) = B )",
    [
        ("a", "reseqss", "", f"|- ( {TB} -> {LB} )"),
        ("b", "imacoresid", "", f"|- ( {LB} -> ( G \" ( F \" B ) ) = B )"),
        ("qed", "syl", "a b"),
    ],
)

# LeftInvOn.surjOn
TSO = f"( {L} /\\ ( F \" A ) C_ B )"
ssimacoresid = thm(
    "ssimacoresid", "Set.LeftInvOn.surjOn",
    "If ` G ` is a left inverse of ` F ` on ` A ` and ` F ` maps ` A ` "
    "into ` B ` , then the image of ` B ` under ` G ` covers ` A ` .",
    f"|- ( {TSO} -> A C_ ( G \" B ) )",
    [
        ("a", "imacoresid", "", f"|- ( {L} -> {GFA} = A )"),
        ("a1", "adantr", "a", f"|- ( {TSO} -> {GFA} = A )"),
        ("b", "imass2", "", f"|- ( ( F \" A ) C_ B -> {GFA} C_ "
         "( G \" B ) )"),
        ("b1", "adantl", "b", f"|- ( {TSO} -> {GFA} C_ ( G \" B ) )"),
        ("qed", "eqsstrrd", "a1 b1"),
    ],
)

# LeftInvOn.mapsTo
TMT = f"( {L} /\\ B C_ ( F \" A ) )"
coresidimass = thm(
    "coresidimass", "Set.LeftInvOn.mapsTo",
    "If ` G ` is a left inverse of ` F ` on ` A ` and ` B ` is covered by "
    "the image of ` A ` under ` F ` , then ` G ` maps ` B ` into ` A ` .",
    f"|- ( {TMT} -> ( G \" B ) C_ A )",
    [
        ("a", "imass2", "", f"|- ( B C_ ( F \" A ) -> ( G \" B ) C_ "
         f"{GFA} )"),
        ("a1", "adantl", "a", f"|- ( {TMT} -> ( G \" B ) C_ {GFA} )"),
        ("b", "imacoresid", "", f"|- ( {L} -> {GFA} = A )"),
        ("b1", "adantr", "b", f"|- ( {TMT} -> {GFA} = A )"),
        ("qed", "sseqtrd", "a1 b1"),
    ],
)

# LeftInvOn.injOn
TI = f"( F Fn C /\\ A C_ C /\\ {L} )"
coresidcnvfun = thm(
    "coresidcnvfun", "Set.LeftInvOn.injOn",
    "A function with a left inverse on a subset of its domain is one-to-one "
    "on it.  Compare ~ fcof1 .",
    f"|- ( {TI} -> {IA} )",
    [
        ("a", "fnssres", "", f"|- ( ( F Fn C /\\ A C_ C ) -> {FA} Fn A )"),
        ("a1", "3adant3", "a", f"|- ( {TI} -> {FA} Fn A )"),
        ("b", "dffn3", "", f"|- ( {FA} Fn A <-> {FA} : A --> ran {FA} )"),
        ("c", "sylib", "a1 b"),
        ("d", "resco", "", f"|- ( ( G o. F ) |` A ) = ( G o. {FA} )"),
        ("e", "simp3", "", f"|- ( {TI} -> {L} )"),
        ("f", "eqtr3id", "d e"),
        ("g0", "fcof1", "", f"|- ( ( {FA} : A --> ran {FA} /\\ "
         f"( G o. {FA} ) = ( _I |` A ) ) -> {FA} : A -1-1-> ran {FA} )"),
        ("g", "syl2anc", "c f g0"),
        ("h0", "df-f1", "", f"|- ( {FA} : A -1-1-> ran {FA} <-> "
         f"( {FA} : A --> ran {FA} /\\ {IA} ) )"),
        ("h", "simprbi", "h0"),
        ("qed", "syl", "g h"),
    ],
)

# InvOn.bijOn
R = "( ( F o. G ) |` B ) = ( _I |` B )"
TV = (f"( ( F Fn C /\\ A C_ C ) /\\ ( {L} /\\ {R} ) /\\ "
      "( ( F \" A ) C_ B /\\ ( G \" B ) C_ A ) )")
coresidf1o = thm(
    "coresidf1o", "Set.InvOn.bijOn",
    "If ` G ` is a left inverse of ` F ` on ` A ` and a right inverse on "
    "` B ` , ` F ` maps ` A ` into ` B ` and ` G ` maps ` B ` into ` A ` , "
    "then ` F ` maps ` A ` bijectively onto ` B ` .",
    f"|- ( {TV} -> {FA} : A -1-1-onto-> B )",
    [
        ("fn", "simp1l", "", f"|- ( {TV} -> F Fn C )"),
        ("ss", "simp1r", "", f"|- ( {TV} -> A C_ C )"),
        ("l", "simp2l", "", f"|- ( {TV} -> {L} )"),
        ("r", "simp2r", "", f"|- ( {TV} -> {R} )"),
        ("m", "simp3l", "", f"|- ( {TV} -> ( F \" A ) C_ B )"),
        ("m2", "simp3r", "", f"|- ( {TV} -> ( G \" B ) C_ A )"),
        ("i0", "coresidcnvfun", "", f"|- ( {TI} -> {IA} )"),
        ("i", "syl3anc", "fn ss l i0"),
        ("s0", "ssimacoresid", "", f"|- ( ( {R} /\\ ( G \" B ) C_ A ) -> "
         "B C_ ( F \" A ) )"),
        ("s", "syl2anc", "r m2 s0"),
        ("j", "3jca", "m i s", f"|- ( {TV} -> ( ( F \" A ) C_ B /\\ {IA} "
         "/\\ B C_ ( F \" A ) ) )"),
        ("k", "jca", "fn ss", f"|- ( {TV} -> ( F Fn C /\\ A C_ C ) )"),
        ("b0", "fnresf1o", "", f"|- ( ( ( F Fn C /\\ A C_ C ) /\\ "
         f"( ( F \" A ) C_ B /\\ {IA} /\\ B C_ ( F \" A ) ) ) -> "
         f"{FA} : A -1-1-onto-> B )"),
        ("qed", "syl2anc", "k j b0"),
    ],
)

ALL = [
    funcnvresss, funcnvres0, funcnvressn, imadisjres, imadifres, ssimainres,
    fncnvresf1o, fnresf1o, f1oresima, f1orescnvfun, f1ores0, f1oresres,
    reseqss, reseqima, resequn, reseqco2, reseqco1, imacoresid,
    imacoresidss, ssimacoresid, coresidimass, coresidcnvfun, coresidf1o,
]
