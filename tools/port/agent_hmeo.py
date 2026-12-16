"""Homeomorphisms, from Mathlib.Topology.Homeomorph."""
AUTHOR = "opus"
DEFS = "Mathlib.Topology.Homeomorph.Defs"
LEMS = "Mathlib.Topology.Homeomorph.Lemmas"
HX = ("1", "|- X = U. J")
HY = ("2", "|- Y = U. K")
HF = "F e. ( J Homeo K )"
F1O = "F : X -1-1-onto-> Y"
FO1 = ("f", "hmeof1o", "1 2", f"|- ( {HF} -> {F1O} )")


def thm(label, lean, text, ante, concl, steps, hyps=(HX, HY), dv=None,
        module=DEFS):
    """Packs one closed theorem."""
    t = dict(
        label=label, lean="Homeomorph." + lean, module=module, text=text,
        hyps=list(hyps), concl=f"|- ( {ante} -> {concl} )", steps=steps,
    )
    if dv:
        t["dvlines"] = dv
    return t


hmeocnvcnv = thm(
    "hmeocnvcnv", "symm__symm",
    "The converse of the converse of a homeomorphism is itself.  Compare "
    "~ hmeocnv .",
    HF, "`' `' F = F",
    [
        FO1,
        ("r", "f1orel", "", f"|- ( {F1O} -> Rel F )"),
        ("r1", "syl", "f r"),
        ("d", "dfrel2", "", "|- ( Rel F <-> `' `' F = F )"),
        ("qed", "sylib", "r1 d"),
    ],
)

hmeocnvfv1 = thm(
    "hmeocnvfv1", "symm__apply__apply",
    "The converse of a homeomorphism undoes it.  Compare ~ f1ocnvfv1 .",
    f"( {HF} /\\ A e. X )", "( `' F ` ( F ` A ) ) = A",
    [
        FO1,
        ("v", "f1ocnvfv1", "", f"|- ( ( {F1O} /\\ A e. X ) -> "
         "( `' F ` ( F ` A ) ) = A )"),
        ("qed", "sylan", "f v"),
    ],
)

hmeocnvfv2 = thm(
    "hmeocnvfv2", "apply__symm__apply",
    "A homeomorphism undoes its converse.  Compare ~ f1ocnvfv2 .",
    f"( {HF} /\\ A e. Y )", "( F ` ( `' F ` A ) ) = A",
    [
        FO1,
        ("v", "f1ocnvfv2", "", f"|- ( ( {F1O} /\\ A e. Y ) -> "
         "( F ` ( `' F ` A ) ) = A )"),
        ("qed", "sylan", "f v"),
    ],
)

hmeoimacnv = thm(
    "hmeoimacnv", "image__preimage",
    "The image under a homeomorphism of the preimage of a set of the "
    "target is the set.  Compare ~ foimacnv .",
    f"( {HF} /\\ A C_ Y )", "( F \" ( `' F \" A ) ) = A",
    [
        FO1,
        ("o", "f1ofo", "", f"|- ( {F1O} -> F : X -onto-> Y )"),
        ("o1", "syl", "f o"),
        ("v", "foimacnv", "", "|- ( ( F : X -onto-> Y /\\ A C_ Y ) -> "
         "( F \" ( `' F \" A ) ) = A )"),
        ("qed", "sylan", "o1 v"),
    ],
)

hmeocnvima = thm(
    "hmeocnvima", "preimage__image",
    "The preimage under a homeomorphism of the image of a set of the "
    "source is the set.  Compare ~ f1imacnv .",
    f"( {HF} /\\ A C_ X )", "( `' F \" ( F \" A ) ) = A",
    [
        FO1,
        ("o", "f1of1", "", f"|- ( {F1O} -> F : X -1-1-> Y )"),
        ("o1", "syl", "f o"),
        ("v", "f1imacnv", "", "|- ( ( F : X -1-1-> Y /\\ A C_ X ) -> "
         "( `' F \" ( F \" A ) ) = A )"),
        ("qed", "sylan", "o1 v"),
    ],
)

hmeoimadif = thm(
    "hmeoimadif", "image__compl",
    "A homeomorphism maps the complement of a set to the complement of its "
    "image.  Compare ~ imadif .",
    HF, "( F \" ( X \\ A ) ) = ( Y \\ ( F \" A ) )",
    [
        FO1,
        ("d", "dff1o3", "", f"|- ( {F1O} <-> ( F : X -onto-> Y /\\ "
         "Fun `' F ) )"),
        ("d1", "sylib", "f d"),
        ("fo", "simpld", "d1"),
        ("fu", "simprd", "d1"),
        ("i", "imadif", "", "|- ( Fun `' F -> ( F \" ( X \\ A ) ) = "
         "( ( F \" X ) \\ ( F \" A ) ) )"),
        ("i1", "syl", "fu i"),
        ("m", "foima", "", "|- ( F : X -onto-> Y -> ( F \" X ) = Y )"),
        ("m1", "syl", "fo m"),
        ("m2", "difeq1d", "m1", f"|- ( {HF} -> ( ( F \" X ) \\ ( F \" A ) "
         ") = ( Y \\ ( F \" A ) ) )"),
        ("qed", "eqtrd", "i1 m2"),
    ],
)

A1 = f"( {HF} /\\ G : Z --> X )"
FG = "( F o. G )"
P1 = f"( {A1} /\\ {FG} e. ( L Cn K ) )"
Q1 = f"( {A1} /\\ G e. ( L Cn J ) )"
hmeocnco1 = thm(
    "hmeocnco1", "comp__continuous__iff",
    "A function followed by a homeomorphism is continuous iff the function "
    "is.  Compare ~ cnco .",
    A1, f"( {FG} e. ( L Cn K ) <-> G e. ( L Cn J ) )",
    [
        ("c", "hmeocnvcn", "", f"|- ( {HF} -> `' F e. ( K Cn J ) )"),
        ("c1", "ad2antrr", "c", f"|- ( {P1} -> `' F e. ( K Cn J ) )"),
        ("g", "simpr", "", f"|- ( {P1} -> {FG} e. ( L Cn K ) )"),
        ("co", "cnco", "", f"|- ( ( {FG} e. ( L Cn K ) /\\ `' F e. "
         f"( K Cn J ) ) -> ( `' F o. {FG} ) e. ( L Cn J ) )"),
        ("co1", "syl2anc", "g c1 co"),
        ("as", "coass", "", f"|- ( ( `' F o. F ) o. G ) = ( `' F o. {FG} )"),
        FO1,
        ("cc", "f1ococnv1", "", f"|- ( {F1O} -> ( `' F o. F ) = "
         "( _I |` X ) )"),
        ("cc1", "syl", "f cc"),
        ("cc2", "coeq1d", "cc1", f"|- ( {HF} -> ( ( `' F o. F ) o. G ) = "
         "( ( _I |` X ) o. G ) )"),
        ("cc3", "adantr", "cc2", f"|- ( {A1} -> ( ( `' F o. F ) o. G ) = "
         "( ( _I |` X ) o. G ) )"),
        ("gf", "simpr", "", f"|- ( {A1} -> G : Z --> X )"),
        ("fi", "fcoi2", "", "|- ( G : Z --> X -> ( ( _I |` X ) o. G ) = "
         "G )"),
        ("fi1", "syl", "gf fi"),
        ("e1", "eqtrd", "cc3 fi1"),
        ("e2", "eqtr3id", "as e1"),
        ("e3", "adantr", "e2", f"|- ( {P1} -> ( `' F o. {FG} ) = G )"),
        ("fw1", "eqeltrrd", "e3 co1"),
        ("fw", "ex", "fw1"),
        ("h", "hmeocn", "", f"|- ( {HF} -> F e. ( J Cn K ) )"),
        ("h1", "ad2antrr", "h", f"|- ( {Q1} -> F e. ( J Cn K ) )"),
        ("gc", "simpr", "", f"|- ( {Q1} -> G e. ( L Cn J ) )"),
        ("bk", "cnco", "", "|- ( ( G e. ( L Cn J ) /\\ F e. ( J Cn K ) ) "
         f"-> {FG} e. ( L Cn K ) )"),
        ("bk1", "syl2anc", "gc h1 bk"),
        ("bw", "ex", "bk1"),
        ("qed", "impbid", "fw bw"),
    ],
)

A2 = f"( {HF} /\\ G : Y --> Z )"
GF = "( G o. F )"
P2 = f"( {A2} /\\ {GF} e. ( J Cn L ) )"
Q2 = f"( {A2} /\\ G e. ( K Cn L ) )"
hmeocnco2 = thm(
    "hmeocnco2", "comp__continuous__iff'",
    "A homeomorphism followed by a function is continuous iff the function "
    "is.  Compare ~ hmeocnco1 .",
    A2, f"( {GF} e. ( J Cn L ) <-> G e. ( K Cn L ) )",
    [
        ("c", "hmeocnvcn", "", f"|- ( {HF} -> `' F e. ( K Cn J ) )"),
        ("c1", "ad2antrr", "c", f"|- ( {P2} -> `' F e. ( K Cn J ) )"),
        ("g", "simpr", "", f"|- ( {P2} -> {GF} e. ( J Cn L ) )"),
        ("co", "cnco", "", f"|- ( ( `' F e. ( K Cn J ) /\\ {GF} e. "
         f"( J Cn L ) ) -> ( {GF} o. `' F ) e. ( K Cn L ) )"),
        ("co1", "syl2anc", "c1 g co"),
        ("as", "coass", "", f"|- ( {GF} o. `' F ) = ( G o. ( F o. `' F ) )"),
        FO1,
        ("cc", "f1ococnv2", "", f"|- ( {F1O} -> ( F o. `' F ) = "
         "( _I |` Y ) )"),
        ("cc1", "syl", "f cc"),
        ("cc2", "coeq2d", "cc1", f"|- ( {HF} -> ( G o. ( F o. `' F ) ) = "
         "( G o. ( _I |` Y ) ) )"),
        ("cc3", "adantr", "cc2", f"|- ( {A2} -> ( G o. ( F o. `' F ) ) = "
         "( G o. ( _I |` Y ) ) )"),
        ("gf", "simpr", "", f"|- ( {A2} -> G : Y --> Z )"),
        ("fi", "fcoi1", "", "|- ( G : Y --> Z -> ( G o. ( _I |` Y ) ) = "
         "G )"),
        ("fi1", "syl", "gf fi"),
        ("e1", "eqtrd", "cc3 fi1"),
        ("e2", "eqtrid", "as e1"),
        ("e3", "adantr", "e2", f"|- ( {P2} -> ( {GF} o. `' F ) = G )"),
        ("fw1", "eqeltrrd", "e3 co1"),
        ("fw", "ex", "fw1"),
        ("h", "hmeocn", "", f"|- ( {HF} -> F e. ( J Cn K ) )"),
        ("h1", "ad2antrr", "h", f"|- ( {Q2} -> F e. ( J Cn K ) )"),
        ("gc", "simpr", "", f"|- ( {Q2} -> G e. ( K Cn L ) )"),
        ("bk", "cnco", "", "|- ( ( F e. ( J Cn K ) /\\ G e. ( K Cn L ) ) "
         f"-> {GF} e. ( J Cn L ) )"),
        ("bk1", "syl2anc", "h1 gc bk"),
        ("bw", "ex", "bk1"),
        ("qed", "impbid", "fw bw"),
    ],
)

JA = "( J |`t A )"
KF = "( K |`t ( F \" A ) )"
AX = f"( {HF} /\\ A C_ X )"


def image(label, lean, text, cls, hmph):
    """Returns the image form for a property preserved by homeomorphism."""
    return thm(
        label, lean, text, AX, f"( {JA} e. {cls} <-> {KF} e. {cls} )",
        [
            ("r", "hmeores", "1", f"|- ( {AX} -> ( F |` A ) e. ( {JA} Homeo "
             f"{KF} ) )"),
            ("h", "hmphi", "", f"|- ( ( F |` A ) e. ( {JA} Homeo {KF} ) -> "
             f"{JA} ~= {KF} )"),
            ("h1", "syl", "r h"),
            ("c", hmph, "", f"|- ( {JA} ~= {KF} -> ( {JA} e. {cls} -> {KF} "
             f"e. {cls} ) )"),
            ("c1", "syl", "h1 c"),
            ("s", "hmphsym", "", f"|- ( {JA} ~= {KF} -> {KF} ~= {JA} )"),
            ("s1", "syl", "h1 s"),
            ("d", hmph, "", f"|- ( {KF} ~= {JA} -> ( {KF} e. {cls} -> {JA} "
             f"e. {cls} ) )"),
            ("d1", "syl", "s1 d"),
            ("qed", "impbid", "c1 d1"),
        ],
        hyps=[HX], module=LEMS,
    )


def preimage(label, lean, text, cls, img):
    """Returns the preimage form, from the image form for the converse."""
    ay = f"( {HF} /\\ A C_ Y )"
    jf = "( J |`t ( `' F \" A ) )"
    return thm(
        label, lean, text, ay, f"( {jf} e. {cls} <-> ( K |`t A ) e. {cls} )",
        [
            ("c", "hmeocnv", "", f"|- ( {HF} -> `' F e. ( K Homeo J ) )"),
            ("m", img, "1", f"|- ( ( `' F e. ( K Homeo J ) /\\ A C_ Y ) -> "
             f"( ( K |`t A ) e. {cls} <-> {jf} e. {cls} ) )"),
            ("m1", "sylan", "c m"),
            ("qed", "bicomd", "m1"),
        ],
        hyps=[("1", "|- Y = U. K")], module=LEMS,
    )


hmeocmp = image(
    "hmeocmp", "isCompact__image",
    "A subspace is compact iff its image under a homeomorphism is.  "
    "Compare ~ cmphmph and ~ hmeores .",
    "Comp", "cmphmph",
)
hmeocnvcmp = preimage(
    "hmeocnvcmp", "isCompact__preimage",
    "A subspace of the target of a homeomorphism is compact iff its "
    "preimage is.  Compare ~ hmeocmp .",
    "Comp", "hmeocmp",
)
hmeoconn = image(
    "hmeoconn", "isPreconnected__image",
    "A subspace is connected iff its image under a homeomorphism is.  "
    "Compare ~ connhmph and ~ hmeores .",
    "Conn", "connhmph",
)
hmeocnvconn = preimage(
    "hmeocnvconn", "isPreconnected__preimage",
    "A subspace of the target of a homeomorphism is connected iff its "
    "preimage is.  Compare ~ hmeoconn .",
    "Conn", "hmeoconn",
)


def same(label, lean, text, tj, tk, hmph):
    """Returns the form for a topology type preserved by homeomorphism."""
    return thm(
        label, lean, text, HF, f"( J = {tj} <-> K = {tk} )",
        [
            ("h", "hmphi", "", f"|- ( {HF} -> J ~= K )"),
            ("s", "hmphsym", "", "|- ( J ~= K -> K ~= J )"),
            ("s1", "syl", "h s"),
            ("b", "breq2", "", f"|- ( J = {tj} -> ( K ~= J <-> "
             f"K ~= {tj} ) )"),
            ("b1", "syl5ibcom", "s1 b"),
            ("d", hmph, "2", f"|- ( K ~= {tj} -> K = {tk} )"),
            ("fw", "syl6", "b1 d"),
            ("r", "breq2", "", f"|- ( K = {tk} -> ( J ~= K <-> "
             f"J ~= {tk} ) )"),
            ("r1", "syl5ibcom", "h r"),
            ("e", hmph, "1", f"|- ( J ~= {tk} -> J = {tj} )"),
            ("bw", "syl6", "r1 e"),
            ("qed", "impbid", "fw bw"),
        ],
    )


hmeodis = same(
    "hmeodis", "discreteTopology__iff",
    "The source of a homeomorphism is discrete iff the target is.  "
    "Compare ~ hmphdis .",
    "~P X", "~P Y", "hmphdis",
)
hmeoindis = same(
    "hmeoindis", "indiscreteTopology__iff",
    "The source of a homeomorphism is indiscrete iff the target is.  "
    "Compare ~ hmphindis .",
    "{ (/) , X }", "{ (/) , Y }", "hmphindis",
)

ALL = [
    hmeocnvcnv, hmeocnvfv1, hmeocnvfv2, hmeoimacnv, hmeocnvima, hmeoimadif,
    hmeocnco1, hmeocnco2, hmeocmp, hmeocnvcmp, hmeoconn, hmeocnvconn,
    hmeodis, hmeoindis,
]
