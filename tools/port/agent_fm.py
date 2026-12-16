"""Membership facts for image filters, from Mathlib."""
AUTHOR = "opus"
MAP = "Mathlib.Order.Filter.Map"
H = "( X e. A /\\ L e. ( Fil ` Y ) /\\ F : Y --> X )"
FM = "( ( X FilMap F ) ` L )"
PRE = "( `' F \" S )"
DV = ["$d x A $.", "$d x F $.", "$d x L $.", "$d x S $.", "$d x X $.",
      "$d x Y $."]


def fmel(lv, sv):
    """Returns the fmelpreima instance for filter lv and set sv."""
    h = f"( X e. A /\\ {lv} e. ( Fil ` Y ) /\\ F : Y --> X )"
    return (f"|- ( {h} -> ( {sv} e. ( ( X FilMap F ) ` {lv} ) <-> "
            f"( {sv} C_ X /\\ ( `' F \" {sv} ) e. {lv} ) ) )")


Q = f"( {H} /\\ x e. L )"
fmelpreima = dict(
    label="fmelpreima", lean="mem__map", module=MAP,
    text="A set belongs to the image of a filter if and only if it is a "
    "subset of the codomain whose preimage belongs to the filter.  "
    "Compare ~ elfm .",
    hyps=[],
    concl=f"|- ( {H} -> ( S e. {FM} <-> ( S C_ X /\\ {PRE} e. L ) ) )",
    dvlines=DV,
    steps=[
        ("xa", "simp1", "", f"|- ( {H} -> X e. A )"),
        ("l", "simp2", "", f"|- ( {H} -> L e. ( Fil ` Y ) )"),
        ("ff", "simp3", "", f"|- ( {H} -> F : Y --> X )"),
        ("lfb", "filfbas", "", "|- ( L e. ( Fil ` Y ) -> L e. ( fBas ` Y ) )"),
        ("lb", "syl", "l lfb"),
        ("el", "elfm", "", f"|- ( ( X e. A /\\ L e. ( fBas ` Y ) /\\ "
         f"F : Y --> X ) -> ( S e. {FM} <-> ( S C_ X /\\ "
         "E. x e. L ( F \" x ) C_ S ) ) )"),
        ("e1", "syl3anc", "xa lb ff el"),
        ("dm", "fdm", "", "|- ( F : Y --> X -> dom F = Y )"),
        ("dm1", "syl", "ff dm"),
        ("cs", "cnvimass", "", f"|- {PRE} C_ dom F"),
        ("py", "sseqtrid", "cs dm1"),
        ("es", "elfilss", "", f"|- ( ( L e. ( Fil ` Y ) /\\ {PRE} C_ Y ) -> "
         f"( {PRE} e. L <-> E. x e. L x C_ {PRE} ) )"),
        ("pe", "syl2anc", "l py es"),
        # For x in L, ( F " x ) C_ S <-> x C_ ( `' F " S ) .
        ("ql", "simpl2", "", f"|- ( {Q} -> L e. ( Fil ` Y ) )"),
        ("qx", "simpr", "", f"|- ( {Q} -> x e. L )"),
        ("fl", "filelss", "", "|- ( ( L e. ( Fil ` Y ) /\\ x e. L ) -> "
         "x C_ Y )"),
        ("xy", "syl2anc", "ql qx fl"),
        ("qf", "simpl3", "", f"|- ( {Q} -> F : Y --> X )"),
        ("qdm", "syl", "qf dm"),
        ("xd", "sseqtrrd", "xy qdm"),
        ("fun", "ffun", "", "|- ( F : Y --> X -> Fun F )"),
        ("qfun", "syl", "qf fun"),
        ("fi", "funimass3", "", "|- ( ( Fun F /\\ x C_ dom F ) -> "
         f"( ( F \" x ) C_ S <-> x C_ {PRE} ) )"),
        ("qi", "syl2anc", "qfun xd fi"),
        ("rx", "rexbidva", "qi"),
        ("r2", "bitr4d", "rx pe"),
        ("r3", "anbi2d", "r2", f"|- ( {H} -> ( ( S C_ X /\\ E. x e. L "
         f"( F \" x ) C_ S ) <-> ( S C_ X /\\ {PRE} e. L ) ) )"),
        ("qed", "bitrd", "e1 r3"),
    ],
)

fmrnel = dict(
    label="fmrnel", lean="range__mem__map", module=MAP,
    text="The range of a function belongs to the image of any filter under "
    "it.",
    hyps=[],
    concl=f"|- ( {H} -> ran F e. {FM} )",
    steps=[
        ("ff", "simp3", "", f"|- ( {H} -> F : Y --> X )"),
        ("l", "simp2", "", f"|- ( {H} -> L e. ( Fil ` Y ) )"),
        ("m", "fmelpreima", "", fmel("L", "ran F")),
        ("rn", "frn", "", "|- ( F : Y --> X -> ran F C_ X )"),
        ("rx", "syl", "ff rn"),
        ("c", "cnvimarndm", "", "|- ( `' F \" ran F ) = dom F"),
        ("dm", "fdm", "", "|- ( F : Y --> X -> dom F = Y )"),
        ("dm1", "syl", "ff dm"),
        ("c1", "eqtrid", "c dm1"),
        ("t", "filtop", "", "|- ( L e. ( Fil ` Y ) -> Y e. L )"),
        ("yl", "syl", "l t"),
        ("pl", "eqeltrd", "c1 yl"),
        ("j", "jca", "rx pl"),
        ("qed", "mpbird", "j m"),
    ],
)

H3 = "( ( X e. A /\\ L e. ( Fil ` Y ) /\\ F : Y -1-1-> X ) /\\ S C_ Y )"
fmimaelb = dict(
    label="fmimaelb", lean="image__mem__map__iff", module=MAP,
    text="For a one-to-one function, the image of a set belongs to the "
    "image of a filter if and only if the set belongs to the filter.  "
    "Compare ~ imaelfm .",
    hyps=[],
    concl=f"|- ( {H3} -> ( ( F \" S ) e. {FM} <-> S e. L ) )",
    steps=[
        ("xa", "simpl1", "", f"|- ( {H3} -> X e. A )"),
        ("l", "simpl2", "", f"|- ( {H3} -> L e. ( Fil ` Y ) )"),
        ("f1", "simpl3", "", f"|- ( {H3} -> F : Y -1-1-> X )"),
        ("sy", "simpr", "", f"|- ( {H3} -> S C_ Y )"),
        ("f1f", "f1f", "", "|- ( F : Y -1-1-> X -> F : Y --> X )"),
        ("ff", "syl", "f1 f1f"),
        ("m", "fmelpreima", "", fmel("L", "( F \" S )")),
        ("m1", "syl3anc", "xa l ff m"),
        ("c", "f1imacnv", "", "|- ( ( F : Y -1-1-> X /\\ S C_ Y ) -> "
         "( `' F \" ( F \" S ) ) = S )"),
        ("c1", "syl2anc", "f1 sy c"),
        ("c2", "eleq1d", "c1", f"|- ( {H3} -> ( ( `' F \" ( F \" S ) ) "
         "e. L <-> S e. L ) )"),
        ("im", "imassrn", "", "|- ( F \" S ) C_ ran F"),
        ("rn", "frn", "", "|- ( F : Y --> X -> ran F C_ X )"),
        ("rx", "syl", "ff rn"),
        ("ix", "sstrid", "im rx"),
        ("b1", "biantrurd", "ix", f"|- ( {H3} -> ( ( `' F \" ( F \" S ) ) "
         "e. L <-> ( ( F \" S ) C_ X /\\ ( `' F \" ( F \" S ) ) e. L ) ) )"),
        ("m2", "bitr4d", "m1 b1"),
        ("qed", "bitrd", "m2 c2"),
    ],
)

H4 = ("( ( X e. A /\\ L e. ( Fil ` Y ) /\\ M e. ( Fil ` Y ) ) /\\ "
      "F : Y --> X )")
FLM = "( ( X FilMap F ) ` ( L i^i M ) )"
FL = "( ( X FilMap F ) ` L )"
FMM = "( ( X FilMap F ) ` M )"
PS = "( `' F \" s )"
fmin = dict(
    label="fmin", lean="map__sup", module=MAP,
    text="The image of the intersection of two filters is the intersection "
    "of their images.  The intersection is the supremum in Mathlib's order "
    "on filters.  Compare ~ infil .",
    hyps=[],
    concl=f"|- ( {H4} -> {FLM} = ( {FL} i^i {FMM} ) )",
    dvlines=["$d s A $.", "$d s F $.", "$d s L $.", "$d s M $.",
             "$d s X $.", "$d s Y $."],
    steps=[
        ("xa", "simpl1", "", f"|- ( {H4} -> X e. A )"),
        ("l", "simpl2", "", f"|- ( {H4} -> L e. ( Fil ` Y ) )"),
        ("m", "simpl3", "", f"|- ( {H4} -> M e. ( Fil ` Y ) )"),
        ("ff", "simpr", "", f"|- ( {H4} -> F : Y --> X )"),
        ("inf", "infil", "", "|- ( ( L e. ( Fil ` Y ) /\\ M e. ( Fil ` Y ) )"
         " -> ( L i^i M ) e. ( Fil ` Y ) )"),
        ("lm", "syl2anc", "l m inf"),
        ("i0", "fmelpreima", "", fmel("( L i^i M )", "s")),
        ("e0", "syl3anc", "xa lm ff i0"),
        ("i1", "fmelpreima", "", fmel("L", "s")),
        ("e1", "syl3anc", "xa l ff i1"),
        ("i2", "fmelpreima", "", fmel("M", "s")),
        ("e2", "syl3anc", "xa m ff i2"),
        ("e3", "anbi12d", "e1 e2"),
        ("e4", "elin", "", f"|- ( {PS} e. ( L i^i M ) <-> "
         f"( {PS} e. L /\\ {PS} e. M ) )"),
        ("e5", "anbi2i", "e4", f"|- ( ( s C_ X /\\ {PS} e. ( L i^i M ) ) "
         f"<-> ( s C_ X /\\ ( {PS} e. L /\\ {PS} e. M ) ) )"),
        ("e6", "anandi", "", f"|- ( ( s C_ X /\\ ( {PS} e. L /\\ "
         f"{PS} e. M ) ) <-> ( ( s C_ X /\\ {PS} e. L ) /\\ "
         f"( s C_ X /\\ {PS} e. M ) ) )"),
        ("e7", "bitri", "e5 e6"),
        ("e8", "bitrdi", "e0 e7"),
        ("e9", "bitr4d", "e8 e3"),
        ("e10", "elin", "", f"|- ( s e. ( {FL} i^i {FMM} ) <-> "
         f"( s e. {FL} /\\ s e. {FMM} ) )"),
        ("e11", "bitr4di", "e9 e10"),
        ("qed", "eqrdv", "e11"),
    ],
)

ALL = [fmelpreima, fmrnel, fmimaelb, fmin]
