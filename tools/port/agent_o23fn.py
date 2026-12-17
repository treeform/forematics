"""Functions restricted to sets, second pass (Mathlib's Data.Set.Function).
Conventions as in agent_injon.py: InjOn is ` Fun `' ( F |` A ) ` , BijOn is
` ( F |` A ) : A -1-1-onto-> B ` , EqOn is ` ( F |` A ) = ( G |` A ) ` and
LeftInvOn is ` ( ( G o. F ) |` A ) = ( _I |` A ) ` .  Mathlib's functions
are total, so some statements assume ` F Fn C ` ."""
AUTHOR = "opus"
FUN = "Mathlib.Data.Set.Function"


def thm(label, lean, text, concl, steps, hyps=(), dvlines=()):
    """Packs one theorem."""
    return dict(
        label=label, lean=lean, module=FUN, text=text, hyps=list(hyps),
        concl=concl, steps=steps, dvlines=list(dvlines),
    )


# eqOn_singleton
P1 = "( ( F Fn C /\\ G Fn C ) /\\ A e. C )"
reseqsn = thm(
    "reseqsn", "Set.eqOn__singleton",
    "Two functions agree on a singleton iff they agree at its element.",
    f"|- ( {P1} -> ( ( F |` {{ A }} ) = ( G |` {{ A }} ) <-> "
    "( F ` A ) = ( G ` A ) ) )",
    [
        ("fg", "simpl", "", f"|- ( {P1} -> ( F Fn C /\\ G Fn C ) )"),
        ("a", "simpr", "", f"|- ( {P1} -> A e. C )"),
        ("s", "snssd", "a", f"|- ( {P1} -> {{ A }} C_ C )"),
        ("r0", "fvreseq", "",
         "|- ( ( ( F Fn C /\\ G Fn C ) /\\ { A } C_ C ) -> "
         "( ( F |` { A } ) = ( G |` { A } ) <-> "
         "A. x e. { A } ( F ` x ) = ( G ` x ) ) )"),
        ("r1", "syl2anc", "fg s r0"),
        ("q0", "fveq2", "", "|- ( x = A -> ( F ` x ) = ( F ` A ) )"),
        ("q1", "fveq2", "", "|- ( x = A -> ( G ` x ) = ( G ` A ) )"),
        ("q2", "eqeq12d", "q0 q1"),
        ("q3", "ralsng", "q2",
         "|- ( A e. C -> ( A. x e. { A } ( F ` x ) = ( G ` x ) <-> "
         "( F ` A ) = ( G ` A ) ) )"),
        ("q4", "syl", "a q3"),
        ("qed", "bitrd", "r1 q4"),
    ],
    dvlines=["$d x A $.", "$d x C $.", "$d x F $.", "$d x G $."],
)

FA = "( F |` A )"
INJ = f"( F Fn C /\\ A C_ C /\\ Fun `' {FA} )"


def f1steps(p):
    """Returns steps giving ` ( F |` A ) ` one-to-one from ` INJ ` ."""
    return [
        ("h", "simpl", "", f"|- ( {p} -> {INJ} )"),
        ("o0", "fncnvresf1o", "",
         f"|- ( {INJ} -> {FA} : A -1-1-onto-> ( F \" A ) )"),
        ("o", "syl", "h o0"),
        ("o1", "f1of1", "",
         f"|- ( {FA} : A -1-1-onto-> ( F \" A ) -> "
         f"{FA} : A -1-1-> ( F \" A ) )"),
        ("f1", "syl", "o o1"),
    ]


# InjOn.preimage_image_inter
P2 = f"( {INJ} /\\ B C_ A )"
cnvimaimain = thm(
    "cnvimaimain", "Set.InjOn.preimage__image__inter",
    "If a function is one-to-one on ` A ` , the preimage of the image of a "
    "subset ` B ` of ` A ` meets ` A ` exactly in ` B ` .  Compare "
    "~ f1imacnv .",
    f"|- ( {P2} -> ( ( `' F \" ( F \" B ) ) i^i A ) = B )",
    f1steps(P2) + [
        ("b", "simpr", "", f"|- ( {P2} -> B C_ A )"),
        ("i0", "f1imacnv", "",
         f"|- ( ( {FA} : A -1-1-> ( F \" A ) /\\ B C_ A ) -> "
         f"( `' {FA} \" ( {FA} \" B ) ) = B )"),
        ("i1", "syl2anc", "f1 b i0"),
        ("c", "cnvresima", "",
         f"|- ( `' {FA} \" ( {FA} \" B ) ) = "
         f"( ( `' F \" ( {FA} \" B ) ) i^i A )"),
        ("xb", "eqtr3id", "c i1"),
        ("r0", "resima2", "", f"|- ( B C_ A -> ( {FA} \" B ) = ( F \" B ) )"),
        ("r1", "syl", "b r0"),
        ("r2", "imaeq2d", "r1",
         f"|- ( {P2} -> ( `' F \" ( {FA} \" B ) ) = "
         "( `' F \" ( F \" B ) ) )"),
        ("r3", "ineq1d", "r2",
         f"|- ( {P2} -> ( ( `' F \" ( {FA} \" B ) ) i^i A ) = "
         "( ( `' F \" ( F \" B ) ) i^i A ) )"),
        ("qed", "eqtr3d", "r3 xb"),
    ],
)

# InjOn.mem_image_iff
P3 = f"( {INJ} /\\ ( B C_ A /\\ X e. A ) )"
resf1elima = thm(
    "resf1elima", "Set.InjOn.mem__image__iff",
    "If a function is one-to-one on ` A ` , its value at an element of "
    "` A ` lies in the image of a subset ` B ` of ` A ` iff the element "
    "lies in ` B ` .  Compare ~ f1elima .",
    f"|- ( {P3} -> ( ( F ` X ) e. ( F \" B ) <-> X e. B ) )",
    f1steps(P3) + [
        ("b", "simprl", "", f"|- ( {P3} -> B C_ A )"),
        ("x", "simprr", "", f"|- ( {P3} -> X e. A )"),
        ("e0", "f1elima", "",
         f"|- ( ( {FA} : A -1-1-> ( F \" A ) /\\ X e. A /\\ B C_ A ) -> "
         f"( ( {FA} ` X ) e. ( {FA} \" B ) <-> X e. B ) )"),
        ("e1", "syl3anc", "f1 x b e0"),
        ("v0", "fvres", "", f"|- ( X e. A -> ( {FA} ` X ) = ( F ` X ) )"),
        ("v", "syl", "x v0"),
        ("r0", "resima2", "", f"|- ( B C_ A -> ( {FA} \" B ) = ( F \" B ) )"),
        ("r", "syl", "b r0"),
        ("el", "eleq12d", "v r",
         f"|- ( {P3} -> ( ( {FA} ` X ) e. ( {FA} \" B ) <-> "
         "( F ` X ) e. ( F \" B ) ) )"),
        ("qed", "bitr3d", "el e1"),
    ],
)

# BijOn.inter
E = "( F |` ( A u. B ) )"
FB = "( F |` B )"
P4 = (f"( {FA} : A -1-1-onto-> C /\\ {FB} : B -1-1-onto-> D /\\ "
      f"Fun `' {E} )")
f1oresin = thm(
    "f1oresin", "Set.BijOn.inter",
    "A function bijective from ` A ` onto ` C ` and from ` B ` onto ` D ` "
    "and one-to-one on their union is bijective from their intersection "
    "onto the intersection of the images.  Compare ~ resin .",
    f"|- ( {P4} -> ( F |` ( A i^i B ) ) : ( A i^i B ) -1-1-onto-> "
    "( C i^i D ) )",
    [
        ("u", "simp3", "", f"|- ( {P4} -> Fun `' {E} )"),
        ("a1", "simp1", "", f"|- ( {P4} -> {FA} : A -1-1-onto-> C )"),
        ("a2", "f1ofo", "",
         f"|- ( {FA} : A -1-1-onto-> C -> {FA} : A -onto-> C )"),
        ("a3", "syl", "a1 a2"),
        ("ra0", "ssun1", "", "|- A C_ ( A u. B )"),
        ("ra1", "resabs1", "",
         f"|- ( A C_ ( A u. B ) -> ( {E} |` A ) = {FA} )"),
        ("ra", "ax-mp", "ra0 ra1"),
        ("ea", "foeq1", "",
         f"|- ( ( {E} |` A ) = {FA} -> ( ( {E} |` A ) : A -onto-> C <-> "
         f"{FA} : A -onto-> C ) )"),
        ("ea1", "ax-mp", "ra ea"),
        ("a", "sylibr", "a3 ea1"),
        ("b1", "simp2", "", f"|- ( {P4} -> {FB} : B -1-1-onto-> D )"),
        ("b2", "f1ofo", "",
         f"|- ( {FB} : B -1-1-onto-> D -> {FB} : B -onto-> D )"),
        ("b3", "syl", "b1 b2"),
        ("rb0", "ssun2", "", "|- B C_ ( A u. B )"),
        ("rb1", "resabs1", "",
         f"|- ( B C_ ( A u. B ) -> ( {E} |` B ) = {FB} )"),
        ("rb", "ax-mp", "rb0 rb1"),
        ("eb", "foeq1", "",
         f"|- ( ( {E} |` B ) = {FB} -> ( ( {E} |` B ) : B -onto-> D <-> "
         f"{FB} : B -onto-> D ) )"),
        ("eb1", "ax-mp", "rb eb"),
        ("b", "sylibr", "b3 eb1"),
        ("r0", "resin", "",
         f"|- ( ( Fun `' {E} /\\ ( {E} |` A ) : A -onto-> C /\\ "
         f"( {E} |` B ) : B -onto-> D ) -> ( {E} |` ( A i^i B ) ) : "
         "( A i^i B ) -1-1-onto-> ( C i^i D ) )"),
        ("r", "syl3anc", "u a b r0"),
        ("ri0", "inss1", "", "|- ( A i^i B ) C_ A"),
        ("ri1", "sstri", "ri0 ra0"),
        ("ri2", "resabs1", "",
         f"|- ( ( A i^i B ) C_ ( A u. B ) -> ( {E} |` ( A i^i B ) ) = "
         "( F |` ( A i^i B ) ) )"),
        ("ri", "ax-mp", "ri1 ri2"),
        ("ei", "f1oeq1", "",
         f"|- ( ( {E} |` ( A i^i B ) ) = ( F |` ( A i^i B ) ) -> "
         f"( ( {E} |` ( A i^i B ) ) : ( A i^i B ) -1-1-onto-> ( C i^i D ) "
         "<-> ( F |` ( A i^i B ) ) : ( A i^i B ) -1-1-onto-> "
         "( C i^i D ) ) )"),
        ("ei1", "ax-mp", "ri ei"),
        ("qed", "sylib", "r ei1"),
    ],
)

# BijOn.union
P5 = (f"( ( F Fn E /\\ ( A u. B ) C_ E ) /\\ ( {FA} : A -1-1-onto-> C /\\ "
      f"{FB} : B -1-1-onto-> D /\\ Fun `' {E} ) )")
f1oresun = thm(
    "f1oresun", "Set.BijOn.union",
    "A function bijective from ` A ` onto ` C ` and from ` B ` onto ` D ` "
    "and one-to-one on their union is bijective from their union onto the "
    "union of the images.  Compare ~ f1oun .",
    f"|- ( {P5} -> {E} : ( A u. B ) -1-1-onto-> ( C u. D ) )",
    [
        ("fn", "simpll", "", f"|- ( {P5} -> F Fn E )"),
        ("ss", "simplr", "", f"|- ( {P5} -> ( A u. B ) C_ E )"),
        ("u", "simpr3", "", f"|- ( {P5} -> Fun `' {E} )"),
        ("o0", "fncnvresf1o", "",
         f"|- ( ( F Fn E /\\ ( A u. B ) C_ E /\\ Fun `' {E} ) -> "
         f"{E} : ( A u. B ) -1-1-onto-> ( F \" ( A u. B ) ) )"),
        ("o", "syl3anc", "fn ss u o0"),
        ("a1", "simpr1", "", f"|- ( {P5} -> {FA} : A -1-1-onto-> C )"),
        ("a2", "f1oresima", "",
         f"|- ( {FA} : A -1-1-onto-> C -> ( F \" A ) = C )"),
        ("a", "syl", "a1 a2"),
        ("b1", "simpr2", "", f"|- ( {P5} -> {FB} : B -1-1-onto-> D )"),
        ("b2", "f1oresima", "",
         f"|- ( {FB} : B -1-1-onto-> D -> ( F \" B ) = D )"),
        ("b", "syl", "b1 b2"),
        ("i0", "imaundi", "",
         "|- ( F \" ( A u. B ) ) = ( ( F \" A ) u. ( F \" B ) )"),
        ("i1", "uneq12d", "a b",
         f"|- ( {P5} -> ( ( F \" A ) u. ( F \" B ) ) = ( C u. D ) )"),
        ("i", "eqtrid", "i0 i1"),
        ("e", "f1oeq3d", "i",
         f"|- ( {P5} -> ( {E} : ( A u. B ) -1-1-onto-> "
         f"( F \" ( A u. B ) ) <-> {E} : ( A u. B ) -1-1-onto-> "
         "( C u. D ) ) )"),
        ("qed", "mpbid", "o e"),
    ],
)

# BijOn.subset_right
X = "( `' F \" C )"
AX = f"( A i^i {X} )"
P6 = f"( {FA} : A -1-1-onto-> B /\\ C C_ B )"
RC = f"( `' {FA} \" C )"
f1orescnvima = thm(
    "f1orescnvima", "Set.BijOn.subset__right",
    "A function bijective from ` A ` onto ` B ` is bijective onto a subset "
    "` C ` of ` B ` from the part of ` A ` mapped into ` C ` .",
    f"|- ( {P6} -> ( F |` {AX} ) : {AX} -1-1-onto-> C )",
    [
        ("f", "simpl", "", f"|- ( {P6} -> {FA} : A -1-1-onto-> B )"),
        ("c", "simpr", "", f"|- ( {P6} -> C C_ B )"),
        ("f10", "f1of1", "",
         f"|- ( {FA} : A -1-1-onto-> B -> {FA} : A -1-1-> B )"),
        ("f1", "syl", "f f10"),
        ("fo0", "f1ofo", "",
         f"|- ( {FA} : A -1-1-onto-> B -> {FA} : A -onto-> B )"),
        ("fo", "syl", "f fo0"),
        ("e0", "cnvresima", "", f"|- {RC} = ( {X} i^i A )"),
        ("e1", "incom", "", f"|- ( {X} i^i A ) = {AX}"),
        ("e2", "eqtri", "e0 e1"),
        ("s0", "inss1", "", f"|- {AX} C_ A"),
        ("s", "eqsstri", "e2 s0"),
        ("r0", "f1ores", "",
         f"|- ( ( {FA} : A -1-1-> B /\\ {RC} C_ A ) -> ( {FA} |` {RC} ) : "
         f"{RC} -1-1-onto-> ( {FA} \" {RC} ) )"),
        ("r1", "mpan2", "s r0"),
        ("r", "syl", "f1 r1"),
        ("m0", "foimacnv", "",
         f"|- ( ( {FA} : A -onto-> B /\\ C C_ B ) -> "
         f"( {FA} \" {RC} ) = C )"),
        ("m", "syl2anc", "fo c m0"),
        ("d0", "reseq2i", "e2", f"|- ( {FA} |` {RC} ) = ( {FA} |` {AX} )"),
        ("d1", "resres", "",
         f"|- ( {FA} |` {AX} ) = ( F |` ( A i^i {AX} ) )"),
        ("d2", "inass", "", f"|- ( ( A i^i A ) i^i {X} ) = ( A i^i {AX} )"),
        ("d3", "inidm", "", "|- ( A i^i A ) = A"),
        ("d4", "ineq1i", "d3", f"|- ( ( A i^i A ) i^i {X} ) = {AX}"),
        ("d5", "eqtr3i", "d2 d4", f"|- ( A i^i {AX} ) = {AX}"),
        ("d6", "reseq2i", "d5", f"|- ( F |` ( A i^i {AX} ) ) = ( F |` {AX} )"),
        ("d", "3eqtri", "d0 d1 d6"),
        ("dd", "a1i", "d",
         f"|- ( {P6} -> ( {FA} |` {RC} ) = ( F |` {AX} ) )"),
        ("ed", "a1i", "e2", f"|- ( {P6} -> {RC} = {AX} )"),
        ("q0", "f1oeq123d", "dd ed m",
         f"|- ( {P6} -> ( ( {FA} |` {RC} ) : {RC} -1-1-onto-> "
         f"( {FA} \" {RC} ) <-> ( F |` {AX} ) : {AX} -1-1-onto-> C ) )"),
        ("qed", "mpbid", "r q0"),
    ],
)

# LeftInvOn.comp
P7 = ("( ( ( G o. F ) |` A ) = ( _I |` A ) /\\ "
      "( ( K o. H ) |` B ) = ( _I |` B ) /\\ ( F \" A ) C_ B )")
KH = "( K o. H )"
coresidco = thm(
    "coresidco", "Set.LeftInvOn.comp",
    "If ` G ` is a left inverse of ` F ` on ` A ` , ` K ` is a left inverse "
    "of ` H ` on ` B ` and ` F ` maps ` A ` into ` B ` , then "
    "` ( G o. K ) ` is a left inverse of ` ( H o. F ) ` on ` A ` .",
    f"|- ( {P7} -> ( ( ( G o. K ) o. ( H o. F ) ) |` A ) = ( _I |` A ) )",
    [
        ("h1", "simp1", "", f"|- ( {P7} -> ( ( G o. F ) |` A ) = "
         "( _I |` A ) )"),
        ("h2", "simp2", "", f"|- ( {P7} -> ( {KH} |` B ) = ( _I |` B ) )"),
        ("h3", "simp3", "", f"|- ( {P7} -> ( F \" A ) C_ B )"),
        ("ra", "df-ima", "", f"|- ( F \" A ) = ran {FA}"),
        ("rn", "eqsstrrid", "ra h3", f"|- ( {P7} -> ran {FA} C_ B )"),
        ("k0", "cores", "",
         f"|- ( ran {FA} C_ B -> ( ( {KH} |` B ) o. {FA} ) = "
         f"( {KH} o. {FA} ) )"),
        ("k1", "syl", "rn k0"),
        ("k2", "coeq1d", "h2",
         f"|- ( {P7} -> ( ( {KH} |` B ) o. {FA} ) = "
         f"( ( _I |` B ) o. {FA} ) )"),
        ("k3", "cores", "",
         f"|- ( ran {FA} C_ B -> ( ( _I |` B ) o. {FA} ) = "
         f"( _I o. {FA} ) )"),
        ("k4", "syl", "rn k3"),
        ("rl", "relres", "", f"|- Rel {FA}"),
        ("k5", "coi2", "", f"|- ( Rel {FA} -> ( _I o. {FA} ) = {FA} )"),
        ("k6", "ax-mp", "rl k5"),
        ("k7", "eqtrdi", "k4 k6"),
        ("k8", "eqtrd", "k2 k7"),
        ("k", "eqtr3d", "k1 k8", f"|- ( {P7} -> ( {KH} o. {FA} ) = {FA} )"),
        ("g1", "coeq2d", "k",
         f"|- ( {P7} -> ( G o. ( {KH} o. {FA} ) ) = ( G o. {FA} ) )"),
        ("g2", "resco", "", f"|- ( ( G o. F ) |` A ) = ( G o. {FA} )"),
        ("g3", "eqtr4di", "g1 g2",
         f"|- ( {P7} -> ( G o. ( {KH} o. {FA} ) ) = "
         "( ( G o. F ) |` A ) )"),
        ("g", "eqtrd", "g3 h1"),
        ("c0", "coass", "",
         "|- ( ( G o. K ) o. ( H o. F ) ) = ( G o. ( K o. ( H o. F ) ) )"),
        ("c1", "coass", "", f"|- ( {KH} o. F ) = ( K o. ( H o. F ) )"),
        ("c2", "coeq2i", "c1",
         f"|- ( G o. ( {KH} o. F ) ) = ( G o. ( K o. ( H o. F ) ) )"),
        ("c3", "eqtr4i", "c0 c2",
         f"|- ( ( G o. K ) o. ( H o. F ) ) = ( G o. ( {KH} o. F ) )"),
        ("c4", "reseq1i", "c3",
         "|- ( ( ( G o. K ) o. ( H o. F ) ) |` A ) = "
         f"( ( G o. ( {KH} o. F ) ) |` A )"),
        ("c5", "resco", "",
         f"|- ( ( G o. ( {KH} o. F ) ) |` A ) = "
         f"( G o. ( ( {KH} o. F ) |` A ) )"),
        ("c6", "resco", "",
         f"|- ( ( {KH} o. F ) |` A ) = ( {KH} o. {FA} )"),
        ("c7", "coeq2i", "c6",
         f"|- ( G o. ( ( {KH} o. F ) |` A ) ) = ( G o. ( {KH} o. {FA} ) )"),
        ("c", "3eqtri", "c4 c5 c7"),
        ("qed", "eqtrid", "c g"),
    ],
)

ALL = [reseqsn, cnvimaimain, resf1elima, f1oresin, f1oresun, f1orescnvima,
       coresidco]
