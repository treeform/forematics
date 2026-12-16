"""Compact subspaces, from Mathlib.Topology.Compactness.Compact."""
AUTHOR = "opus"
CMP = "Mathlib.Topology.Compactness.Compact"
HAUS = "Mathlib.Topology.Separation.Hausdorff"
HX = ("1", "|- X = U. J")


def thm(label, lean, text, ante, concl, steps, hyps=(), dv=None,
        module=CMP):
    """Packs one closed theorem."""
    t = dict(
        label=label, lean=lean, module=module, text=text, hyps=list(hyps),
        concl=f"|- ( {ante} -> {concl} )", steps=steps,
    )
    if dv:
        t["dvlines"] = dv
    return t


cmprest0 = thm(
    "cmprest0", "isCompact__empty",
    "The empty subspace of a topology is compact.  Compare ~ 0cmp .",
    "J e. Top", "( J |`t (/) ) e. Comp",
    [
        ("r", "rest0", "", "|- ( J e. Top -> ( J |`t (/) ) = { (/) } )"),
        ("c", "0cmp", ""),
        ("ca", "a1i", "c", "|- ( J e. Top -> { (/) } e. Comp )"),
        ("qed", "eqeltrd", "r ca"),
    ],
)

HF = "( J e. Top /\\ A e. Fin )"
cmprestfi = thm(
    "cmprestfi", "Set.Finite.isCompact",
    "A finite subspace of a topology is compact.  Compare ~ fincmp .",
    HF, "( J |`t A ) e. Comp",
    [
        ("a", "simpr", "", f"|- ( {HF} -> A e. Fin )"),
        ("t", "resttop", "", f"|- ( {HF} -> ( J |`t A ) e. Top )"),
        ("pw", "pwfi", "", "|- ( A e. Fin <-> ~P A e. Fin )"),
        ("pf", "sylib", "a pw"),
        ("ss", "restsspw", "", "|- ( J |`t A ) C_ ~P A"),
        ("ssi", "ssfi", "", "|- ( ( ~P A e. Fin /\\ ( J |`t A ) C_ ~P A ) "
         "-> ( J |`t A ) e. Fin )"),
        ("f", "sylancl", "pf ss ssi"),
        ("el", "elind", "t f"),
        ("fc", "fincmp", "", "|- ( ( J |`t A ) e. ( Top i^i Fin ) -> "
         "( J |`t A ) e. Comp )"),
        ("qed", "syl", "el fc"),
    ],
)

cmprestsn = thm(
    "cmprestsn", "isCompact__singleton",
    "A singleton subspace of a topology is compact.  Compare ~ cmprestfi .",
    "J e. Top", "( J |`t { A } ) e. Comp",
    [
        ("s", "snfi", "", "|- { A } e. Fin"),
        ("ci", "cmprestfi", "", "|- ( ( J e. Top /\\ { A } e. Fin ) -> "
         "( J |`t { A } ) e. Comp )"),
        ("qed", "mpan2", "s ci"),
    ],
)

H4 = "( S C_ X /\\ ( J |`t S ) e. Comp /\\ T e. ( Clsd ` J ) )"
ST = "( S i^i T )"
TS = "( T i^i S )"
cmpincld = thm(
    "cmpincld", "IsCompact.inter__right",
    "The intersection of a compact subspace with a closed set is compact.  "
    "Compare ~ cmpcld .",
    H4, f"( J |`t {ST} ) e. Comp",
    [
        ("s", "simp1", "", f"|- ( {H4} -> S C_ X )"),
        ("c", "simp2", "", f"|- ( {H4} -> ( J |`t S ) e. Comp )"),
        ("t", "simp3", "", f"|- ( {H4} -> T e. ( Clsd ` J ) )"),
        ("ji", "cldrcl", "", "|- ( T e. ( Clsd ` J ) -> J e. Top )"),
        ("j", "syl", "t ji"),
        ("rci", "restcld", "1", f"|- ( ( J e. Top /\\ S C_ X ) -> ( {ST} e. "
         f"( Clsd ` ( J |`t S ) ) <-> E. x e. ( Clsd ` J ) {ST} = "
         "( x i^i S ) ) )"),
        ("rc", "syl2anc", "j s rci"),
        ("ic", "incom", "", f"|- {ST} = {TS}"),
        ("ica", "a1i", "ic", f"|- ( {H4} -> {ST} = {TS} )"),
        ("e1", "ineq1", "", f"|- ( x = T -> ( x i^i S ) = {TS} )"),
        ("e2", "eqeq2d", "e1", f"|- ( x = T -> ( {ST} = ( x i^i S ) <-> "
         f"{ST} = {TS} ) )"),
        ("rs", "rspcev", "e2", f"|- ( ( T e. ( Clsd ` J ) /\\ {ST} = {TS} ) "
         f"-> E. x e. ( Clsd ` J ) {ST} = ( x i^i S ) )"),
        ("ex", "syl2anc", "t ica rs"),
        ("cl", "mpbird", "ex rc"),
        ("cci", "cmpcld", "", f"|- ( ( ( J |`t S ) e. Comp /\\ {ST} e. "
         f"( Clsd ` ( J |`t S ) ) ) -> ( ( J |`t S ) |`t {ST} ) e. Comp )"),
        ("cc", "syl2anc", "c cl cci"),
        ("in", "inss1", "", f"|- {ST} C_ S"),
        ("ina", "a1i", "in", f"|- ( {H4} -> {ST} C_ S )"),
        ("ui", "uniexg", "", "|- ( J e. Top -> U. J e. _V )"),
        ("u", "syl", "j ui"),
        ("xv", "eqeltrid", "1 u"),
        ("sv", "ssexd", "xv s"),
        ("rai", "restabs", "", f"|- ( ( J e. Top /\\ {ST} C_ S /\\ S e. _V ) "
         f"-> ( ( J |`t S ) |`t {ST} ) = ( J |`t {ST} ) )"),
        ("ra", "syl3anc", "j ina sv rai"),
        ("qed", "eqeltrrd", "ra cc"),
    ],
    hyps=[HX], dv=["$d x J $.", "$d x S $.", "$d x T $.", "$d x X $."],
)

H5 = "( T C_ X /\\ ( J |`t T ) e. Comp /\\ S e. ( Clsd ` J ) )"
cmpincld2 = thm(
    "cmpincld2", "IsCompact.inter__left",
    "The intersection of a closed set with a compact subspace is compact.  "
    "Compare ~ cmpincld .",
    H5, f"( J |`t {ST} ) e. Comp",
    [
        ("c", "cmpincld", "1", f"|- ( {H5} -> ( J |`t {TS} ) e. Comp )"),
        ("i", "incom", "", f"|- {ST} = {TS}"),
        ("o", "oveq2i", "i", f"|- ( J |`t {ST} ) = ( J |`t {TS} )"),
        ("qed", "eqeltrid", "o c"),
    ],
    hyps=[HX],
)

H6 = f"( {H4} /\\ T C_ S )"
cmpcldss = thm(
    "cmpcldss", "IsCompact.of__isClosed__subset",
    "A closed set included in a compact subspace is compact.  Compare "
    "~ cmpcld .",
    H6, "( J |`t T ) e. Comp",
    [
        ("a", "simpl", "", f"|- ( {H6} -> {H4} )"),
        ("ci", "cmpincld", "1", f"|- ( {H4} -> ( J |`t {ST} ) e. Comp )"),
        ("c", "syl", "a ci"),
        ("ts", "simpr", "", f"|- ( {H6} -> T C_ S )"),
        ("e", "sseqin2", "", f"|- ( T C_ S <-> {ST} = T )"),
        ("eb", "sylib", "ts e"),
        ("o", "oveq2d", "eb", f"|- ( {H6} -> ( J |`t {ST} ) = ( J |`t T ) )"),
        ("qed", "eqeltrrd", "o c"),
    ],
    hyps=[HX],
)

H7 = "( ( J e. Top /\\ S C_ X /\\ ( J |`t S ) e. Comp ) /\\ U e. J )"
XU = "( X \\ U )"
cmpdif = thm(
    "cmpdif", "IsCompact.diff",
    "Removing an open set from a compact subspace leaves a compact "
    "subspace.  Compare ~ cmpincld .",
    H7, "( J |`t ( S \\ U ) ) e. Comp",
    [
        ("j", "simpl1", "", f"|- ( {H7} -> J e. Top )"),
        ("s", "simpl2", "", f"|- ( {H7} -> S C_ X )"),
        ("c", "simpl3", "", f"|- ( {H7} -> ( J |`t S ) e. Comp )"),
        ("u", "simpr", "", f"|- ( {H7} -> U e. J )"),
        ("oci", "opncld", "1", f"|- ( ( J e. Top /\\ U e. J ) -> {XU} e. "
         "( Clsd ` J ) )"),
        ("oc", "syl2anc", "j u oci"),
        ("ci", "cmpincld", "1", f"|- ( ( S C_ X /\\ ( J |`t S ) e. Comp /\\ "
         f"{XU} e. ( Clsd ` J ) ) -> ( J |`t ( S i^i {XU} ) ) e. Comp )"),
        ("cc", "syl3anc", "s c oc ci"),
        ("di", "difin2", "", f"|- ( S C_ X -> ( S \\ U ) = ( {XU} i^i S ) )"),
        ("d", "syl", "s di"),
        ("ic", "incom", "", f"|- ( {XU} i^i S ) = ( S i^i {XU} )"),
        ("d2", "eqtrdi", "d ic"),
        ("o", "oveq2d", "d2", f"|- ( {H7} -> ( J |`t ( S \\ U ) ) = "
         f"( J |`t ( S i^i {XU} ) ) )"),
        ("qed", "eqeltrd", "o cc"),
    ],
    hyps=[HX],
)

H8 = "( J e. Top /\\ ( S C_ X /\\ T C_ X ) /\\ ( ( J |`t S ) e. Comp /\\ " \
    "( J |`t T ) e. Comp ) )"
SU = "( S u. T )"
K = f"( J |`t {SU} )"


def unsteps(ante):
    """Returns the steps of cmpun for a given antecedent."""
    return [
        ("j", "simp1", "", f"|- ( {ante} -> J e. Top )"),
        ("s", "simp2l", "", f"|- ( {ante} -> S C_ X )"),
        ("t", "simp2r", "", f"|- ( {ante} -> T C_ X )"),
        ("cs", "simp3l", "", f"|- ( {ante} -> ( J |`t S ) e. Comp )"),
        ("ct", "simp3r", "", f"|- ( {ante} -> ( J |`t T ) e. Comp )"),
    ]


cmpun = thm(
    "cmpun", "IsCompact.union",
    "The union of two compact subspaces is compact.  Compare ~ uncmp and "
    "~ fiuncmp .",
    H8, f"{K} e. Comp",
    unsteps(H8) + [
        ("ust", "unssd", "s t"),
        ("ui", "uniexg", "", "|- ( J e. Top -> U. J e. _V )"),
        ("u", "syl", "j ui"),
        ("xv", "eqeltrid", "1 u"),
        ("uv", "ssexd", "xv ust"),
        ("kti", "resttop", "", f"|- ( ( J e. Top /\\ {SU} e. _V ) -> "
         f"{K} e. Top )"),
        ("kt", "syl2anc", "j uv kti"),
        ("kui", "restuni", "1", f"|- ( ( J e. Top /\\ {SU} C_ X ) -> "
         f"{SU} = U. {K} )"),
        ("ku", "syl2anc", "j ust kui"),
        ("ku2", "eqcomd", "ku"),
        ("s1", "ssun1", "", f"|- S C_ {SU}"),
        ("s1a", "a1i", "s1", f"|- ( {H8} -> S C_ {SU} )"),
        ("r1i", "restabs", "", f"|- ( ( J e. Top /\\ S C_ {SU} /\\ {SU} e. "
         f"_V ) -> ( {K} |`t S ) = ( J |`t S ) )"),
        ("r1", "syl3anc", "j s1a uv r1i"),
        ("k1", "eqeltrd", "r1 cs"),
        ("s2", "ssun2", "", f"|- T C_ {SU}"),
        ("s2a", "a1i", "s2", f"|- ( {H8} -> T C_ {SU} )"),
        ("r2i", "restabs", "", f"|- ( ( J e. Top /\\ T C_ {SU} /\\ {SU} e. "
         f"_V ) -> ( {K} |`t T ) = ( J |`t T ) )"),
        ("r2", "syl3anc", "j s2a uv r2i"),
        ("k2", "eqeltrd", "r2 ct"),
        ("e", "eqid", "", f"|- U. {K} = U. {K}"),
        ("uci", "uncmp", "e", f"|- ( ( ( {K} e. Top /\\ U. {K} = {SU} ) /\\ "
         f"( ( {K} |`t S ) e. Comp /\\ ( {K} |`t T ) e. Comp ) ) -> "
         f"{K} e. Comp )"),
        ("qed", "syl22anc", "kt ku2 k1 k2 uci"),
    ],
    hyps=[HX],
)

H9 = "( J e. Top /\\ ( A e. X /\\ S C_ X ) /\\ ( J |`t S ) e. Comp )"
cmpunsn = thm(
    "cmpunsn", "IsCompact.insert",
    "Adding a point to a compact subspace keeps it compact.  Compare "
    "~ cmpun .",
    H9, "( J |`t ( { A } u. S ) ) e. Comp",
    [
        ("j", "simp1", "", f"|- ( {H9} -> J e. Top )"),
        ("a", "simp2l", "", f"|- ( {H9} -> A e. X )"),
        ("s", "simp2r", "", f"|- ( {H9} -> S C_ X )"),
        ("c", "simp3", "", f"|- ( {H9} -> ( J |`t S ) e. Comp )"),
        ("as", "snssd", "a"),
        ("ci", "cmprestsn", "", "|- ( J e. Top -> ( J |`t { A } ) e. Comp )"),
        ("cs", "syl", "j ci"),
        ("ui", "cmpun", "1", "|- ( ( J e. Top /\\ ( { A } C_ X /\\ S C_ X ) "
         "/\\ ( ( J |`t { A } ) e. Comp /\\ ( J |`t S ) e. Comp ) ) -> "
         "( J |`t ( { A } u. S ) ) e. Comp )"),
        ("qed", "syl122anc", "j as s cs c ui"),
    ],
    hyps=[HX],
)

H10 = "( J e. Haus /\\ ( S C_ X /\\ ( J |`t S ) e. Comp ) /\\ " \
    "( T C_ X /\\ ( J |`t T ) e. Comp ) )"
hauscmpin = thm(
    "hauscmpin", "IsCompact.inter",
    "In a Hausdorff space, the intersection of two compact subspaces is "
    "compact.  Compare ~ hauscmp and ~ cmpincld .",
    H10, f"( J |`t {ST} ) e. Comp",
    [
        ("h", "simp1", "", f"|- ( {H10} -> J e. Haus )"),
        ("s", "simp2l", "", f"|- ( {H10} -> S C_ X )"),
        ("cs", "simp2r", "", f"|- ( {H10} -> ( J |`t S ) e. Comp )"),
        ("t", "simp3l", "", f"|- ( {H10} -> T C_ X )"),
        ("ct", "simp3r", "", f"|- ( {H10} -> ( J |`t T ) e. Comp )"),
        ("tci", "hauscmp", "1", "|- ( ( J e. Haus /\\ T C_ X /\\ "
         "( J |`t T ) e. Comp ) -> T e. ( Clsd ` J ) )"),
        ("tc", "syl3anc", "h t ct tci"),
        ("ci", "cmpincld", "1", f"|- ( {H4} -> ( J |`t {ST} ) e. Comp )"),
        ("qed", "syl3anc", "s cs tc ci"),
    ],
    hyps=[HX], module=HAUS,
)

ALL = [
    cmprest0, cmprestfi, cmprestsn, cmpincld, cmpincld2, cmpcldss, cmpdif,
    cmpun, cmpunsn, hauscmpin,
]
