"""Connected subspaces, from Mathlib.Topology.Connected."""
AUTHOR = "opus"
BASIC = "Mathlib.Topology.Connected.Basic"
CLOPEN = "Mathlib.Topology.Connected.Clopen"


def thm(label, lean, text, ante, concl, steps, hyps=(), module=BASIC):
    """Packs one closed theorem."""
    return dict(
        label=label, lean=lean, module=module, text=text, hyps=list(hyps),
        concl=f"|- ( {ante} -> {concl} )", steps=steps,
    )


connrest0 = thm(
    "connrest0", "isPreconnected__empty",
    "The empty subspace of a topology is connected.  Compare ~ indisconn .",
    "J e. Top", "( J |`t (/) ) e. Conn",
    [
        ("r", "rest0", "", "|- ( J e. Top -> ( J |`t (/) ) = { (/) } )"),
        ("d", "dfsn2", "", "|- { (/) } = { (/) , (/) }"),
        ("i", "indisconn", "", "|- { (/) , (/) } e. Conn"),
        ("c", "eqeltri", "d i"),
        ("ca", "a1i", "c", "|- ( J e. Top -> { (/) } e. Conn )"),
        ("qed", "eqeltrd", "r ca"),
    ],
)

HS = "( J e. ( TopOn ` X ) /\\ A e. X )"
connrestsn = thm(
    "connrestsn", "isPreconnected__singleton",
    "A singleton subspace of a topology is connected.  Compare "
    "~ indisconn .",
    HS, "( J |`t { A } ) e. Conn",
    [
        ("r", "restsn2", "", f"|- ( {HS} -> ( J |`t {{ A }} ) = ~P {{ A }} )"),
        ("p", "pwsn", "", "|- ~P { A } = { (/) , { A } }"),
        ("i", "indisconn", "", "|- { (/) , { A } } e. Conn"),
        ("c", "eqeltri", "p i"),
        ("ca", "a1i", "c", f"|- ( {HS} -> ~P {{ A }} e. Conn )"),
        ("qed", "eqeltrd", "r ca"),
    ],
)

CL = "( J i^i ( Clsd ` J ) )"
conncloel = thm(
    "conncloel", "isClopen__iff",
    "In a connected space, the only sets that are both open and closed are "
    "the empty set and the whole space.  Compare ~ connclo and ~ isconn .",
    "J e. Conn", f"( A e. {CL} <-> ( A = (/) \\/ A = X ) )",
    [
        ("i", "isconn", "1", f"|- ( J e. Conn <-> ( J e. Top /\\ {CL} = "
         "{ (/) , X } ) )"),
        ("ib", "biimpi", "i"),
        ("e", "simprd", "ib"),
        ("el", "eleq2d", "e", f"|- ( J e. Conn -> ( A e. {CL} <-> "
         "A e. { (/) , X } ) )"),
        ("z", "0ex", ""),
        ("za", "a1i", "z", "|- ( J e. Conn -> (/) e. _V )"),
        ("t", "simpld", "ib"),
        ("ui", "uniexg", "", "|- ( J e. Top -> U. J e. _V )"),
        ("u", "syl", "t ui"),
        ("xv", "eqeltrid", "1 u"),
        ("pi", "elpr2g", "", "|- ( ( (/) e. _V /\\ X e. _V ) -> "
         "( A e. { (/) , X } <-> ( A = (/) \\/ A = X ) ) )"),
        ("p", "syl2anc", "za xv pi"),
        ("qed", "bitrd", "el p"),
    ],
    hyps=[("1", "|- X = U. J")], module=CLOPEN,
)

HC = "( J e. ( TopOn ` X ) /\\ A C_ X /\\ ( J |`t A ) e. Conn )"
CA = "( ( cls ` J ) ` A )"
H = f"( {HC} /\\ ( A C_ B /\\ B C_ {CA} ) )"
K = "( J |`t B )"
connsscls = thm(
    "connsscls", "IsPreconnected.subset__closure",
    "A set lying between a connected subspace and its closure is "
    "connected.  Compare ~ clsconn .",
    H, f"{K} e. Conn",
    [
        ("j", "simpl1", "", f"|- ( {H} -> J e. ( TopOn ` X ) )"),
        ("a", "simpl2", "", f"|- ( {H} -> A C_ X )"),
        ("c", "simpl3", "", f"|- ( {H} -> ( J |`t A ) e. Conn )"),
        ("ab", "simprl", "", f"|- ( {H} -> A C_ B )"),
        ("bc", "simprr", "", f"|- ( {H} -> B C_ {CA} )"),
        ("jti", "topontop", "", "|- ( J e. ( TopOn ` X ) -> J e. Top )"),
        ("jt", "syl", "j jti"),
        ("jui", "toponuni", "", "|- ( J e. ( TopOn ` X ) -> X = U. J )"),
        ("ju", "syl", "j jui"),
        ("au", "sseqtrd", "a ju"),
        ("e", "eqid", "", "|- U. J = U. J"),
        ("cui", "clsss3", "e", f"|- ( ( J e. Top /\\ A C_ U. J ) -> {CA} "
         "C_ U. J )"),
        ("cu", "syl2anc", "jt au cui"),
        ("cx", "sseqtrrd", "cu ju"),
        ("bx", "sstrd", "bc cx"),
        ("bu", "sseqtrd", "bx ju"),
        ("kti", "resttopon", "", f"|- ( ( J e. ( TopOn ` X ) /\\ B C_ X ) -> "
         f"{K} e. ( TopOn ` B ) )"),
        ("kt", "syl2anc", "j bx kti"),
        ("xji", "toponmax", "", "|- ( J e. ( TopOn ` X ) -> X e. J )"),
        ("xj", "syl", "j xji"),
        ("bv", "ssexd", "xj bx"),
        ("rai", "restabs", "", f"|- ( ( J e. ( TopOn ` X ) /\\ A C_ B /\\ "
         f"B e. _V ) -> ( {K} |`t A ) = ( J |`t A ) )"),
        ("ra", "syl3anc", "j ab bv rai"),
        ("kac", "eqeltrd", "ra c"),
        ("kci", "clsconn", "", f"|- ( ( {K} e. ( TopOn ` B ) /\\ A C_ B /\\ "
         f"( {K} |`t A ) e. Conn ) -> ( {K} |`t ( ( cls ` {K} ) ` A ) ) "
         "e. Conn )"),
        ("kc", "syl3anc", "kt ab kac kci"),
        ("ek", "eqid", "", f"|- {K} = {K}"),
        ("rci", "restcls", "e ek", f"|- ( ( J e. Top /\\ B C_ U. J /\\ "
         f"A C_ B ) -> ( ( cls ` {K} ) ` A ) = ( {CA} i^i B ) )"),
        ("rc", "syl3anc", "jt bu ab rci"),
        ("si", "sseqin2", "", f"|- ( B C_ {CA} <-> ( {CA} i^i B ) = B )"),
        ("s", "sylib", "bc si"),
        ("rb", "eqtrd", "rc s"),
        ("o", "oveq2d", "rb", f"|- ( {H} -> ( {K} |`t ( ( cls ` {K} ) ` A ) )"
         f" = ( {K} |`t B ) )"),
        ("kb", "eqeltrrd", "o kc"),
        ("bb", "ssid", "", "|- B C_ B"),
        ("bba", "a1i", "bb", f"|- ( {H} -> B C_ B )"),
        ("r2i", "restabs", "", f"|- ( ( J e. ( TopOn ` X ) /\\ B C_ B /\\ "
         f"B e. _V ) -> ( {K} |`t B ) = {K} )"),
        ("r2", "syl3anc", "j bba bv r2i"),
        ("qed", "eqeltrrd", "r2 kb"),
    ],
)

ALL = [connrest0, connrestsn, conncloel, connsscls]
