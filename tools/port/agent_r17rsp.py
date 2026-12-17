"""Spans of unions of ring subsets as sums of ideals, from Mathlib's
RingTheory.Ideal.Span."""
AUTHOR = "opus"
SPAN = "Mathlib.RingTheory.Ideal.Span"
HYPS = {
    "k": "|- K = ( RSpan ` R )",
    "b": "|- B = ( Base ` R )",
    "s": "|- .(+) = ( LSSum ` R )",
    "r": "|- ( ph -> R e. Ring )",
    "x": "|- ( ph -> X e. B )",
    "g": "|- ( ph -> G C_ B )",
    "h": "|- ( ph -> H C_ B )",
    "p": "|- .+ = ( +g ` R )",
    "t": "|- .x. = ( .r ` R )",
    "y": "|- ( ph -> Y e. B )",
}
LM = "( ringLMod ` R )"
BR = "( Base ` R )"
LI = "( LIdeal ` R )"
KG, KH = "( K ` G )", "( K ` H )"


def hyps(names):
    """Returns the hypotheses with the given short names."""
    return [(h, HYPS[h]) for h in names.split()]


rspun = dict(
    label="rspun", lean="Ideal.span__union", module=SPAN,
    text="The span of a union of two sets of ring elements is the sum of "
    "their spans.  Compare ~ lsmsp2 and ~ lsmidllsp .",
    hyps=hyps("k b s r g h"),
    concl=f"|- ( ph -> ( K ` ( G u. H ) ) = ( {KG} .(+) {KH} ) )",
    steps=[
        ("rb", "rlmbas", "", f"|- {BR} = ( Base ` {LM} )"),
        ("v", "eqtri", "b rb"),
        ("rv", "rspval", "", f"|- ( RSpan ` R ) = ( LSpan ` {LM} )"),
        ("kk", "eqtri", "k rv"),
        ("lm", "rlmlmod", "", f"|- ( R e. Ring -> {LM} e. LMod )"),
        ("w", "syl", "r lm"),
        ("u0", "lspun", "v kk", f"|- ( ( {LM} e. LMod /\\ G C_ B /\\ "
         f"H C_ B ) -> ( K ` ( G u. H ) ) = ( K ` ( {KG} u. {KH} ) ) )"),
        ("u", "syl3anc", "w g h u0"),
        ("ue", "eqid", "", f"|- {LI} = {LI}"),
        ("ig0", "rspcl", "k b ue",
         f"|- ( ( R e. Ring /\\ G C_ B ) -> {KG} e. {LI} )"),
        ("ig", "syl2anc", "r g ig0"),
        ("ih0", "rspcl", "k b ue",
         f"|- ( ( R e. Ring /\\ H C_ B ) -> {KH} e. {LI} )"),
        ("ih", "syl2anc", "r h ih0"),
        ("l", "lsmidllsp", "b s k r ig ih", f"|- ( ph -> ( {KG} .(+) {KH} ) "
         f"= ( K ` ( {KG} u. {KH} ) ) )"),
        ("qed", "eqtr4d", "u l"),
    ],
)

rspunsn = dict(
    label="rspunsn", lean="Ideal.span__insert", module=SPAN,
    text="The span of a set with one ring element added is the sum of the "
    "span of the element and the span of the set.  Compare ~ rspun .",
    hyps=hyps("k b s r x g"),
    concl="|- ( ph -> ( K ` ( { X } u. G ) ) = ( ( K ` { X } ) .(+) "
    f"{KG} ) )",
    steps=[
        ("sx", "snssd", "x", "|- ( ph -> { X } C_ B )"),
        ("qed", "rspun", "k b s r sx g"),
    ],
)

SC = f"( Scalar ` {LM} )"
EXA = "E. a e. B ( X .+ ( a .x. Y ) ) e. ( K ` G )"
elrspsnun = dict(
    label="elrspsnun", lean="Ideal.mem__span__insert'", module=SPAN,
    text="A ring element is in the span of a set with one more element iff "
    "adding some multiple of the added element to it gives an element of "
    "the span of the set.  Compare ~ lspsnunel2 .",
    hyps=hyps("k b p t r x y g"),
    concl=f"|- ( ph -> ( X e. ( K ` ( {{ Y }} u. G ) ) <-> {EXA} ) )",
    dvlines=[f"$d a {v} $." for v in
             ("B", "G", "K", "R", "X", "Y", ".+", ".x.", "ph")],
    steps=[
        ("rb", "rlmbas", "", f"|- {BR} = ( Base ` {LM} )"),
        ("v", "eqtri", "b rb"),
        ("rv", "rspval", "", f"|- ( RSpan ` R ) = ( LSpan ` {LM} )"),
        ("kk", "eqtri", "k rv"),
        ("rp", "rlmplusg", "", f"|- ( +g ` R ) = ( +g ` {LM} )"),
        ("pp", "eqtri", "p rp"),
        ("rvs", "rlmvsca", "", f"|- ( .r ` R ) = ( .s ` {LM} )"),
        ("tt", "eqtri", "t rvs"),
        ("me", "eqid", "", f"|- ( -g ` {LM} ) = ( -g ` {LM} )"),
        ("fe", "eqid", "", f"|- {SC} = {SC}"),
        ("sb", "baseid", "", "|- Base = Slot ( Base ` ndx )"),
        ("be", "eqid", "", f"|- {BR} = {BR}"),
        ("bi", "strfvi", "sb be", f"|- {BR} = ( Base ` ( _I ` R ) )"),
        ("s2", "rlmsca2", "", f"|- ( _I ` R ) = {SC}"),
        ("bs", "fveq2i", "s2",
         f"|- ( Base ` ( _I ` R ) ) = ( Base ` {SC} )"),
        ("b1", "eqtri", "b bi"),
        ("kb", "eqtri", "b1 bs"),
        ("ie", "eqid", "", f"|- ( invg ` {SC} ) = ( invg ` {SC} )"),
        ("lm", "rlmlmod", "", f"|- ( R e. Ring -> {LM} e. LMod )"),
        ("w", "syl", "r lm"),
        ("qed", "lspsnunel2", "v pp me tt fe kb ie kk w x y g",
         f"|- ( ph -> ( X e. ( K ` ( {{ Y }} u. G ) ) <-> {EXA} ) )"),
    ],
)

ALL = [rspun, rspunsn, elrspsnun]
