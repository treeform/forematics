"""Compactness, third pass: products, discrete spaces, local compactness.

Compact subsets are written as compact subspaces `( J |`t S ) e. Comp`, and
Mathlib's `LocallyCompactSpace` is set.mm's `N-Locally Comp`.
"""
AUTHOR = "opus"
CMP = "Mathlib.Topology.Compactness.Compact"
LCMP = "Mathlib.Topology.Compactness.LocallyCompact"
TDEFS = "Mathlib.Topology.Defs.Filter"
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


JA = "( J |`t A )"
KB = "( K |`t B )"
H1 = f"( {JA} e. Comp /\\ {KB} e. Comp )"
cmprestxp = thm(
    "cmprestxp", "IsCompact.prod",
    "The product of two compact subspaces is a compact subspace of the "
    "product topology.  Compare ~ txcmp .",
    H1, "( ( J tX K ) |`t ( A X. B ) ) e. Comp",
    [
        ("a", "simpl", "", f"|- ( {H1} -> {JA} e. Comp )"),
        ("b", "simpr", "", f"|- ( {H1} -> {KB} e. Comp )"),
        ("ati", "cmptop", "", f"|- ( {JA} e. Comp -> {JA} e. Top )"),
        ("at", "syl", "a ati"),
        ("ari", "restrcl", "", f"|- ( {JA} e. Top -> "
         "( J e. _V /\\ A e. _V ) )"),
        ("ar", "syl", "at ari"),
        ("j", "simpld", "ar"),
        ("av", "simprd", "ar"),
        ("bti", "cmptop", "", f"|- ( {KB} e. Comp -> {KB} e. Top )"),
        ("bt", "syl", "b bti"),
        ("bri", "restrcl", "", f"|- ( {KB} e. Top -> "
         "( K e. _V /\\ B e. _V ) )"),
        ("br", "syl", "bt bri"),
        ("k", "simpld", "br"),
        ("bv", "simprd", "br"),
        ("ei", "txrest", "", "|- ( ( ( J e. _V /\\ K e. _V ) /\\ "
         "( A e. _V /\\ B e. _V ) ) -> ( ( J tX K ) |`t ( A X. B ) ) = "
         f"( {JA} tX {KB} ) )"),
        ("e", "syl22anc", "j k av bv ei"),
        ("ci", "txcmp", "", f"|- ( ( {JA} e. Comp /\\ {KB} e. Comp ) -> "
         f"( {JA} tX {KB} ) e. Comp )"),
        ("c", "syl2anc", "a b ci"),
        ("qed", "eqeltrd", "e c"),
    ],
)

H2 = "( J e. N-Locally Comp /\\ K e. N-Locally Comp )"
txllycmp = thm(
    "txllycmp", "Prod.locallyCompactSpace",
    "The product of two locally compact spaces is locally compact.  "
    "Compare ~ txnlly and ~ txcmp .",
    H2, "( J tX K ) e. N-Locally Comp",
    [
        ("h", "txcmp", "", "|- ( ( j e. Comp /\\ k e. Comp ) -> "
         "( j tX k ) e. Comp )"),
        ("qed", "txnlly", "h", f"|- ( {H2} -> ( J tX K ) e. N-Locally Comp )"),
    ],
    module=LCMP, dv=["$d j k J $.", "$d j k K $."],
)

H3 = "( X e. V /\\ S C_ X )"
disrestcmp = thm(
    "disrestcmp", "isCompact__iff__finite",
    "A subset of a discrete space is compact iff it is finite.  Compare "
    "~ discmp .",
    H3, "( ( ~P X |`t S ) e. Comp <-> S e. Fin )",
    [
        ("r", "restdis", "", f"|- ( {H3} -> ( ~P X |`t S ) = ~P S )"),
        ("e", "eleq1d", "r", f"|- ( {H3} -> ( ( ~P X |`t S ) e. Comp <-> "
         "~P S e. Comp ) )"),
        ("d", "discmp", "", "|- ( S e. Fin <-> ~P S e. Comp )"),
        ("qed", "bitr4di", "e d"),
    ],
)

JS = "( J |`t S )"
H4 = f"( {JS} e. Comp /\\ {JS} = ~P S )"
cmpdisfi = thm(
    "cmpdisfi", "IsCompact.finite",
    "A compact subspace whose subspace topology is discrete is finite.  "
    "Compare ~ discmp .",
    H4, "S e. Fin",
    [
        ("e", "eleq1", "", f"|- ( {JS} = ~P S -> ( {JS} e. Comp <-> "
         "~P S e. Comp ) )"),
        ("b", "biimpac", "e"),
        ("d", "discmp", "", "|- ( S e. Fin <-> ~P S e. Comp )"),
        ("qed", "sylibr", "b d"),
    ],
)

cmprestid = thm(
    "cmprestid", "isCompact__univ__iff",
    "A space is compact iff its underlying set is a compact subspace.  "
    "Compare ~ restid .",
    "J e. V", "( ( J |`t X ) e. Comp <-> J e. Comp )",
    [
        ("r", "restid", "1", "|- ( J e. V -> ( J |`t X ) = J )"),
        ("qed", "eleq1d", "r", "|- ( J e. V -> ( ( J |`t X ) e. Comp <-> "
         "J e. Comp ) )"),
    ],
    hyps=[HX],
)

H6 = "( J e. Top /\\ S C_ { A } )"
cmprestsnss = thm(
    "cmprestsnss", "Set.Subsingleton.isCompact",
    "A subspace with at most one point is compact.  Compare ~ cmprestsn .",
    H6, f"{JS} e. Comp",
    [
        ("j", "simpl", "", f"|- ( {H6} -> J e. Top )"),
        ("s", "simpr", "", f"|- ( {H6} -> S C_ {{ A }} )"),
        ("f", "snfi", "", "|- { A } e. Fin"),
        ("fi", "ssfi", "", "|- ( ( { A } e. Fin /\\ S C_ { A } ) -> "
         "S e. Fin )"),
        ("sf", "sylancr", "f s fi"),
        ("ci", "cmprestfi", "", f"|- ( ( J e. Top /\\ S e. Fin ) -> "
         f"{JS} e. Comp )"),
        ("qed", "syl2anc", "j sf ci"),
    ],
)

NP = "( ( nei ` J ) ` { P } )"
JU = "( J |`t u )"
H7 = "( J e. N-Locally Comp /\\ P e. X )"
llycmpnei = thm(
    "llycmpnei", "WeaklyLocallyCompactSpace.exists__compact__mem__nhds",
    "Every point of a locally compact space has a compact neighborhood.  "
    "Compare ~ nllyi .",
    H7, f"E. u e. {NP} {JU} e. Comp",
    [
        ("j", "simpl", "", f"|- ( {H7} -> J e. N-Locally Comp )"),
        ("p", "simpr", "", f"|- ( {H7} -> P e. X )"),
        ("ti", "nllytop", "", "|- ( J e. N-Locally Comp -> J e. Top )"),
        ("t", "syl", "j ti"),
        ("xi", "topopn", "1", "|- ( J e. Top -> X e. J )"),
        ("x", "syl", "t xi"),
        ("ni", "nllyi", "", "|- ( ( J e. N-Locally Comp /\\ X e. J /\\ "
         f"P e. X ) -> E. u e. {NP} ( u C_ X /\\ {JU} e. Comp ) )"),
        ("n", "syl3anc", "j x p ni"),
        ("s", "simpr", "", f"|- ( ( u C_ X /\\ {JU} e. Comp ) -> "
         f"{JU} e. Comp )"),
        ("r", "reximi", "s", f"|- ( E. u e. {NP} ( u C_ X /\\ {JU} e. Comp )"
         f" -> E. u e. {NP} {JU} e. Comp )"),
        ("qed", "syl", "n r"),
    ],
    hyps=[HX], module=TDEFS,
    dv=["$d u J $.", "$d u P $.", "$d u X $."],
)

H8 = "( J e. N-Locally Comp /\\ U e. J /\\ P e. U )"
IU = "( ( int ` J ) ` u )"
G8 = f"( {JU} e. Comp /\\ P e. {IU} /\\ u C_ U )"
C8 = f"( ( {H8} /\\ u e. {NP} ) /\\ ( u C_ U /\\ {JU} e. Comp ) )"
llycmpntr = thm(
    "llycmpntr", "exists__compact__subset",
    "In a locally compact space, every open set contains a compact set "
    "with a given point of the open set in its interior.  Compare ~ nllyi .",
    H8, f"E. u {G8}",
    [
        ("ni", "nllyi", "", f"|- ( {H8} -> E. u e. {NP} "
         f"( u C_ U /\\ {JU} e. Comp ) )"),
        ("j", "simp1", "", f"|- ( {H8} -> J e. N-Locally Comp )"),
        ("ti", "nllytop", "", "|- ( J e. N-Locally Comp -> J e. Top )"),
        ("t0", "syl", "j ti"),
        ("u0", "simp2", "", f"|- ( {H8} -> U e. J )"),
        ("p0", "simp3", "", f"|- ( {H8} -> P e. U )"),
        ("usi", "elssuni", "", "|- ( U e. J -> U C_ U. J )"),
        ("us0", "syl", "u0 usi"),
        ("us", "sseqtrrdi", "us0 1", f"|- ( {H8} -> U C_ X )"),
        ("px0", "sseldd", "us p0"),
        ("c1", "simprr", "", f"|- ( {C8} -> {JU} e. Comp )"),
        ("c2", "simprl", "", f"|- ( {C8} -> u C_ U )"),
        ("t", "ad2antrr", "t0", f"|- ( {C8} -> J e. Top )"),
        ("px", "ad2antrr", "px0", f"|- ( {C8} -> P e. X )"),
        ("un", "simplr", "", f"|- ( {C8} -> u e. {NP} )"),
        ("uxi", "neii1", "1", f"|- ( ( J e. Top /\\ u e. {NP} ) -> "
         "u C_ X )"),
        ("ux", "syl2anc", "t un uxi"),
        ("nti", "ntrelnei", "1", f"|- ( ( J e. Top /\\ u C_ X /\\ P e. X ) "
         f"-> ( P e. {IU} <-> u e. {NP} ) )"),
        ("nt", "syl3anc", "t ux px nti"),
        ("pi", "mpbird", "un nt"),
        ("g", "3jca", "c1 pi c2"),
        ("ge", "ex", "g"),
        ("rx", "reximdva", "ge", f"|- ( {H8} -> ( E. u e. {NP} "
         f"( u C_ U /\\ {JU} e. Comp ) -> E. u e. {NP} {G8} ) )"),
        ("r", "mpd", "ni rx"),
        ("ei", "rexex", "", f"|- ( E. u e. {NP} {G8} -> E. u {G8} )"),
        ("qed", "syl", "r ei"),
    ],
    hyps=[HX], module=LCMP,
    dv=["$d u J $.", "$d u P $.", "$d u U $.", "$d u X $."],
)

ALL = [
    cmprestxp, txllycmp, disrestcmp, cmpdisfi, cmprestid, cmprestsnss,
    llycmpnei, llycmpntr,
]
