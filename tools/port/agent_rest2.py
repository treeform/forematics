"""Continuity on a subset, from Mathlib.Topology.ContinuousOn.

Mathlib's `ContinuousOn f s` is written
`( F |` A ) e. ( ( J |`t A ) Cn K )`.
"""
AUTHOR = "opus"
CON = "Mathlib.Topology.ContinuousOn"


def thm(label, lean, text, ante, concl, steps, hyps=(), dv=None,
        module=CON):
    """Packs one closed theorem."""
    t = dict(
        label=label, lean=lean, module=module, text=text, hyps=list(hyps),
        concl=f"|- ( {ante} -> {concl} )", steps=steps,
    )
    if dv:
        t["dvlines"] = dv
    return t


FA = "( F |` A )"
JA = "( J |`t A )"
CA = f"{FA} e. ( {JA} Cn K )"
TJ = "J e. ( TopOn ` X )"
TK = "K e. ( TopOn ` Y )"
FF = "F : X --> Y"
PY = "( `' F \" y )"
DVY = ["$d y A $.", "$d y F $.", "$d y J $.", "$d y K $.", "$d y X $.",
       "$d y Y $."]

H1 = f"( ( {TJ} /\\ {TK} /\\ {FF} ) /\\ A e. J )"
R1 = f"A. y e. K ( A i^i {PY} ) e. J"
Q1 = f"A. y e. K ( `' {FA} \" y ) e. {JA}"
cnrestopnb = thm(
    "cnrestopnb", "continuousOn__open__iff",
    "The restriction of a function to an open set is continuous iff the "
    "part of that set mapped into any open set is open.  Compare ~ iscn "
    "and ~ cnrestopn .",
    H1, f"( {CA} <-> {R1} )",
    [
        ("j", "simpl1", "", f"|- ( {H1} -> {TJ} )"),
        ("k", "simpl2", "", f"|- ( {H1} -> {TK} )"),
        ("f", "simpl3", "", f"|- ( {H1} -> {FF} )"),
        ("a", "simpr", "", f"|- ( {H1} -> A e. J )"),
        ("ax0", "toponss", "", f"|- ( ( {TJ} /\\ A e. J ) -> A C_ X )"),
        ("ax", "syl2anc", "j a ax0"),
        ("t0", "resttopon", "", f"|- ( ( {TJ} /\\ A C_ X ) -> {JA} e. "
         "( TopOn ` A ) )"),
        ("t", "syl2anc", "j ax t0"),
        ("c0", "iscn", "", f"|- ( ( {JA} e. ( TopOn ` A ) /\\ {TK} ) -> "
         f"( {CA} <-> ( {FA} : A --> Y /\\ {Q1} ) ) )"),
        ("c1", "syl2anc", "t k c0"),
        ("r", "fssresd", "f ax"),
        ("c2", "biantrurd", "r", f"|- ( {H1} -> ( {Q1} <-> ( {FA} : A --> "
         f"Y /\\ {Q1} ) ) )"),
        ("c3", "bitr4d", "c1 c2"),
        ("e0", "cnvresima", "", f"|- ( `' {FA} \" y ) = ( {PY} i^i A )"),
        ("e1", "incom", "", f"|- ( {PY} i^i A ) = ( A i^i {PY} )"),
        ("e2", "eqtri", "e0 e1"),
        ("e3", "eleq1i", "e2", f"|- ( ( `' {FA} \" y ) e. {JA} <-> "
         f"( A i^i {PY} ) e. {JA} )"),
        ("jt0", "topontop", "", f"|- ( {TJ} -> J e. Top )"),
        ("jt", "syl", "j jt0"),
        ("o0", "restopninb", "", f"|- ( ( J e. Top /\\ A e. J ) -> "
         f"( ( A i^i {PY} ) e. {JA} <-> ( A i^i {PY} ) e. J ) )"),
        ("o1", "syl2anc", "jt a o0"),
        ("o2", "bitrid", "e3 o1"),
        ("o3", "ralbidv", "o2", f"|- ( {H1} -> ( {Q1} <-> {R1} ) )"),
        ("qed", "bitrd", "c3 o3"),
    ],
    dv=DVY,
)

H2 = f"( ( {TJ} /\\ {TK} /\\ {FF} ) /\\ A C_ X )"
EX = f"E. x e. ( Clsd ` J ) ( {PY} i^i A ) = ( x i^i A )"
R2 = f"A. y e. ( Clsd ` K ) {EX}"
Q2 = f"A. y e. ( Clsd ` K ) ( `' {FA} \" y ) e. ( Clsd ` {JA} )"
cnrestcldb = thm(
    "cnrestcldb", "continuousOn__iff__isClosed",
    "The restriction of a function to a subset is continuous iff the "
    "preimage of every closed set is the trace of a closed set on the "
    "subset.  Compare ~ iscncl and ~ restcld .",
    H2, f"( {CA} <-> {R2} )",
    [
        ("j", "simpl1", "", f"|- ( {H2} -> {TJ} )"),
        ("k", "simpl2", "", f"|- ( {H2} -> {TK} )"),
        ("f", "simpl3", "", f"|- ( {H2} -> {FF} )"),
        ("ax", "simpr", "", f"|- ( {H2} -> A C_ X )"),
        ("t0", "resttopon", "", f"|- ( ( {TJ} /\\ A C_ X ) -> {JA} e. "
         "( TopOn ` A ) )"),
        ("t", "syl2anc", "j ax t0"),
        ("c0", "iscncl", "", f"|- ( ( {JA} e. ( TopOn ` A ) /\\ {TK} ) -> "
         f"( {CA} <-> ( {FA} : A --> Y /\\ {Q2} ) ) )"),
        ("c1", "syl2anc", "t k c0"),
        ("r", "fssresd", "f ax"),
        ("c2", "biantrurd", "r", f"|- ( {H2} -> ( {Q2} <-> ( {FA} : A --> "
         f"Y /\\ {Q2} ) ) )"),
        ("c3", "bitr4d", "c1 c2"),
        ("e0", "cnvresima", "", f"|- ( `' {FA} \" y ) = ( {PY} i^i A )"),
        ("e3", "eleq1i", "e0", f"|- ( ( `' {FA} \" y ) e. ( Clsd ` {JA} ) "
         f"<-> ( {PY} i^i A ) e. ( Clsd ` {JA} ) )"),
        ("jt0", "topontop", "", f"|- ( {TJ} -> J e. Top )"),
        ("jt", "syl", "j jt0"),
        ("u0", "toponuni", "", f"|- ( {TJ} -> X = U. J )"),
        ("u", "syl", "j u0"),
        ("au", "sseqtrd", "ax u"),
        ("ee", "eqid", "", "|- U. J = U. J"),
        ("o0", "restcld", "ee", f"|- ( ( J e. Top /\\ A C_ U. J ) -> "
         f"( ( {PY} i^i A ) e. ( Clsd ` {JA} ) <-> {EX} ) )"),
        ("o1", "syl2anc", "jt au o0"),
        ("o2", "bitrid", "e3 o1"),
        ("o3", "ralbidv", "o2", f"|- ( {H2} -> ( {Q2} <-> {R2} ) )"),
        ("qed", "bitrd", "c3 o3"),
    ],
    dv=DVY + ["$d x y $.", "$d x A $.", "$d x F $.", "$d x J $.",
              "$d x K $.", "$d x X $.", "$d x Y $."],
)

H3 = (f"( ( {TK} /\\ B C_ Y /\\ ( F \" A ) C_ B ) /\\ ( {CA} /\\ "
      "( G |` B ) e. ( ( K |`t B ) Cn L ) ) )")
GB = "( G |` B )"
cnrestco = thm(
    "cnrestco", "ContinuousOn.comp",
    "A composition of functions continuous on subsets is continuous on "
    "a subset, if the first function maps it into the subset where the "
    "second is continuous.  Compare ~ cnco .",
    H3, "( ( G o. F ) |` A ) e. ( ( J |`t A ) Cn L )",
    [
        ("k", "simpl1", "", f"|- ( {H3} -> {TK} )"),
        ("b", "simpl2", "", f"|- ( {H3} -> B C_ Y )"),
        ("i", "simpl3", "", f"|- ( {H3} -> ( F \" A ) C_ B )"),
        ("f", "simprl", "", f"|- ( {H3} -> {CA} )"),
        ("g", "simprr", "", f"|- ( {H3} -> {GB} e. ( ( K |`t B ) Cn L ) )"),
        ("r0", "df-ima", "", f"|- ( F \" A ) = ran {FA}"),
        ("r1", "eqsstrrid", "r0 i"),
        ("c0", "cnrest2", "", f"|- ( ( {TK} /\\ ran {FA} C_ B /\\ B C_ Y ) "
         f"-> ( {CA} <-> {FA} e. ( {JA} Cn ( K |`t B ) ) ) )"),
        ("c1", "syl3anc", "k r1 b c0"),
        ("c2", "mpbid", "f c1"),
        ("d0", "cnco", "", f"|- ( ( {FA} e. ( {JA} Cn ( K |`t B ) ) /\\ "
         f"{GB} e. ( ( K |`t B ) Cn L ) ) -> ( {GB} o. {FA} ) e. "
         f"( {JA} Cn L ) )"),
        ("d1", "syl2anc", "c2 g d0"),
        ("e0", "cores", "", f"|- ( ran {FA} C_ B -> ( {GB} o. {FA} ) = "
         f"( G o. {FA} ) )"),
        ("e1", "syl", "r1 e0"),
        ("e2", "resco", "", f"|- ( ( G o. F ) |` A ) = ( G o. {FA} )"),
        ("e3", "eqtr4di", "e1 e2"),
        ("qed", "eqeltrrd", "e3 d1"),
    ],
)

FP = "( F |` { P } )"
H4 = f"( ( {TJ} /\\ {TK} ) /\\ ( {FF} /\\ P e. X ) )"
cnrestsn = thm(
    "cnrestsn", "continuousOn__singleton",
    "Every function is continuous on a singleton.  Compare ~ cndis and "
    "~ restsn2 .",
    H4, f"{FP} e. ( ( J |`t {{ P }} ) Cn K )",
    [
        ("j", "simpll", "", f"|- ( {H4} -> {TJ} )"),
        ("k", "simplr", "", f"|- ( {H4} -> {TK} )"),
        ("f", "simprl", "", f"|- ( {H4} -> {FF} )"),
        ("p", "simprr", "", f"|- ( {H4} -> P e. X )"),
        ("s", "snssd", "p", f"|- ( {H4} -> {{ P }} C_ X )"),
        ("r", "fssresd", "f s"),
        ("sv", "snex", "", "|- { P } e. _V"),
        ("d0", "cndis", "", f"|- ( ( {{ P }} e. _V /\\ {TK} ) -> "
         "( ~P { P } Cn K ) = ( Y ^m { P } ) )"),
        ("d1", "sylancr", "sv k d0"),
        ("y0", "toponmax", "", f"|- ( {TK} -> Y e. K )"),
        ("y1", "syl", "k y0"),
        ("y", "elexd", "y1"),
        ("m0", "elmapg", "", f"|- ( ( Y e. _V /\\ {{ P }} e. _V ) -> "
         f"( {FP} e. ( Y ^m {{ P }} ) <-> {FP} : {{ P }} --> Y ) )"),
        ("m1", "sylancl", "y sv m0"),
        ("m2", "mpbird", "r m1"),
        ("m3", "eleqtrrd", "m2 d1"),
        ("q0", "restsn2", "", f"|- ( ( {TJ} /\\ P e. X ) -> ( J |`t "
         "{ P } ) = ~P { P } )"),
        ("q1", "syl2anc", "j p q0"),
        ("q2", "oveq1d", "q1", f"|- ( {H4} -> ( ( J |`t {{ P }} ) Cn K ) "
         "= ( ~P { P } Cn K ) )"),
        ("qed", "eleqtrrd", "m3 q2"),
    ],
)

ALL = [cnrestopnb, cnrestcldb, cnrestco, cnrestsn]
