"""Maps into Hausdorff spaces that agree on a set, from
Mathlib.Topology.Separation.Hausdorff."""
AUTHOR = "opus"
HAUS = "Mathlib.Topology.Separation.Hausdorff"
HX = ("1", "|- X = U. J")
HY = ("2", "|- Y = U. K")
DV = ["$d x z F $.", "$d x z G $.", "$d x z J $.", "$d x z K $.",
      "$d x z S $.", "$d x z X $.", "$d x z Y $.", "$d x z $."]


def thm(label, lean, text, ante, concl, steps, hyps=(HX, HY)):
    """Packs one closed theorem."""
    return dict(
        label=label, lean=lean, module=HAUS, text=text, hyps=list(hyps),
        concl=f"|- ( {ante} -> {concl} )", steps=steps, dvlines=DV,
    )


H3 = "( K e. Haus /\\ F e. ( J Cn K ) /\\ G e. ( J Cn K ) )"
FX = "( F ` x )"
GX = "( G ` x )"
REQ = f"{{ x e. X | {FX} = {GX} }}"
RNE = f"{{ x e. X | {FX} =/= {GX} }}"
DOM = "dom ( F i^i G )"


def fnsteps(ph, f, g, req=REQ):
    """Steps that give ` F Fn X ` and ` G Fn X ` and the equalizer."""
    return [
        ("ff0", "cnf", "1 2", "|- ( F e. ( J Cn K ) -> F : X --> Y )"),
        ("ff1", "syl", f"{f} ff0"),
        ("ff", "ffnd", "ff1"),
        ("gf0", "cnf", "1 2", "|- ( G e. ( J Cn K ) -> G : X --> Y )"),
        ("gf1", "syl", f"{g} gf0"),
        ("gf", "ffnd", "gf1"),
        ("d1a", "fndmin", "", f"|- ( ( F Fn X /\\ G Fn X ) -> {DOM} = "
         f"{req} )"),
        ("d1", "syl2anc", "ff gf d1a"),
    ]


hausneopn = thm(
    "hausneopn", "isOpen__ne__fun",
    "The set of points where two continuous functions into a Hausdorff "
    "space differ is open.  Compare ~ hauseqlcld .",
    H3, f"{RNE} e. J",
    [
        ("k", "simp1", "", f"|- ( {H3} -> K e. Haus )"),
        ("f", "simp2", "", f"|- ( {H3} -> F e. ( J Cn K ) )"),
        ("g", "simp3", "", f"|- ( {H3} -> G e. ( J Cn K ) )"),
        ("d0", "hauseqlcld", "k f g"),
    ] + fnsteps(H3, "f", "g") + [
        ("c", "eqeltrrd", "d1 d0"),
        ("o0", "cldopn", "1", f"|- ( {REQ} e. ( Clsd ` J ) -> ( X \\ {REQ} "
         ") e. J )"),
        ("o", "syl", "c o0"),
        ("n1", "notrab", "", f"|- ( X \\ {REQ} ) = {{ x e. X | -. {FX} = "
         f"{GX} }}"),
        ("n2", "df-ne", "", f"|- ( {FX} =/= {GX} <-> -. {FX} = {GX} )"),
        ("n3", "rabbii", "n2", f"|- {RNE} = {{ x e. X | -. {FX} = {GX} }}"),
        ("n4", "eqtr4i", "n1 n3"),
        ("qed", "eqeltrrid", "n4 o"),
    ],
)

CS = "( ( cls ` J ) ` S )"
RZ = "{ z e. X | ( F ` z ) = ( G ` z ) }"
PE = f"( {H3} /\\ ( S C_ X /\\ ( F |` S ) = ( G |` S ) ) )"
PX = f"( {PE} /\\ x e. S )"
PC = f"( {PE} /\\ x e. {CS} )"
hauseqcls = thm(
    "hauseqcls", "Set.EqOn.closure",
    "Two continuous functions into a Hausdorff space that agree on a set "
    "agree on its closure.  Compare ~ hauseqlcld .",
    PE, f"( F |` {CS} ) = ( G |` {CS} )",
    [
        ("k", "simpl1", "", f"|- ( {PE} -> K e. Haus )"),
        ("f", "simpl2", "", f"|- ( {PE} -> F e. ( J Cn K ) )"),
        ("g", "simpl3", "", f"|- ( {PE} -> G e. ( J Cn K ) )"),
        ("s", "simprl", "", f"|- ( {PE} -> S C_ X )"),
        ("e", "simprr", "", f"|- ( {PE} -> ( F |` S ) = ( G |` S ) )"),
        ("d0", "hauseqlcld", "k f g"),
    ] + fnsteps(PE, "f", "g", RZ) + [
        # S lies in the equalizer.
        ("e1", "fveq1d", "e", f"|- ( {PE} -> ( ( F |` S ) ` x ) = ( ( G |` "
         "S ) ` x ) )"),
        ("e2", "adantr", "e1", f"|- ( {PX} -> ( ( F |` S ) ` x ) = ( ( G "
         "|` S ) ` x ) )"),
        ("xs", "simpr", "", f"|- ( {PX} -> x e. S )"),
        ("e3", "fvresd", "xs", f"|- ( {PX} -> ( ( F |` S ) ` x ) = {FX} )"),
        ("e4", "fvresd", "xs", f"|- ( {PX} -> ( ( G |` S ) ` x ) = {GX} )"),
        ("e5", "3eqtr3d", "e2 e3 e4"),
        ("xx", "sselda", "s", f"|- ( {PX} -> x e. X )"),
        ("q1", "fveq2", "", f"|- ( z = x -> ( F ` z ) = {FX} )"),
        ("q2", "fveq2", "", f"|- ( z = x -> ( G ` z ) = {GX} )"),
        ("q3", "eqeq12d", "q1 q2"),
        ("r0", "elrab", "q3", f"|- ( x e. {RZ} <-> ( x e. X /\\ {FX} = "
         f"{GX} ) )"),
        ("r1", "sylanbrc", "xx e5 r0"),
        ("r2", "ex", "r1"),
        ("r3", "ssrdv", "r2"),
        ("r4", "sseqtrrd", "r3 d1"),
        # Hence so does its closure.
        ("c0", "clsss2", "1", f"|- ( ( {DOM} e. ( Clsd ` J ) /\\ S C_ {DOM} "
         f") -> {CS} C_ {DOM} )"),
        ("c1", "syl2anc", "d0 r4 c0"),
        ("c2", "sseqtrd", "c1 d1"),
        ("c3", "ssrab2", "", f"|- {RZ} C_ X"),
        ("c4", "sstrdi", "c2 c3"),
        ("fr0", "fnssres", "", f"|- ( ( F Fn X /\\ {CS} C_ X ) -> ( F |` "
         f"{CS} ) Fn {CS} )"),
        ("fr", "syl2anc", "ff c4 fr0"),
        ("gr0", "fnssres", "", f"|- ( ( G Fn X /\\ {CS} C_ X ) -> ( G |` "
         f"{CS} ) Fn {CS} )"),
        ("gr", "syl2anc", "gf c4 gr0"),
        ("y0", "sselda", "c2", f"|- ( {PC} -> x e. {RZ} )"),
        ("y2", "simprbi", "r0"),
        ("y3", "syl", "y0 y2"),
        ("yc", "simpr", "", f"|- ( {PC} -> x e. {CS} )"),
        ("y4", "fvresd", "yc", f"|- ( {PC} -> ( ( F |` {CS} ) ` x ) = "
         f"{FX} )"),
        ("y5", "fvresd", "yc", f"|- ( {PC} -> ( ( G |` {CS} ) ` x ) = "
         f"{GX} )"),
        ("y6", "3eqtr4d", "y3 y4 y5"),
        ("qed", "eqfnfvd", "fr gr y6"),
    ],
)

ALL = [hausneopn, hauseqcls]
