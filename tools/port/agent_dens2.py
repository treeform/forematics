"""Dense ranges, images of dense sets and of derived sets under continuous
maps.

A dense set is `( ( cls ` J ) ` S ) = X` and Mathlib's `DenseRange f` is
`( ( cls ` K ) ` ran F ) = Y`.
"""
AUTHOR = "opus"
CNT = "Mathlib.Topology.Continuous"
BAS = "Mathlib.Topology.Bases"
DER = "Mathlib.Topology.DerivedSet"
HX = ("1", "|- X = U. J")
HY = ("2", "|- Y = U. K")


def thm(label, lean, text, ante, concl, steps, hyps=(HX, HY), dv=None,
        module=CNT):
    """Packs one closed theorem."""
    t = dict(
        label=label, lean=lean, module=module, text=text, hyps=list(hyps),
        concl=f"|- ( {ante} -> {concl} )", steps=steps,
    )
    if dv:
        t["dvlines"] = dv
    return t


def cj(x):
    """Returns the closure of a set in J."""
    return f"( ( cls ` J ) ` {x} )"


def ck(x):
    """Returns the closure of a set in K."""
    return f"( ( cls ` K ) ` {x} )"


FC = "F e. ( J Cn K )"
DS = f"{cj('S')} = X"
DR = f"{ck('ran F')} = Y"
FS = "( F \" S )"
H1 = f"( {FC} /\\ S C_ X /\\ {DS} )"
cnrnclsima = thm(
    "cnrnclsima", "Continuous.range__subset__closure__image__dense",
    "The range of a continuous function is included in the closure of the "
    "image of a dense set.  Compare ~ cnclsi .",
    H1, f"ran F C_ {ck(FS)}",
    [
        ("f", "simp1", "", f"|- ( {H1} -> {FC} )"),
        ("a0", "cnclsi", "1", f"|- ( ( {FC} /\\ S C_ X ) -> ( F \" "
         f"{cj('S')} ) C_ {ck(FS)} )"),
        ("a", "3adant3", "a0", f"|- ( {H1} -> ( F \" {cj('S')} ) C_ "
         f"{ck(FS)} )"),
        ("d", "simp3", "", f"|- ( {H1} -> {DS} )"),
        ("b", "imaeq2d", "d", f"|- ( {H1} -> ( F \" {cj('S')} ) = "
         "( F \" X ) )"),
        ("e", "eqid", "", "|- U. K = U. K"),
        ("g0", "cnf", "1 e", f"|- ( {FC} -> F : X --> U. K )"),
        ("g1", "syl", "f g0"),
        ("g2", "fdmd", "g1"),
        ("g3", "imaeq2d", "g2", f"|- ( {H1} -> ( F \" dom F ) = "
         "( F \" X ) )"),
        ("g4", "imadmrn", "", "|- ( F \" dom F ) = ran F"),
        ("g5", "eqtr3di", "g3 g4"),
        ("c", "eqtrd", "b g5"),
        ("qed", "eqsstrrd", "c a"),
    ],
    hyps=[HX],
)

H2 = f"( ( {FC} /\\ {DR} ) /\\ ( S C_ X /\\ {DS} ) )"
densima = thm(
    "densima", "DenseRange.dense__image",
    "A continuous function with dense range maps dense sets to dense "
    "sets.  Compare ~ cnrnclsima .",
    H2, f"{ck(FS)} = Y",
    [
        ("f", "simpll", "", f"|- ( {H2} -> {FC} )"),
        ("d", "simplr", "", f"|- ( {H2} -> {DR} )"),
        ("s", "simprl", "", f"|- ( {H2} -> S C_ X )"),
        ("e", "simprr", "", f"|- ( {H2} -> {DS} )"),
        ("r0", "cnrnclsima", "1", f"|- ( {H1} -> ran F C_ {ck(FS)} )"),
        ("r", "syl3anc", "f s e r0"),
        ("k0", "cntop2", "", f"|- ( {FC} -> K e. Top )"),
        ("k", "syl", "f k0"),
        ("g0", "cnf", "1 2", f"|- ( {FC} -> F : X --> Y )"),
        ("g1", "syl", "f g0"),
        ("g2", "frnd", "g1"),
        ("i0", "imassrn", "", f"|- {FS} C_ ran F"),
        ("i", "sstrid", "i0 g2"),
        ("c0", "clscld", "2", f"|- ( ( K e. Top /\\ {FS} C_ Y ) -> "
         f"{ck(FS)} e. ( Clsd ` K ) )"),
        ("c", "syl2anc", "k i c0"),
        ("m0", "clsss2", "2", f"|- ( ( {ck(FS)} e. ( Clsd ` K ) /\\ "
         f"ran F C_ {ck(FS)} ) -> {ck('ran F')} C_ {ck(FS)} )"),
        ("m", "syl2anc", "c r m0"),
        ("y", "eqsstrrd", "d m"),
        ("n0", "clsss3", "2", f"|- ( ( K e. Top /\\ {FS} C_ Y ) -> "
         f"{ck(FS)} C_ Y )"),
        ("n", "syl2anc", "k i n0"),
        ("qed", "eqssd", "n y"),
    ],
)

H3 = (f"( ( {FC} /\\ {DR} ) /\\ ( S C_ X /\\ {DS} ) /\\ "
      f"( {FS} C_ T /\\ T C_ Y ) )")
densimass = thm(
    "densimass", "DenseRange.dense__of__mapsTo",
    "If a continuous function with dense range maps a dense set into a "
    "set, that set is dense.  Compare ~ densima .",
    H3, f"{ck('T')} = Y",
    [
        ("f", "simp1l", "", f"|- ( {H3} -> {FC} )"),
        ("d", "simp1r", "", f"|- ( {H3} -> {DR} )"),
        ("s", "simp2l", "", f"|- ( {H3} -> S C_ X )"),
        ("e", "simp2r", "", f"|- ( {H3} -> {DS} )"),
        ("i", "simp3l", "", f"|- ( {H3} -> {FS} C_ T )"),
        ("t", "simp3r", "", f"|- ( {H3} -> T C_ Y )"),
        ("k0", "cntop2", "", f"|- ( {FC} -> K e. Top )"),
        ("k", "syl", "f k0"),
        ("a0", "densima", "1 2", f"|- ( {H2} -> {ck(FS)} = Y )"),
        ("a", "syl22anc", "f d s e a0"),
        ("b0", "densss", "2", f"|- ( ( ( K e. Top /\\ T C_ Y /\\ {FS} "
         f"C_ T ) /\\ {ck(FS)} = Y ) -> {ck('T')} = Y )"),
        ("qed", "syl31anc", "k t i a b0"),
    ],
)

GL = "G e. ( K Cn L )"
H4 = (f"( ( {GL} /\\ ( ( cls ` L ) ` ran G ) = Z ) /\\ "
      f"( F : A --> Y /\\ {DR} ) )")
densrnco = thm(
    "densrnco", "DenseRange.comp",
    "The composition of a continuous function with dense range and a "
    "function with dense range has dense range.  Compare ~ densima .",
    H4, "( ( cls ` L ) ` ran ( G o. F ) ) = Z",
    [
        ("g", "simpll", "", f"|- ( {H4} -> {GL} )"),
        ("d", "simplr", "", f"|- ( {H4} -> ( ( cls ` L ) ` ran G ) = Z )"),
        ("f", "simprl", "", f"|- ( {H4} -> F : A --> Y )"),
        ("e", "simprr", "", f"|- ( {H4} -> {DR} )"),
        ("r", "frnd", "f"),
        ("a0", "densima", "2 3", f"|- ( ( ( {GL} /\\ ( ( cls ` L ) ` ran G "
         f") = Z ) /\\ ( ran F C_ Y /\\ {DR} ) ) -> ( ( cls ` L ) ` "
         "( G \" ran F ) ) = Z )"),
        ("a", "syl22anc", "g d r e a0"),
        ("c0", "rnco2", "", "|- ran ( G o. F ) = ( G \" ran F )"),
        ("c", "fveq2i", "c0", "|- ( ( cls ` L ) ` ran ( G o. F ) ) = "
         "( ( cls ` L ) ` ( G \" ran F ) )"),
        ("qed", "eqtrid", "c a"),
    ],
    hyps=[HY, ("3", "|- Z = U. L")],
)

densrnresi = dict(
    label="densrnresi", lean="denseRange__subtypeVal", module=CNT,
    text="The inclusion of a subset has dense range iff the subset is "
    "dense.  Compare ~ rnresi .",
    hyps=[], concl=f"|- ( {cj('ran ( _I |` S )')} = X <-> {DS} )",
    steps=[
        ("a", "rnresi", "", "|- ran ( _I |` S ) = S"),
        ("b", "fveq2i", "a", f"|- {cj('ran ( _I |` S )')} = {cj('S')}"),
        ("qed", "eqeq1i", "b", f"|- ( {cj('ran ( _I |` S )')} = X <-> "
         f"{DS} )"),
    ],
)

H6 = f"( J e. Top /\\ F : A --> X /\\ {cj('ran F')} = X )"
densrnn0 = thm(
    "densrnn0", "DenseRange.nonempty__iff",
    "A function with dense range has a nonempty domain iff the space is "
    "nonempty.  Compare ~ densn0 .",
    H6, "( A =/= (/) <-> X =/= (/) )",
    [
        ("j", "simp1", "", f"|- ( {H6} -> J e. Top )"),
        ("f", "simp2", "", f"|- ( {H6} -> F : A --> X )"),
        ("d", "simp3", "", f"|- ( {H6} -> {cj('ran F')} = X )"),
        ("r", "frnd", "f"),
        ("a0", "densn0", "1", f"|- ( ( J e. Top /\\ ran F C_ X /\\ "
         f"{cj('ran F')} = X ) -> ( ran F =/= (/) <-> X =/= (/) ) )"),
        ("a", "syl3anc", "j r d a0"),
        ("b0", "dm0rn0", "", "|- ( dom F = (/) <-> ran F = (/) )"),
        ("b1", "necon3bii", "b0", "|- ( dom F =/= (/) <-> ran F =/= (/) )"),
        ("c0", "fdmd", "f"),
        ("c1", "neeq1d", "c0", f"|- ( {H6} -> ( dom F =/= (/) <-> "
         "A =/= (/) ) )"),
        ("c2", "bitr3id", "b1 c1"),
        ("qed", "bitr3d", "c2 a"),
    ],
    hyps=[HX],
)

TB = "B e. TopBases"
H7 = f"( {TB} /\\ S C_ X )"
QX = "( x =/= (/) -> ( x i^i S ) =/= (/) )"
QY = "( y =/= (/) -> ( y i^i S ) =/= (/) )"
RX = f"A. x e. B {QX}"
RYJ = f"A. y e. J {QY}"
C7 = f"( ( {H7} /\\ {RX} ) /\\ ( y e. J /\\ y =/= (/) ) )"
D7 = f"( {C7} /\\ ( z e. B /\\ ( z =/= (/) /\\ z C_ y ) ) )"
QZ = "( z =/= (/) -> ( z i^i S ) =/= (/) )"
tgdens = thm(
    "tgdens", "IsTopologicalBasis.dense__iff",
    "A set is dense in the topology generated by a basis iff it meets "
    "every nonempty basis element.  Compare ~ densinopnb and ~ elcls3 .",
    H7, f"( {cj('S')} = X <-> {RX} )",
    [
        # Backward: every nonempty open set contains a nonempty basis set.
        ("d1", "simpllr", "", f"|- ( {D7} -> {RX} )"),
        ("d2", "simprl", "", f"|- ( {D7} -> z e. B )"),
        ("d3", "simprrl", "", f"|- ( {D7} -> z =/= (/) )"),
        ("d4", "simprrr", "", f"|- ( {D7} -> z C_ y )"),
        ("u1", "neeq1", "", "|- ( x = z -> ( x =/= (/) <-> z =/= (/) ) )"),
        ("u2", "ineq1", "", "|- ( x = z -> ( x i^i S ) = ( z i^i S ) )"),
        ("u3", "neeq1d", "u2", "|- ( x = z -> ( ( x i^i S ) =/= (/) <-> "
         "( z i^i S ) =/= (/) ) )"),
        ("u4", "imbi12d", "u1 u3", f"|- ( x = z -> ( {QX} <-> {QZ} ) )"),
        ("d5", "rspcv", "u4", f"|- ( z e. B -> ( {RX} -> {QZ} ) )"),
        ("d6", "sylc", "d2 d1 d5"),
        ("d7", "mpd", "d3 d6"),
        ("d8", "ssrind", "d4", f"|- ( {D7} -> ( z i^i S ) C_ "
         "( y i^i S ) )"),
        ("d9", "ssn0", "", "|- ( ( ( z i^i S ) C_ ( y i^i S ) /\\ "
         "( z i^i S ) =/= (/) ) -> ( y i^i S ) =/= (/) )"),
        ("d10", "syl2anc", "d8 d7 d9"),
        ("e", "rexlimdvaa", "d10"),
        ("f1", "simprl", "", f"|- ( {C7} -> y e. J )"),
        ("f2", "eleqtrdi", "f1 1"),
        ("f3", "simprr", "", f"|- ( {C7} -> y =/= (/) )"),
        ("f4", "tgn0", "", "|- ( ( y e. ( topGen ` B ) /\\ y =/= (/) ) -> "
         "E. z e. B ( z =/= (/) /\\ z C_ y ) )"),
        ("f5", "syl2anc", "f2 f3 f4"),
        ("g", "mpd", "f5 e"),
        ("h", "expr", "g"),
        ("i", "ralrimiva", "h", f"|- ( ( {H7} /\\ {RX} ) -> {RYJ} )"),
        ("bw", "ex", "i"),
        # Forward: basis sets are open.
        ("w0", "simpl", "", f"|- ( {H7} -> {TB} )"),
        ("w1", "bastg", "", f"|- ( {TB} -> B C_ ( topGen ` B ) )"),
        ("w2", "syl", "w0 w1"),
        ("w3", "sseqtrrdi", "w2 1"),
        ("w4", "ssralv", "", f"|- ( B C_ J -> ( {RYJ} -> "
         f"A. y e. B {QY} ) )"),
        ("w5", "syl", "w3 w4"),
        ("v1", "neeq1", "", "|- ( y = x -> ( y =/= (/) <-> x =/= (/) ) )"),
        ("v2", "ineq1", "", "|- ( y = x -> ( y i^i S ) = ( x i^i S ) )"),
        ("v3", "neeq1d", "v2", "|- ( y = x -> ( ( y i^i S ) =/= (/) <-> "
         "( x i^i S ) =/= (/) ) )"),
        ("v4", "imbi12d", "v1 v3", f"|- ( y = x -> ( {QY} <-> {QX} ) )"),
        ("v5", "cbvralvw", "v4", f"|- ( A. y e. B {QY} <-> {RX} )"),
        ("fw", "imbitrdi", "w5 v5"),
        ("eq", "impbid", "fw bw"),
        # Dense iff every nonempty open set meets the set.
        ("t0", "tgcl", "", f"|- ( {TB} -> ( topGen ` B ) e. Top )"),
        ("t1", "syl", "w0 t0"),
        ("t2", "eqeltrid", "1 t1"),
        ("s", "simpr", "", f"|- ( {H7} -> S C_ X )"),
        ("n0", "densinopnb", "2", f"|- ( ( J e. Top /\\ S C_ X ) -> "
         f"( {cj('S')} = X <-> {RYJ} ) )"),
        ("n1", "syl2anc", "t2 s n0"),
        ("qed", "bitrd", "n1 eq"),
    ],
    hyps=[("1", "|- J = ( topGen ` B )"), ("2", "|- X = U. J")],
    dv=["$d x y z $.", "$d x y z B $.", "$d x y z J $.", "$d x y z S $.",
        "$d x y z X $."],
    module=BAS,
)

LJ = "( ( limPt ` J ) ` S )"
MK = "( ( limPt ` K ) ` ( F \" S ) )"
H8 = f"( {FC} /\\ F : X -1-1-> Y /\\ S C_ X )"
C8 = f"( {H8} /\\ x e. {LJ} )"
D8 = "( S \\ { x } )"
FX = "( F ` x )"
lpima = thm(
    "lpima", "Continuous.image__derivedSet",
    "An injective continuous function maps limit points of a set to limit "
    "points of its image.  Compare ~ cnclsi and ~ islp .",
    H8, f"( F \" {LJ} ) C_ {MK}",
    [
        ("f", "simp1", "", f"|- ( {H8} -> {FC} )"),
        ("i", "simp2", "", f"|- ( {H8} -> F : X -1-1-> Y )"),
        ("s", "simp3", "", f"|- ( {H8} -> S C_ X )"),
        ("j0", "cntop1", "", f"|- ( {FC} -> J e. Top )"),
        ("j", "syl", "f j0"),
        ("k0", "cntop2", "", f"|- ( {FC} -> K e. Top )"),
        ("k", "syl", "f k0"),
        ("ff0", "f1f", "", "|- ( F : X -1-1-> Y -> F : X --> Y )"),
        ("ff", "syl", "i ff0"),
        ("fn", "ffnd", "ff"),
        ("l0", "lpss", "1", f"|- ( ( J e. Top /\\ S C_ X ) -> {LJ} C_ X )"),
        ("l", "syl2anc", "j s l0"),
        ("u0", "df-f1", "", "|- ( F : X -1-1-> Y <-> ( F : X --> Y /\\ "
         "Fun `' F ) )"),
        ("u1", "simprbi", "u0"),
        ("u2", "syl", "i u1"),
        ("w0", "imassrn", "", "|- ( F \" S ) C_ ran F"),
        ("w1", "frnd", "ff"),
        ("w", "sstrid", "w0 w1"),
        # Pointwise, under the extra antecedent x e. L.
        ("xl", "simpr", "", f"|- ( {C8} -> x e. {LJ} )"),
        ("f8", "adantr", "f", f"|- ( {C8} -> {FC} )"),
        ("j8", "adantr", "j", f"|- ( {C8} -> J e. Top )"),
        ("k8", "adantr", "k", f"|- ( {C8} -> K e. Top )"),
        ("s8", "adantr", "s", f"|- ( {C8} -> S C_ X )"),
        ("fn8", "adantr", "fn", f"|- ( {C8} -> F Fn X )"),
        ("l8", "adantr", "l", f"|- ( {C8} -> {LJ} C_ X )"),
        ("u8", "adantr", "u2", f"|- ( {C8} -> Fun `' F )"),
        ("w8", "adantr", "w", f"|- ( {C8} -> ( F \" S ) C_ Y )"),
        ("p1", "islp", "1", f"|- ( ( J e. Top /\\ S C_ X ) -> ( x e. {LJ} "
         f"<-> x e. {cj(D8)} ) )"),
        ("p2", "syl2anc", "j8 s8 p1"),
        ("p3", "mpbid", "xl p2"),
        ("ds0", "difss", "", f"|- {D8} C_ S"),
        ("ds", "sstrid", "ds0 s8"),
        ("cs0", "clsss3", "1", f"|- ( ( J e. Top /\\ {D8} C_ X ) -> "
         f"{cj(D8)} C_ X )"),
        ("cs", "syl2anc", "j8 ds cs0"),
        ("e1", "fnfvima", "", f"|- ( ( F Fn X /\\ {cj(D8)} C_ X /\\ x e. "
         f"{cj(D8)} ) -> {FX} e. ( F \" {cj(D8)} ) )"),
        ("e2", "syl3anc", "fn8 cs p3 e1"),
        ("c1", "cnclsi", "1", f"|- ( ( {FC} /\\ {D8} C_ X ) -> ( F \" "
         f"{cj(D8)} ) C_ {ck(f'( F \" {D8} )')} )"),
        ("c2", "syl2anc", "f8 ds c1"),
        ("e3", "sseldd", "c2 e2"),
        ("u3", "imadif", "", f"|- ( Fun `' F -> ( F \" {D8} ) = "
         "( ( F \" S ) \\ ( F \" { x } ) ) )"),
        ("u4", "syl", "u8 u3"),
        ("xx", "sseldd", "l8 xl"),
        ("v1", "fnsnfv", "", f"|- ( ( F Fn X /\\ x e. X ) -> {{ {FX} }} = "
         "( F \" { x } ) )"),
        ("v2", "syl2anc", "fn8 xx v1"),
        ("v3", "difeq2d", "v2", f"|- ( {C8} -> ( ( F \" S ) \\ "
         f"{{ {FX} }} ) = ( ( F \" S ) \\ ( F \" {{ x }} ) ) )"),
        ("v4", "eqtr4d", "u4 v3"),
        ("v5", "fveq2d", "v4", f"|- ( {C8} -> {ck(f'( F \" {D8} )')} = "
         f"{ck(f'( ( F \" S ) \\ {{ {FX} }} )')} )"),
        ("v6", "eleqtrd", "e3 v5"),
        ("q0", "islp", "2", f"|- ( ( K e. Top /\\ ( F \" S ) C_ Y ) -> "
         f"( {FX} e. {MK} <-> {FX} e. "
         f"{ck(f'( ( F \" S ) \\ {{ {FX} }} )')} ) )"),
        ("q1", "syl2anc", "k8 w8 q0"),
        ("q2", "mpbird", "v6 q1"),
        ("r", "ralrimiva", "q2", f"|- ( {H8} -> A. x e. {LJ} {FX} e. "
         f"{MK} )"),
        # Back to the image.
        ("g1", "ffund", "ff"),
        ("g2", "fdmd", "ff"),
        ("g3", "sseqtrrd", "l g2"),
        ("m0", "funimass4", "", f"|- ( ( Fun F /\\ {LJ} C_ dom F ) -> "
         f"( ( F \" {LJ} ) C_ {MK} <-> A. x e. {LJ} {FX} e. {MK} ) )"),
        ("m1", "syl2anc", "g1 g3 m0"),
        ("qed", "mpbird", "r m1"),
    ],
    dv=["$d x F $.", "$d x J $.", "$d x K $.", "$d x S $.", "$d x X $.",
        "$d x Y $."],
    module=DER,
)

ALL = [
    cnrnclsima, densima, densimass, densrnco, densrnresi, densrnn0, tgdens,
    lpima,
]
