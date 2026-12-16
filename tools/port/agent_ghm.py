"""Monoid and group homomorphism facts from Mathlib."""
AUTHOR = "opus"
HDEFS = "Mathlib.Algebra.Group.Hom.Defs"
HBASIC = "Mathlib.Algebra.Group.Hom.Basic"
KER = "Mathlib.Algebra.Group.Subgroup.Ker"
MH = "F e. ( S MndHom T )"
GH = "F e. ( S GrpHom T )"
HBS = "|- B = ( Base ` S )"
HCT = "|- C = ( Base ` T )"
HPS = "|- .+ = ( +g ` S )"
HQT = "|- .+^ = ( +g ` T )"
HZS = "|- .0. = ( 0g ` S )"
HZT = "|- Z = ( 0g ` T )"


def fx(a):
    """Returns the image of an expression under F."""
    return f"( F ` {a} )"


def qadd(a, b):
    """Returns a sum in the codomain."""
    return f"( {a} .+^ {b} )"


M3 = f"( {MH} /\\ X e. B /\\ Y e. B )"
XY0 = "( X .+ Y ) = .0."
FXY = qadd(fx("X"), fx("Y"))
mhmaddeq0 = dict(
    label="mhmaddeq0", lean="map__mul__eq__one", module=HDEFS,
    text="If two elements of a monoid add up to zero, so do their images "
    "under a monoid homomorphism.",
    hyps=[("b", HBS), ("p", HPS), ("q", HQT), ("z", HZS), ("y", HZT)],
    concl=f"|- ( {M3} -> ( {XY0} -> {FXY} = Z ) )",
    steps=[
        ("li", "mhmlin", "b p q",
         f"|- ( {M3} -> {fx('( X .+ Y )')} = {FXY} )"),
        ("l", "adantr", "li",
         f"|- ( ( {M3} /\\ {XY0} ) -> {fx('( X .+ Y )')} = {FXY} )"),
        ("ei", "fveq2", "",
         f"|- ( {XY0} -> {fx('( X .+ Y )')} = {fx('.0.')} )"),
        ("e", "adantl", "ei",
         f"|- ( ( {M3} /\\ {XY0} ) -> {fx('( X .+ Y )')} = {fx('.0.')} )"),
        ("c", "eqtr3d", "l e"),
        ("mi", "mhm0", "z y", f"|- ( {MH} -> {fx('.0.')} = Z )"),
        ("m3", "3ad2ant1", "mi", f"|- ( {M3} -> {fx('.0.')} = Z )"),
        ("m", "adantr", "m3",
         f"|- ( ( {M3} /\\ {XY0} ) -> {fx('.0.')} = Z )"),
        ("d", "eqtrd", "c m"),
        ("qed", "ex", "d"),
    ],
)


def exinv(label, lean, text, right):
    """Packs the transfer of a right or left inverse along a homomorphism."""
    a2 = f"( {MH} /\\ X e. B )"
    hs = "( X .+ y )" if right else "( y .+ X )"
    ts = qadd(fx("X"), "z") if right else qadd("z", fx("X"))
    tw = qadd(fx("X"), fx("y")) if right else qadd(fx("y"), fx("X"))
    ctx = f"( ( {a2} /\\ y e. B ) /\\ {hs} = .0. )"
    first, second = ("X", "y") if right else ("y", "X")
    return dict(
        label=label, lean=lean, module=HDEFS, text=text,
        dvlines=["$d y z $."] + [
            f"$d {v} {w} $." for v in ("y", "z")
            for w in ("B", "C", "F", "S", "T", "X", ".+", ".+^", ".0.", "Z")
        ],
        hyps=[("b", HBS), ("c", HCT), ("p", HPS), ("q", HQT), ("z", HZS),
              ("y", HZT)],
        concl=f"|- ( {a2} -> ( E. y e. B {hs} = .0. -> "
        f"E. z e. C {ts} = Z ) )",
        steps=[
            ("f", "simplll", "", f"|- ( {ctx} -> {MH} )"),
            ("x", "simpllr", "", f"|- ( {ctx} -> X e. B )"),
            ("w", "simplr", "", f"|- ( {ctx} -> y e. B )"),
            ("h", "simpr", "", f"|- ( {ctx} -> {hs} = .0. )"),
            ("fbi", "mhmf", "b c", f"|- ( {MH} -> F : B --> C )"),
            ("fb", "syl", "f fbi"),
            ("fyi", "ffvelcdm", "",
             f"|- ( ( F : B --> C /\\ y e. B ) -> {fx('y')} e. C )"),
            ("fy", "syl2anc", "fb w fyi"),
            ("ai", "mhmaddeq0", "b p q z y",
             f"|- ( ( {MH} /\\ {first} e. B /\\ {second} e. B ) -> "
             f"( {hs} = .0. -> {tw} = Z ) )"),
            ("a", "syl3anc", "f x w ai" if right else "f w x ai"),
            ("t", "mpd", "h a"),
            ("s1", "oveq2" if right else "oveq1", "",
             f"|- ( z = {fx('y')} -> {ts} = {tw} )"),
            ("s2", "eqeq1d", "s1",
             f"|- ( z = {fx('y')} -> ( {ts} = Z <-> {tw} = Z ) )"),
            ("s", "adantl", "s2",
             f"|- ( ( {ctx} /\\ z = {fx('y')} ) -> "
             f"( {ts} = Z <-> {tw} = Z ) )"),
            ("r", "rspcedvd", "fy s t",
             f"|- ( {ctx} -> E. z e. C {ts} = Z )"),
            ("r2", "ex", "r"),
            ("qed", "rexlimdva", "r2",
             f"|- ( {a2} -> ( E. y e. B {hs} = .0. -> "
             f"E. z e. C {ts} = Z ) )"),
        ],
    )


mhmrinvex = exinv(
    "mhmrinvex", "map__exists__right__inv",
    "If an element of a monoid has a right inverse, then so does its image "
    "under a monoid homomorphism.",
    True,
)

mhmlinvex = exinv(
    "mhmlinvex", "map__exists__left__inv",
    "If an element of a monoid has a left inverse, then so does its image "
    "under a monoid homomorphism.",
    False,
)

mhmne0 = dict(
    label="mhmne0", lean="ne__one__of__map", module=HDEFS,
    text="An element whose image under a monoid homomorphism is not zero is "
    "not zero.  Contrapositive of ~ mhm0 .",
    hyps=[("z", HZS), ("y", HZT)],
    concl=f"|- ( {MH} -> ( {fx('X')} =/= Z -> X =/= .0. ) )",
    steps=[
        ("e", "fveq2", "", f"|- ( X = .0. -> {fx('X')} = {fx('.0.')} )"),
        ("m", "mhm0", "z y", f"|- ( {MH} -> {fx('.0.')} = Z )"),
        ("c", "sylan9eqr", "e m",
         f"|- ( ( {MH} /\\ X = .0. ) -> {fx('X')} = Z )"),
        ("d", "ex", "c"),
        ("qed", "necon3d", "d"),
    ],
)

F3 = f"( {MH} /\\ F : B -1-1-> C /\\ X e. B )"
mhmf1eq0 = dict(
    label="mhmf1eq0", lean="map__eq__one__iff", module=HDEFS,
    text="An injective monoid homomorphism maps exactly zero to zero.  "
    "Generalizes ~ f1ghm0to0 to monoids.",
    hyps=[("b", HBS), ("z", HZS), ("y", HZT)],
    concl=f"|- ( {F3} -> ( {fx('X')} = Z <-> X = .0. ) )",
    steps=[
        ("f", "simp1", "", f"|- ( {F3} -> {MH} )"),
        ("i", "simp2", "", f"|- ( {F3} -> F : B -1-1-> C )"),
        ("x", "simp3", "", f"|- ( {F3} -> X e. B )"),
        ("smi", "mhmrcl1", "", f"|- ( {MH} -> S e. Mnd )"),
        ("sm", "syl", "f smi"),
        ("zbi", "mndidcl", "b z", "|- ( S e. Mnd -> .0. e. B )"),
        ("zb", "syl", "sm zbi"),
        ("e1i", "f1fveq", "",
         f"|- ( ( F : B -1-1-> C /\\ ( X e. B /\\ .0. e. B ) ) -> "
         f"( {fx('X')} = {fx('.0.')} <-> X = .0. ) )"),
        ("e1", "syl12anc", "i x zb e1i"),
        ("mi", "mhm0", "z y", f"|- ( {MH} -> {fx('.0.')} = Z )"),
        ("m", "syl", "f mi"),
        ("e2", "eqeq2d", "m",
         f"|- ( {F3} -> ( {fx('X')} = {fx('.0.')} <-> {fx('X')} = Z ) )"),
        ("qed", "bitr3d", "e2 e1"),
    ],
)

mhmf1ne0 = dict(
    label="mhmf1ne0", lean="map__ne__one__iff", module=HDEFS,
    text="An injective monoid homomorphism maps exactly the nonzero "
    "elements to nonzero elements.  Negated form of ~ mhmf1eq0 .",
    hyps=[("b", HBS), ("z", HZS), ("y", HZT)],
    concl=f"|- ( {F3} -> ( {fx('X')} =/= Z <-> X =/= .0. ) )",
    steps=[
        ("e", "mhmf1eq0", "b z y",
         f"|- ( {F3} -> ( {fx('X')} = Z <-> X = .0. ) )"),
        ("qed", "necon3bid", "e"),
    ],
)

RG = "F e. ( R GrpHom S )"
FX0 = "( ( F ` x ) = .0. <-> x = N )"
ghmf1b = dict(
    label="ghmf1b", lean="injective__iff__map__eq__one'", module=HBASIC,
    text="A group homomorphism is one-to-one iff exactly the zero maps to "
    "zero.  Biconditional form of ~ ghmf1 .",
    dvlines=[f"$d x {v} $." for v in ("A", "B", "F", "N", "R", "S", ".0.")],
    hyps=[("a", "|- A = ( Base ` R )"), ("b", "|- B = ( Base ` S )"),
          ("n", "|- N = ( 0g ` R )"), ("o", "|- .0. = ( 0g ` S )")],
    concl=f"|- ( {RG} -> ( F : A -1-1-> B <-> A. x e. A {FX0} ) )",
    steps=[
        ("ai", "f1ghm0to0", "a b n o",
         f"|- ( ( {RG} /\\ F : A -1-1-> B /\\ x e. A ) -> {FX0} )"),
        ("a1", "3expa", "ai"),
        ("a2", "ralrimiva", "a1",
         f"|- ( ( {RG} /\\ F : A -1-1-> B ) -> A. x e. A {FX0} )"),
        ("fw", "ex", "a2"),
        ("bi", "biimp", "",
         f"|- ( {FX0} -> ( ( F ` x ) = .0. -> x = N ) )"),
        ("b1", "ralimi", "bi",
         f"|- ( A. x e. A {FX0} -> "
         "A. x e. A ( ( F ` x ) = .0. -> x = N ) )"),
        ("b2", "ghmf1", "a b n o",
         f"|- ( {RG} -> ( F : A -1-1-> B <-> "
         "A. x e. A ( ( F ` x ) = .0. -> x = N ) ) )"),
        ("b3", "biimprd", "b2"),
        ("bw", "syl5", "b1 b3"),
        ("qed", "impbid", "fw bw"),
    ],
)

G3 = f"( {GH} /\\ U e. B /\\ V e. B )"
MG = "( -g ` S )"
IV = "( I ` V )"
ghmeqker2 = dict(
    label="ghmeqker2", lean="MonoidHom.eq__iff", module=KER,
    text="Two source points map to the same destination point under a group "
    "homomorphism iff the inverse of the second plus the first belongs to "
    "the kernel.  Variant of ~ ghmeqker .",
    hyps=[("b", HBS), ("z", "|- .0. = ( 0g ` T )"),
          ("k", "|- K = ( `' F \" { .0. } )"), ("p", HPS),
          ("i", "|- I = ( invg ` S )")],
    concl=f"|- ( {G3} -> ( ( F ` U ) = ( F ` V ) <-> "
    f"( {IV} .+ U ) e. K ) )",
    steps=[
        ("f", "simp1", "", f"|- ( {G3} -> {GH} )"),
        ("u", "simp2", "", f"|- ( {G3} -> U e. B )"),
        ("v", "simp3", "", f"|- ( {G3} -> V e. B )"),
        ("m", "eqid", "", f"|- {MG} = {MG}"),
        ("e1", "ghmeqker", "b z k m",
         f"|- ( {G3} -> ( ( F ` U ) = ( F ` V ) <-> "
         f"( U {MG} V ) e. K ) )"),
        ("svi", "grpsubval", "b p i m",
         f"|- ( ( U e. B /\\ V e. B ) -> ( U {MG} V ) = ( U .+ {IV} ) )"),
        ("sv", "syl2anc", "u v svi"),
        ("e2", "eleq1d", "sv",
         f"|- ( {G3} -> ( ( U {MG} V ) e. K <-> ( U .+ {IV} ) e. K ) )"),
        ("nki", "ghmker", "z", f"|- ( {GH} -> "
         "( `' F \" { .0. } ) e. ( NrmSGrp ` S ) )"),
        ("nk1", "eqeltrid", "k nki",
         f"|- ( {GH} -> K e. ( NrmSGrp ` S ) )"),
        ("nk", "syl", "f nk1"),
        ("gi", "ghmgrp1", "", f"|- ( {GH} -> S e. Grp )"),
        ("g", "syl", "f gi"),
        ("ivi", "grpinvcl", "b i",
         f"|- ( ( S e. Grp /\\ V e. B ) -> {IV} e. B )"),
        ("iv", "syl2anc", "g v ivi"),
        ("nbi", "nsgbi", "b p",
         f"|- ( ( K e. ( NrmSGrp ` S ) /\\ U e. B /\\ {IV} e. B ) -> "
         f"( ( U .+ {IV} ) e. K <-> ( {IV} .+ U ) e. K ) )"),
        ("e3", "syl3anc", "nk u iv nbi"),
        ("qed", "3bitrd", "e1 e2 e3"),
    ],
)

H3 = f"( {GH} /\\ U e. X /\\ V e. X )"
MV = "( M ` V )"
ghmaddinv = dict(
    label="ghmaddinv", lean="map__mul__inv", module=HDEFS,
    text="A group homomorphism maps a sum with an inverse to the sum with "
    "the inverse of the image.  Compare ~ ghmsub .",
    hyps=[("x", "|- X = ( Base ` S )"), ("a", HPS), ("b", HQT),
          ("y", "|- M = ( invg ` S )"), ("z", "|- N = ( invg ` T )")],
    concl=f"|- ( {H3} -> ( F ` ( U .+ {MV} ) ) = "
    f"( ( F ` U ) .+^ ( N ` ( F ` V ) ) ) )",
    steps=[
        ("f", "simp1", "", f"|- ( {H3} -> {GH} )"),
        ("u", "simp2", "", f"|- ( {H3} -> U e. X )"),
        ("v", "simp3", "", f"|- ( {H3} -> V e. X )"),
        ("gi", "ghmgrp1", "", f"|- ( {GH} -> S e. Grp )"),
        ("g", "syl", "f gi"),
        ("mvi", "grpinvcl", "x y",
         f"|- ( ( S e. Grp /\\ V e. X ) -> {MV} e. X )"),
        ("mv", "syl2anc", "g v mvi"),
        ("li", "ghmlin", "x a b",
         f"|- ( ( {GH} /\\ U e. X /\\ {MV} e. X ) -> "
         f"( F ` ( U .+ {MV} ) ) = ( ( F ` U ) .+^ ( F ` {MV} ) ) )"),
        ("l", "syl3anc", "f u mv li"),
        ("ii", "ghminv", "x y z",
         f"|- ( ( {GH} /\\ V e. X ) -> "
         f"( F ` {MV} ) = ( N ` ( F ` V ) ) )"),
        ("i", "syl2anc", "f v ii"),
        ("o", "oveq2d", "i",
         f"|- ( {H3} -> ( ( F ` U ) .+^ ( F ` {MV} ) ) = "
         f"( ( F ` U ) .+^ ( N ` ( F ` V ) ) ) )"),
        ("qed", "eqtrd", "l o"),
    ],
)

ALL = [mhmaddeq0, mhmrinvex, mhmlinvex, mhmne0, mhmf1eq0, mhmf1ne0,
       ghmf1b, ghmeqker2, ghmaddinv]
