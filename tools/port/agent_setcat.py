"""Elements, initial and terminal objects in the category of sets."""
AUTHOR = "opus"
TB = "Mathlib.CategoryTheory.Types.Basic"
TC = "Mathlib.CategoryTheory.Limits.Types.Coproducts"
TP = "Mathlib.CategoryTheory.Limits.Types.Products"

HC = ("c", "|- C = ( SetCat ` U )")
HU = ("u", "|- ( ph -> U e. V )")
HX = ("x", "|- ( ph -> X e. U )")
BC = "( Base ` C )"
HOM = "( Hom ` C )"


def eqid(name, cls):
    """Returns a step proving that a class equals itself."""
    return (name, "eqid", "", f"|- {cls} = {cls}")


setccofv = dict(
    label="setccofv", lean="CategoryTheory.types__comp__apply", module=TB,
    text="Value of a composite of functions in the category of sets.  "
    "Compare ~ setcco .",
    hyps=[HC, HU, ("o", "|- .x. = ( comp ` C )"), HX,
          ("y", "|- ( ph -> Y e. U )"), ("z", "|- ( ph -> Z e. U )"),
          ("f", "|- ( ph -> F : X --> Y )"), ("g", "|- ( ph -> G : Y --> Z )"),
          ("a", "|- ( ph -> A e. X )")],
    concl="|- ( ph -> ( ( G ( <. X , Y >. .x. Z ) F ) ` A ) = "
    "( G ` ( F ` A ) ) )",
    steps=[
        ("c1", "setcco", "c u o x y z f g"),
        ("c2", "fveq1d", "c1",
         "|- ( ph -> ( ( G ( <. X , Y >. .x. Z ) F ) ` A ) = "
         "( ( G o. F ) ` A ) )"),
        ("c3", "fvco3", "",
         "|- ( ( F : X --> Y /\\ A e. X ) -> ( ( G o. F ) ` A ) = "
         "( G ` ( F ` A ) ) )"),
        ("c4", "syl2anc", "f a c3"),
        ("qed", "eqtrd", "c2 c4"),
    ],
)

setcidfv = dict(
    label="setcidfv", lean="CategoryTheory.types__id__apply", module=TB,
    text="Value of an identity function in the category of sets.  Compare "
    "~ setcid .",
    hyps=[HC, ("o", "|- .1. = ( Id ` C )"), HU, HX,
          ("a", "|- ( ph -> A e. X )")],
    concl="|- ( ph -> ( ( .1. ` X ) ` A ) = A )",
    steps=[
        ("c1", "setcid", "c o u x"),
        ("c2", "fveq1d", "c1",
         "|- ( ph -> ( ( .1. ` X ) ` A ) = ( ( _I |` X ) ` A ) )"),
        ("c3", "fvresi", "", "|- ( A e. X -> ( ( _I |` X ) ` A ) = A )"),
        ("c4", "syl", "a c3"),
        ("qed", "eqtrd", "c2 c4"),
    ],
)

DV = ["$d b h $.", "$d b h C $.", "$d b h U $.", "$d b h V $.",
      "$d b h X $.", "$d b h ph $."]


def ad(p, ante, items):
    """Returns ` adantr ` steps for ` ( ph -> s ) ` into a context."""
    return [(p + n, "adantr", n, f"|- ( ( ph /\\ {ante} ) -> {s} )")
            for n, s in items]


def eusub(p, ctx, b, h1, h2):
    """Returns steps rewriting ` E! h h e. h1 ` to ` E! h h e. h2 ` ."""
    return [
        (p + "1", "eleq2d", p + "0",
         f"|- ( {ctx} -> ( h e. {h1} <-> h e. {h2} ) )"),
        (p, "eubidv", p + "1",
         f"|- ( {ctx} -> ( E! h h e. {h1} <-> E! h h e. {h2} ) )"),
    ]


INIT = "X e. ( InitO ` C )"
CTXF = f"( ph /\\ {INIT} )"
CTXB = "( ph /\\ X = (/) )"
CTXB2 = f"( {CTXB} /\\ b e. {BC} )"

setcinito = dict(
    label="setcinito", lean="CategoryTheory.Limits.Types.initial__iff__empty",
    module=TC,
    text="A set is an initial object of the category of sets iff it is "
    "empty, provided the empty set is an object.",
    hyps=[HC, HU, HX, ("0", "|- ( ph -> (/) e. U )")],
    concl=f"|- ( ph -> ( {INIT} <-> X = (/) ) )",
    dvlines=DV,
    steps=[
        eqid("eB", BC), eqid("eH", HOM),
        ("cc0", "setccat", "c", "|- ( U e. V -> C e. Cat )"),
        ("cc", "syl", "u cc0"),
        ("sb", "setcbas", "c u"),
        ("xb", "eleqtrd", "x sb"),
    ] + ad("a", INIT, [("u", "U e. V"), ("x", "X e. U"), ("0", "(/) e. U"),
                       ("sb", f"U = {BC}")]) + [
        ("f1", "isinitoi", "eB eH cc",
         f"|- ( ( ph /\\ {INIT} ) -> ( X e. {BC} /\\ "
         f"A. b e. {BC} E! h h e. ( X {HOM} b ) ) )"),
        ("f2", "simprd", "f1"),
        ("f3", "eleqtrd", "a0 asb"),
        ("s0", "oveq2", "",
         f"|- ( b = (/) -> ( X {HOM} b ) = ( X {HOM} (/) ) )"),
    ] + eusub("s", "b = (/)", "b", f"( X {HOM} b )", f"( X {HOM} (/) )") + [
        ("f4", "rspcdva", "s f2 f3"),
        ("f5a", "euex", "",
         f"|- ( E! h h e. ( X {HOM} (/) ) -> E. h h e. ( X {HOM} (/) ) )"),
        ("f5", "syl", "f4 f5a"),
        ("f6", "n0", "",
         f"|- ( ( X {HOM} (/) ) =/= (/) <-> E. h h e. ( X {HOM} (/) ) )"),
        ("f7", "sylibr", "f5 f6"),
        ("f8", "setchom", "c au eH ax a0"),
        ("f9", "neeq1d", "f8",
         f"|- ( {CTXF} -> ( ( X {HOM} (/) ) =/= (/) <-> "
         "( (/) ^m X ) =/= (/) ) )"),
        ("f10", "mpbid", "f7 f9"),
        ("m0", "map0b", "", "|- ( X =/= (/) -> ( (/) ^m X ) = (/) )"),
        ("m1", "necon1i", "m0"),
        ("fwd", "syl", "f10 m1"),
    ] + ad("b", "X = (/)", [("u", "U e. V"), ("cc", "C e. Cat"),
                            ("xb", f"X e. {BC}"), ("x", "X e. U"),
                            ("sb", f"U = {BC}")]) + [
        ("r1", "isinito", "eB eH bcc bxb",
         f"|- ( {CTXB} -> ( {INIT} <-> "
         f"A. b e. {BC} E! h h e. ( X {HOM} b ) ) )"),
        ("k1", "simpr", "", f"|- ( {CTXB2} -> b e. {BC} )"),
        ("ku", "adantr", "bu", f"|- ( {CTXB2} -> U e. V )"),
        ("kx", "adantr", "bx", f"|- ( {CTXB2} -> X e. U )"),
        ("ks", "adantr", "bsb", f"|- ( {CTXB2} -> U = {BC} )"),
        ("k2", "eleqtrrd", "k1 ks"),
        ("k3", "setchom", "c ku eH kx k2"),
        ("k4", "simplr", "", f"|- ( {CTXB2} -> X = (/) )"),
        ("k5", "oveq2d", "k4",
         f"|- ( {CTXB2} -> ( b ^m X ) = ( b ^m (/) ) )"),
        ("k6", "map0e", "", "|- ( b e. U -> ( b ^m (/) ) = 1o )"),
        ("k7", "syl", "k2 k6"),
        ("t0", "3eqtrd", "k3 k5 k7"),
    ] + eusub("t", CTXB2, "b", f"( X {HOM} b )", "1o") + [
        ("e1", "1oex", ""),
        ("e2", "enref", "e1"),
        ("e3", "euen1b", "", "|- ( 1o ~~ 1o <-> E! h h e. 1o )"),
        ("e4", "mpbi", "e2 e3"),
        ("e5", "a1i", "e4", f"|- ( {CTXB2} -> E! h h e. 1o )"),
        ("e6", "mpbird", "e5 t"),
        ("e7", "ralrimiva", "e6"),
        ("bwd", "mpbird", "e7 r1"),
        ("qed", "impbida", "fwd bwd"),
    ],
)

TERM = "X e. ( TermO ` C )"
CTXT = f"( ph /\\ {TERM} )"
CTXE = "( ph /\\ X ~~ 1o )"
CTXE2 = f"( {CTXE} /\\ b e. {BC} )"

setctermo = dict(
    label="setctermo", lean=None, module=TP,
    text="A set is a terminal object of the category of sets iff it is a "
    "singleton, provided ` 1o ` is an object.  This is "
    "CategoryTheory.Limits.Types.isTerminalEquivUnique in "
    "Mathlib.CategoryTheory.Limits.Types.Products, an equivalence of "
    "types.",
    hyps=[HC, HU, HX, ("1", "|- ( ph -> 1o e. U )")],
    concl=f"|- ( ph -> ( {TERM} <-> X ~~ 1o ) )",
    dvlines=DV,
    steps=[
        eqid("eB", BC), eqid("eH", HOM),
        ("cc0", "setccat", "c", "|- ( U e. V -> C e. Cat )"),
        ("cc", "syl", "u cc0"),
        ("sb", "setcbas", "c u"),
        ("xb", "eleqtrd", "x sb"),
    ] + ad("a", TERM, [("u", "U e. V"), ("x", "X e. U"), ("1", "1o e. U"),
                       ("sb", f"U = {BC}")]) + [
        ("f1", "istermoi", "eB eH cc",
         f"|- ( ( ph /\\ {TERM} ) -> ( X e. {BC} /\\ "
         f"A. b e. {BC} E! h h e. ( b {HOM} X ) ) )"),
        ("f2", "simprd", "f1"),
        ("f3", "eleqtrd", "a1 asb"),
        ("s0", "oveq1", "",
         f"|- ( b = 1o -> ( b {HOM} X ) = ( 1o {HOM} X ) )"),
    ] + eusub("s", "b = 1o", "b", f"( b {HOM} X )", f"( 1o {HOM} X )") + [
        ("f4", "rspcdva", "s f2 f3"),
        ("g0", "setchom", "c au eH a1 ax"),
    ] + eusub("g", CTXT, "b", f"( 1o {HOM} X )", "( X ^m 1o )") + [
        ("f5", "mpbid", "f4 g"),
        ("f6", "euen1b", "",
         "|- ( ( X ^m 1o ) ~~ 1o <-> E! h h e. ( X ^m 1o ) )"),
        ("f7", "sylibr", "f5 f6"),
        ("p0", "0ex", ""),
        ("p1", "a1i", "p0", f"|- ( {CTXT} -> (/) e. _V )"),
        ("p2", "mapsnend", "ax p1"),
        ("p3", "df1o2", ""),
        ("p4", "oveq2i", "p3",
         "|- ( X ^m 1o ) = ( X ^m { (/) } )"),
        ("p5", "eqbrtrid", "p4 p2"),
        ("p6", "ensymd", "p5"),
        ("p7", "entr", "",
         "|- ( ( X ~~ ( X ^m 1o ) /\\ ( X ^m 1o ) ~~ 1o ) -> X ~~ 1o )"),
        ("fwd", "syl2anc", "p6 f7 p7"),
    ] + ad("b", "X ~~ 1o", [("u", "U e. V"), ("cc", "C e. Cat"),
                            ("xb", f"X e. {BC}"), ("x", "X e. U"),
                            ("sb", f"U = {BC}")]) + [
        ("r1", "istermo", "eB eH bcc bxb",
         f"|- ( {CTXE} -> ( {TERM} <-> "
         f"A. b e. {BC} E! h h e. ( b {HOM} X ) ) )"),
        ("k1", "simpr", "", f"|- ( {CTXE2} -> b e. {BC} )"),
        ("ku", "adantr", "bu", f"|- ( {CTXE2} -> U e. V )"),
        ("kx", "adantr", "bx", f"|- ( {CTXE2} -> X e. U )"),
        ("ks", "adantr", "bsb", f"|- ( {CTXE2} -> U = {BC} )"),
        ("k2", "eleqtrrd", "k1 ks"),
        ("t0", "setchom", "c ku eH k2 kx"),
        ("k4", "simplr", "", f"|- ( {CTXE2} -> X ~~ 1o )"),
        ("k5", "enrefg", "", "|- ( b e. U -> b ~~ b )"),
        ("k6", "syl", "k2 k5"),
        ("k7", "mapen", "",
         "|- ( ( X ~~ 1o /\\ b ~~ b ) -> ( X ^m b ) ~~ ( 1o ^m b ) )"),
        ("k8", "syl2anc", "k4 k6 k7"),
        ("k9", "map1", "", "|- ( b e. U -> ( 1o ^m b ) ~~ 1o )"),
        ("k10", "syl", "k2 k9"),
        ("k11", "entr", "",
         "|- ( ( ( X ^m b ) ~~ ( 1o ^m b ) /\\ ( 1o ^m b ) ~~ 1o ) -> "
         "( X ^m b ) ~~ 1o )"),
        ("k12", "syl2anc", "k8 k10 k11"),
        ("k13", "euen1b", "",
         "|- ( ( X ^m b ) ~~ 1o <-> E! h h e. ( X ^m b ) )"),
        ("k14", "sylib", "k12 k13"),
    ] + eusub("t", CTXE2, "b", f"( b {HOM} X )", "( X ^m b )") + [
        ("e6", "mpbird", "k14 t"),
        ("e7", "ralrimiva", "e6"),
        ("bwd", "mpbird", "e7 r1"),
        ("qed", "impbida", "fwd bwd"),
    ],
)

# Elementwise functoriality of functors into the category of sets.
SB = "( Base ` S )"
FX, FY, FZ = "( F ` X )", "( F ` Y )", "( F ` Z )"
GM, GN = "( ( X G Y ) ` M )", "( ( Y G Z ) ` N )"
FH = [
    ("s", "|- S = ( SetCat ` U )"), HU,
    ("b", "|- B = ( Base ` D )"), ("h", "|- H = ( Hom ` D )"),
    ("f", "|- ( ph -> F ( D Func S ) G )"),
    ("x", "|- ( ph -> X e. B )"),
]


def objs(names):
    """Returns steps for ` ( F ` X ) e. U ` for the given objects."""
    steps = [
        eqid("eSB", SB), eqid("eJ", "( Hom ` S )"),
        ("sb", "setcbas", "s u"),
        ("f1", "funcf1", "b eSB f"),
    ]
    for o in names:
        steps += [(f"o{o}", "ffvelcdmd", f"f1 {o}"),
                  (f"u{o}", "eleqtrrd", f"o{o} sb")]
    return steps


def mapfun(p, x, y, m, fx, fy):
    """Returns steps proving that the image of ` m ` is a function."""
    gm = f"( ( {x} G {y} ) ` {m} )"
    return [
        (p + "1", "funcf2", f"b h eJ f {x.lower()} {y.lower()}"),
        (p + "2", "ffvelcdmd", f"{p}1 {m.lower()}"),
        (p + "3", "elsetchom", f"s u eJ u{x.lower()} u{y.lower()}",
         f"|- ( ph -> ( {gm} e. ( {fx} ( Hom ` S ) {fy} ) <-> "
         f"{gm} : {fx} --> {fy} ) )"),
        (p, "mpbid", f"{p}2 {p}3"),
    ]


setcfuncco = dict(
    label="setcfuncco", lean=None, module=TB,
    text="A functor into the category of sets maps a composite to the "
    "composite of functions, elementwise.  This is "
    "CategoryTheory.FunctorToTypes.map__comp__apply, generated by the "
    "elementwise attribute from CategoryTheory.Functor.map__comp in "
    "Mathlib.CategoryTheory.Types.Basic.  Compare ~ funcco .",
    hyps=FH + [
        ("y", "|- ( ph -> Y e. B )"), ("z", "|- ( ph -> Z e. B )"),
        ("o", "|- .x. = ( comp ` D )"),
        ("m", "|- ( ph -> M e. ( X H Y ) )"),
        ("n", "|- ( ph -> N e. ( Y H Z ) )"),
        ("a", f"|- ( ph -> A e. {FX} )"),
    ],
    concl="|- ( ph -> ( ( ( X G Z ) ` ( N ( <. X , Y >. .x. Z ) M ) ) ` A )"
    f" = ( {GN} ` ( {GM} ` A ) ) )",
    steps=objs("xyz") + mapfun("gm", "X", "Y", "M", FX, FY)
    + mapfun("gn", "Y", "Z", "N", FY, FZ) + [
        eqid("eO", "( comp ` S )"),
        ("c1", "funcco", "b h o eO f x y z m n"),
        ("c2", "fveq1d", "c1",
         "|- ( ph -> ( ( ( X G Z ) ` ( N ( <. X , Y >. .x. Z ) M ) ) ` A ) "
         f"= ( ( {GN} ( <. {FX} , {FY} >. ( comp ` S ) {FZ} ) {GM} ) ` A ) "
         ")"),
        ("c3", "setccofv", "s u eO ux uy uz gm gn a"),
        ("qed", "eqtrd", "c2 c3"),
    ],
)

setcfuncid = dict(
    label="setcfuncid", lean=None, module=TB,
    text="A functor into the category of sets maps an identity morphism to "
    "an identity function, elementwise.  This is "
    "CategoryTheory.FunctorToTypes.map__id__apply, generated by the "
    "elementwise attribute from CategoryTheory.Functor.map__id in "
    "Mathlib.CategoryTheory.Types.Basic.  Compare ~ funcid .",
    hyps=[t for t in FH if t[0] != "h"] + [
        ("1", "|- .1. = ( Id ` D )"),
        ("a", f"|- ( ph -> A e. {FX} )"),
    ],
    concl="|- ( ph -> ( ( ( X G X ) ` ( .1. ` X ) ) ` A ) = A )",
    steps=objs("x") + [
        eqid("eI", "( Id ` S )"),
        ("c1", "funcid", "b 1 eI f x"),
        ("c2", "fveq1d", "c1",
         "|- ( ph -> ( ( ( X G X ) ` ( .1. ` X ) ) ` A ) = "
         f"( ( ( Id ` S ) ` {FX} ) ` A ) )"),
        ("c3", "setcidfv", "s eI u ux a"),
        ("qed", "eqtrd", "c2 c3"),
    ],
)

ALL = [setccofv, setcidfv, setcinito, setctermo, setcfuncco, setcfuncid]
