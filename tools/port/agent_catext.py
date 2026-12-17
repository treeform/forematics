"""Morphisms determined by composites with all morphisms, from Mathlib."""
AUTHOR = "opus"
CB = "Mathlib.CategoryTheory.Category.Basic"

HB = ("b", "|- B = ( Base ` C )")
HH = ("h", "|- H = ( Hom ` C )")
HO = ("o", "|- .x. = ( comp ` C )")
HI = ("i", "|- .1. = ( Id ` C )")
HC = ("c", "|- ( ph -> C e. Cat )")
HX = ("x", "|- ( ph -> X e. B )")
HY = ("y", "|- ( ph -> Y e. B )")
DV = [
    "$d k z B $.  $d k z C $.  $d k z F $.  $d k z H $.  $d k z X $.",
    "$d k z .x. $.  $d k z .1. $.  $d k z ph $.  $d k z $.",
]
DVY = ["$d k z Y $.  $d k z G $."]


def co(g, x, y, z, f):
    """Returns the composite of ` f : x --> y ` and ` g : y --> z ` ."""
    return f"( {g} ( <. {x} , {y} >. .x. {z} ) {f} )"


def spec(obj, hom, bodyz, bodyy, bodyi, objeq, ideq):
    """Returns steps specializing the hypothesis w to ` obj ` and its
    identity.  The bodies are the equations at ` z ` , at ` obj ` and at the
    identity; objeq and ideq rewrite the bodies under the equalities."""
    cz = "( ph /\\ z = " + obj + " )"
    ci = f"( ph /\\ k = ( .1. ` {obj} ) )"
    homz, homy = hom("z"), hom(obj)
    return [
        ("id", "catidcl", "b h i c " + obj.lower(),
         f"|- ( ph -> ( .1. ` {obj} ) e. {homy} )"),
        ("e1", "simpr", "", f"|- ( {cz} -> z = {obj} )"),
        ("e2", "oveq2d" if homz.endswith("z )") else "oveq1d", "e1", f"|- ( {cz} -> {homz} = {homy} )"),
    ] + objeq(cz) + [
        ("e7", "raleqbidv", "e2 e6",
         f"|- ( {cz} -> ( A. k e. {homz} {bodyz} <-> "
         f"A. k e. {homy} {bodyy} ) )"),
        ("r1", "rspcdv", obj.lower() + " e7",
         f"|- ( ph -> ( A. z e. B A. k e. {homz} {bodyz} -> "
         f"A. k e. {homy} {bodyy} ) )"),
        ("f1", "simpr", "", f"|- ( {ci} -> k = ( .1. ` {obj} ) )"),
    ] + ideq(ci) + [
        ("r2", "rspcdv", "id f4",
         f"|- ( ph -> ( A. k e. {homy} {bodyy} -> {bodyi} ) )"),
        ("a2", "syld", "r1 r2"),
    ]


def post_objeq(f, g, x, y):
    """Rewrites ` k o. f ` when the codomain object z becomes y."""
    def steps(cz):
        a, b = f"( <. {x} , {y} >. .x. z )", f"( <. {x} , {y} >. .x. {y} )"
        out = [
            ("e3", "oveq2d", "e1", f"|- ( {cz} -> {a} = {b} )"),
            ("e4", "oveqd", "e3",
             f"|- ( {cz} -> {co('k', x, y, 'z', f)} = "
             f"{co('k', x, y, y, f)} )"),
        ]
        if g == "k":
            out.append(("e5", "eqidd", "", f"|- ( {cz} -> k = k )"))
        else:
            out.append(("e5", "oveqd", "e3",
                        f"|- ( {cz} -> {co('k', x, y, 'z', g)} = "
                        f"{co('k', x, y, y, g)} )"))
        out.append(("e6", "eqeq12d", "e4 e5"))
        return out
    return steps


def post_ideq(f, g, x, y):
    """Rewrites ` k o. f ` when k becomes the identity of y."""
    def steps(ci):
        i = f"( .1. ` {y} )"
        out = [("f2", "oveq1d", "f1",
                f"|- ( {ci} -> {co('k', x, y, y, f)} = {co(i, x, y, y, f)} )")]
        if g == "k":
            out.append(("f3", "simpr", "", f"|- ( {ci} -> k = {i} )"))
        else:
            out.append(("f3", "oveq1d", "f1",
                        f"|- ( {ci} -> {co('k', x, y, y, g)} = "
                        f"{co(i, x, y, y, g)} )"))
        out.append(("f4", "eqeq12d", "f2 f3"))
        return out
    return steps


def pre_objeq(f, g, x, y):
    """Rewrites ` f o. k ` when the domain object z becomes x."""
    def steps(cz):
        a, b = f"( <. z , {x} >. .x. {y} )", f"( <. {x} , {x} >. .x. {y} )"
        out = [
            ("e8", "opeq1d", "e1", f"|- ( {cz} -> <. z , {x} >. = "
             f"<. {x} , {x} >. )"),
            ("e3", "oveq1d", "e8", f"|- ( {cz} -> {a} = {b} )"),
            ("e4", "oveqd", "e3",
             f"|- ( {cz} -> {co(f, 'z', x, y, 'k')} = "
             f"{co(f, x, x, y, 'k')} )"),
        ]
        if g == "k":
            out.append(("e5", "eqidd", "", f"|- ( {cz} -> k = k )"))
        else:
            out.append(("e5", "oveqd", "e3",
                        f"|- ( {cz} -> {co(g, 'z', x, y, 'k')} = "
                        f"{co(g, x, x, y, 'k')} )"))
        out.append(("e6", "eqeq12d", "e4 e5"))
        return out
    return steps


def pre_ideq(f, g, x, y):
    """Rewrites ` f o. k ` when k becomes the identity of x."""
    def steps(ci):
        i = f"( .1. ` {x} )"
        out = [("f2", "oveq2d", "f1",
                f"|- ( {ci} -> {co(f, x, x, y, 'k')} = {co(f, x, x, y, i)} )")]
        if g == "k":
            out.append(("f3", "simpr", "", f"|- ( {ci} -> k = {i} )"))
        else:
            out.append(("f3", "oveq2d", "f1",
                        f"|- ( {ci} -> {co(g, x, x, y, 'k')} = "
                        f"{co(g, x, x, y, i)} )"))
        out.append(("f4", "eqeq12d", "f2 f3"))
        return out
    return steps


QZ = "( k ( <. X , Y >. .x. z ) F ) = ( k ( <. X , Y >. .x. z ) G )"
QY = "( k ( <. X , Y >. .x. Y ) F ) = ( k ( <. X , Y >. .x. Y ) G )"
QI = (f"{co('( .1. ` Y )', 'X', 'Y', 'Y', 'F')} = "
      f"{co('( .1. ` Y )', 'X', 'Y', 'Y', 'G')}")

cateqpost = dict(
    label="cateqpost", lean="CategoryTheory.eq__of__comp__left__eq",
    module=CB,
    text="Two morphisms ` F , G : X --> Y ` are equal if every morphism out "
    "of ` Y ` gives the same composite with both.  Compare ~ epii .",
    hyps=[HB, HH, HO, HI, HC, HX, HY,
          ("f", "|- ( ph -> F e. ( X H Y ) )"),
          ("g", "|- ( ph -> G e. ( X H Y ) )")],
    dvlines=DV + DVY,
    concl=f"|- ( ph -> ( A. z e. B A. k e. ( Y H z ) {QZ} -> F = G ) )",
    steps=spec("Y", lambda o: f"( Y H {o} )", QZ, QY, QI,
               post_objeq("F", "G", "X", "Y"), post_ideq("F", "G", "X", "Y")) + [
        ("l1", "catlid", "b h i c x o y f"),
        ("l2", "catlid", "b h i c x o y g"),
        ("e", "eqeq12d", "l1 l2"),
        ("ei", "biimpd", "e"),
        ("qed", "syld", "a2 ei"),
    ],
)

RZ = "( k ( <. X , X >. .x. z ) F ) = k"
RY = "( k ( <. X , X >. .x. X ) F ) = k"
RI = f"{co('( .1. ` X )', 'X', 'X', 'X', 'F')} = ( .1. ` X )"

catidpost = dict(
    label="catidpost", lean="CategoryTheory.id__of__comp__left__id",
    module=CB,
    text="An endomorphism ` F ` of ` X ` is the identity if composing any "
    "morphism out of ` X ` with it gives that morphism back.  Compare ~ "
    "catlid .",
    hyps=[HB, HH, HO, HI, HC, HX,
          ("f", "|- ( ph -> F e. ( X H X ) )")],
    dvlines=DV,
    concl=f"|- ( ph -> ( A. z e. B A. k e. ( X H z ) {RZ} -> "
    "F = ( .1. ` X ) ) )",
    steps=spec("X", lambda o: f"( X H {o} )", RZ, RY, RI,
               post_objeq("F", "k", "X", "X"), post_ideq("F", "k", "X", "X")) + [
        ("l1", "catlid", "b h i c x o x f"),
        ("e", "eqeq1d", "l1", f"|- ( ph -> ( {co('( .1. ` X )', 'X', 'X', 'X', 'F')} = ( .1. ` X ) <-> "
         "F = ( .1. ` X ) ) )"),
        ("ei", "biimpd", "e"),
        ("qed", "syld", "a2 ei"),
    ],
)

SZ = "( F ( <. z , X >. .x. Y ) k ) = ( G ( <. z , X >. .x. Y ) k )"
SY = "( F ( <. X , X >. .x. Y ) k ) = ( G ( <. X , X >. .x. Y ) k )"
SI = (f"{co('F', 'X', 'X', 'Y', '( .1. ` X )')} = "
      f"{co('G', 'X', 'X', 'Y', '( .1. ` X )')}")

cateqpre = dict(
    label="cateqpre", lean="CategoryTheory.eq__of__comp__right__eq",
    module=CB,
    text="Two morphisms ` F , G : X --> Y ` are equal if every morphism into "
    "` X ` gives the same composite with both.  Compare ~ moni .",
    hyps=[HB, HH, HO, HI, HC, HX, HY,
          ("f", "|- ( ph -> F e. ( X H Y ) )"),
          ("g", "|- ( ph -> G e. ( X H Y ) )")],
    dvlines=DV + DVY,
    concl=f"|- ( ph -> ( A. z e. B A. k e. ( z H X ) {SZ} -> F = G ) )",
    steps=spec("X", lambda o: f"( {o} H X )", SZ, SY, SI,
               pre_objeq("F", "G", "X", "Y"), pre_ideq("F", "G", "X", "Y")) + [
        ("l1", "catrid", "b h i c x o y f"),
        ("l2", "catrid", "b h i c x o y g"),
        ("e", "eqeq12d", "l1 l2"),
        ("ei", "biimpd", "e"),
        ("qed", "syld", "a2 ei"),
    ],
)

TZ = "( F ( <. z , X >. .x. X ) k ) = k"
TY = "( F ( <. X , X >. .x. X ) k ) = k"
TI = f"{co('F', 'X', 'X', 'X', '( .1. ` X )')} = ( .1. ` X )"

catidpre = dict(
    label="catidpre", lean="CategoryTheory.id__of__comp__right__id",
    module=CB,
    text="An endomorphism ` F ` of ` X ` is the identity if composing it "
    "with any morphism into ` X ` gives that morphism back.  Compare ~ "
    "catrid .",
    hyps=[HB, HH, HO, HI, HC, HX,
          ("f", "|- ( ph -> F e. ( X H X ) )")],
    dvlines=DV,
    concl=f"|- ( ph -> ( A. z e. B A. k e. ( z H X ) {TZ} -> "
    "F = ( .1. ` X ) ) )",
    steps=spec("X", lambda o: f"( {o} H X )", TZ, TY, TI,
               pre_objeq("F", "k", "X", "X"), pre_ideq("F", "k", "X", "X")) + [
        ("l1", "catrid", "b h i c x o x f"),
        ("e", "eqeq1d", "l1", f"|- ( ph -> ( {co('F', 'X', 'X', 'X', '( .1. ` X )')} = ( .1. ` X ) <-> "
         "F = ( .1. ` X ) ) )"),
        ("ei", "biimpd", "e"),
        ("qed", "syld", "a2 ei"),
    ],
)

ALL = [cateqpost, catidpost, cateqpre, catidpre]
