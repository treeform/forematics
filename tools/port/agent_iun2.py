"""Indexed unions and intersections, unions of families: monotonicity,
commutation, unions of index sets, images, products and disjointness
(Mathlib.Data.Set.Lattice.Indexed, Lattice.Bounded, Lattice.Image,
Lattice.Disjoint)."""
AUTHOR = "opus"
IND = "Mathlib.Data.Set.Lattice.Indexed"
BND = "Mathlib.Data.Set.Lattice.Bounded"
IMG = "Mathlib.Data.Set.Lattice.Image"
DSJ = "Mathlib.Data.Set.Lattice.Disjoint"


def thm(label, lean, module, text, concl, steps, hyps=(), dv=()):
    """Packs one theorem."""
    d = dict(
        label=label, lean=lean, module=module, text=text, hyps=list(hyps),
        concl=concl, steps=list(steps),
    )
    if dv:
        d["dvlines"] = list(dv)
    return d


IB = "|^|_ x e. A B"
IC = "|^|_ x e. A C"

ss2iin = thm(
    "ss2iin", "iInter__mono", IND,
    "Subclass theorem for indexed intersection.  Compare ~ ss2iun and "
    "~ iinss1 .",
    f"|- ( A. x e. A B C_ C -> {IB} C_ {IC} )",
    [
        ("n", "nfii1", "", f"|- F/_ x {IB}"),
        ("s", "ssiinf", "n", f"|- ( {IB} C_ {IC} <-> "
         f"A. x e. A {IB} C_ C )"),
        ("a", "iinss2", "", f"|- ( x e. A -> {IB} C_ B )"),
        ("b", "sstr2", "", f"|- ( {IB} C_ B -> ( B C_ C -> {IB} C_ C ) )"),
        ("c", "syl", "a b"),
        ("d", "ralimia", "c", f"|- ( A. x e. A B C_ C -> "
         f"A. x e. A {IB} C_ C )"),
        ("qed", "sylibr", "d s"),
    ],
)

IYC = "|^|_ y e. B C"
IXC = "|^|_ x e. A C"
L2 = f"|^|_ x e. A {IYC}"
R2 = f"|^|_ y e. B {IXC}"
iincom = thm(
    "iincom", "iInter__comm", IND,
    "Commutation of indexed intersections.  Compare ~ iuncom .",
    f"|- {L2} = {R2}",
    [
        ("a1", "eliin", "", f"|- ( z e. _V -> ( z e. {L2} <-> "
         f"A. x e. A z e. {IYC} ) )"),
        ("a", "elv", "a1"),
        ("b1", "eliin", "", f"|- ( z e. _V -> ( z e. {IYC} <-> "
         "A. y e. B z e. C ) )"),
        ("b", "elv", "b1"),
        ("c", "ralbii", "b", f"|- ( A. x e. A z e. {IYC} <-> "
         "A. x e. A A. y e. B z e. C )"),
        ("d", "bitri", "a c"),
        ("e", "ralcom", "", "|- ( A. x e. A A. y e. B z e. C <-> "
         "A. y e. B A. x e. A z e. C )"),
        ("f", "bitri", "d e"),
        ("g1", "eliin", "", f"|- ( z e. _V -> ( z e. {R2} <-> "
         f"A. y e. B z e. {IXC} ) )"),
        ("g", "elv", "g1"),
        ("h1", "eliin", "", f"|- ( z e. _V -> ( z e. {IXC} <-> "
         "A. x e. A z e. C ) )"),
        ("h", "elv", "h1"),
        ("i", "ralbii", "h", f"|- ( A. y e. B z e. {IXC} <-> "
         "A. y e. B A. x e. A z e. C )"),
        ("j", "bitri", "g i"),
        ("k", "bitr4i", "f j"),
        ("qed", "eqriv", "k"),
    ],
    dv=["$d x y z $.", "$d y z A $.", "$d x z B $.", "$d z C $."],
)

IU = "|^|_ x e. ( A u. B ) C"
IA = "|^|_ x e. A C"
IBC = "|^|_ x e. B C"
iinxun = thm(
    "iinxun", "biInter__union", BND,
    "Separate a union in the index of an indexed intersection.  Compare "
    "~ iunxun .",
    f"|- {IU} = ( {IA} i^i {IBC} )",
    [
        ("a1", "eliin", "", f"|- ( y e. _V -> ( y e. {IU} <-> "
         "A. x e. ( A u. B ) y e. C ) )"),
        ("a", "elv", "a1"),
        ("b", "ralunb", "", "|- ( A. x e. ( A u. B ) y e. C <-> "
         "( A. x e. A y e. C /\\ A. x e. B y e. C ) )"),
        ("c", "bitri", "a b"),
        ("d", "elin", "", f"|- ( y e. ( {IA} i^i {IBC} ) <-> "
         f"( y e. {IA} /\\ y e. {IBC} ) )"),
        ("e1", "eliin", "", f"|- ( y e. _V -> ( y e. {IA} <-> "
         "A. x e. A y e. C ) )"),
        ("e", "elv", "e1"),
        ("f1", "eliin", "", f"|- ( y e. _V -> ( y e. {IBC} <-> "
         "A. x e. B y e. C ) )"),
        ("f", "elv", "f1"),
        ("g", "anbi12i", "e f"),
        ("h", "bitri", "d g"),
        ("i", "bitr4i", "c h"),
        ("qed", "eqriv", "i"),
    ],
    dv=["$d x y $.", "$d y A $.", "$d y B $.", "$d y C $."],
)

IAX = "|^|_ x e. ( A u. { X } ) B"
iinxunsn = thm(
    "iinxunsn", "biInter__insert", BND,
    "Append an element to the index of an indexed intersection.  Compare "
    "~ iinxun and ~ iinxsng .",
    f"|- ( X e. V -> {IAX} = ( {IB} i^i C ) )",
    [
        ("a", "iinxun", "", f"|- {IAX} = ( {IB} i^i "
         "|^|_ x e. { X } B )"),
        ("b", "iinxsng", "1", "|- ( X e. V -> |^|_ x e. { X } B = C )"),
        ("c", "ineq2d", "b", f"|- ( X e. V -> ( {IB} i^i "
         f"|^|_ x e. {{ X }} B ) = ( {IB} i^i C ) )"),
        ("qed", "eqtrid", "a c"),
    ],
    hyps=[("1", "|- ( x = X -> B = C )")],
    dv=["$d x C $.", "$d x X $."],
)

iinun1 = thm(
    "iinun1", "iInter__union", IND,
    "Commutation of a union with an indexed intersection.  Compare "
    "~ iinun2 and ~ iunin1 .",
    f"|- |^|_ x e. A ( C u. B ) = ( {IC} u. B )",
    [
        ("a", "uncom", "", "|- ( C u. B ) = ( B u. C )"),
        ("b", "a1i", "a", "|- ( x e. A -> ( C u. B ) = ( B u. C ) )"),
        ("c", "iineq2i", "b"),
        ("d", "iinun2", "", f"|- |^|_ x e. A ( B u. C ) = ( B u. {IC} )"),
        ("e", "uncom", "", f"|- ( B u. {IC} ) = ( {IC} u. B )"),
        ("f", "eqtri", "d e"),
        ("qed", "eqtri", "c f"),
    ],
    dv=["$d x B $."],
)

UB = "U_ x e. A B"
UC = "U_ x e. A C"
N0 = "A =/= (/)"
iunun2 = thm(
    "iunun2", "union__iUnion", IND,
    "Commutation of a union with an indexed union over a nonempty index "
    "class.  Compare ~ iunun and ~ iinun2 .",
    f"|- ( {N0} -> U_ x e. A ( B u. C ) = ( B u. {UC} ) )",
    [
        ("a", "iunun", "", f"|- U_ x e. A ( B u. C ) = ( {UB} u. {UC} )"),
        ("b", "iunconst", "", f"|- ( {N0} -> {UB} = B )"),
        ("c", "uneq1d", "b", f"|- ( {N0} -> ( {UB} u. {UC} ) = "
         f"( B u. {UC} ) )"),
        ("qed", "eqtrid", "a c"),
    ],
    dv=["$d x A $.", "$d x B $."],
)

iunun1 = thm(
    "iunun1", "iUnion__union", IND,
    "Commutation of a union with an indexed union over a nonempty index "
    "class.  Compare ~ iunun2 and ~ iunin1 .",
    f"|- ( {N0} -> U_ x e. A ( C u. B ) = ( {UC} u. B ) )",
    [
        ("a", "iunun", "", f"|- U_ x e. A ( C u. B ) = ( {UC} u. {UB} )"),
        ("b", "iunconst", "", f"|- ( {N0} -> {UB} = B )"),
        ("c", "uneq2d", "b", f"|- ( {N0} -> ( {UC} u. {UB} ) = "
         f"( {UC} u. B ) )"),
        ("qed", "eqtrid", "a c"),
    ],
    dv=["$d x A $.", "$d x B $."],
)

uniunsn = thm(
    "uniunsn", "sUnion__insert", BND,
    "The union of a class with an element added.  Compare ~ intunsn .",
    "|- U. ( A u. { B } ) = ( U. A u. B )",
    [
        ("a", "uniun", "", "|- U. ( A u. { B } ) = ( U. A u. U. { B } )"),
        ("b", "unisn", "1", "|- U. { B } = B"),
        ("c", "uneq2i", "b", "|- ( U. A u. U. { B } ) = ( U. A u. B )"),
        ("qed", "eqtri", "a c"),
    ],
    hyps=[("1", "|- B e. _V")],
)

IXB = "|^|_ x e. B C"
imaiinss = thm(
    "imaiinss", "image__iInter__subset", IMG,
    "The image of an indexed intersection is included in the intersection "
    "of the images.  Compare ~ imaiun .",
    f"|- ( A \" {IXB} ) C_ |^|_ x e. B ( A \" C )",
    [
        ("n1", "nfcv", "", "|- F/_ x A"),
        ("n2", "nfii1", "", f"|- F/_ x {IXB}"),
        ("n", "nfima", "n1 n2"),
        ("s", "ssiinf", "n", f"|- ( ( A \" {IXB} ) C_ "
         f"|^|_ x e. B ( A \" C ) <-> "
         f"A. x e. B ( A \" {IXB} ) C_ ( A \" C ) )"),
        ("a", "iinss2", "", f"|- ( x e. B -> {IXB} C_ C )"),
        ("b", "imass2", "", f"|- ( {IXB} C_ C -> "
         f"( A \" {IXB} ) C_ ( A \" C ) )"),
        ("c", "syl", "a b"),
        ("d", "rgen", "c"),
        ("qed", "mpbir", "d s"),
    ],
    dv=["$d x A $."],
)

imaintss = thm(
    "imaintss", "image__sInter__subset", IMG,
    "The image of an intersection is included in the intersection of the "
    "images.  Compare ~ imauni .",
    "|- ( A \" |^| B ) C_ |^|_ x e. B ( A \" x )",
    [
        ("s", "ssiin", "", "|- ( ( A \" |^| B ) C_ |^|_ x e. B ( A \" x ) "
         "<-> A. x e. B ( A \" |^| B ) C_ ( A \" x ) )"),
        ("a", "intss1", "", "|- ( x e. B -> |^| B C_ x )"),
        ("b", "imass2", "", "|- ( |^| B C_ x -> "
         "( A \" |^| B ) C_ ( A \" x ) )"),
        ("c", "syl", "a b"),
        ("d", "rgen", "c"),
        ("qed", "mpbir", "d s"),
    ],
    dv=["$d x A $.", "$d x B $."],
)

UBC = "U_ x e. A ( B i^i C )"
iunin1eq0 = thm(
    "iunin1eq0", "disjoint__iUnion__left", DSJ,
    "An indexed union is disjoint from a class iff each member of the "
    "family is.  Compare ~ iunin1 and ~ iunss .",
    f"|- ( ( {UB} i^i C ) = (/) <-> A. x e. A ( B i^i C ) = (/) )",
    [
        ("a", "iunin1", "", f"|- {UBC} = ( {UB} i^i C )"),
        ("b", "eqeq1i", "a", f"|- ( {UBC} = (/) <-> "
         f"( {UB} i^i C ) = (/) )"),
        ("c", "ss0b", "", f"|- ( {UBC} C_ (/) <-> {UBC} = (/) )"),
        ("d", "iunss", "", f"|- ( {UBC} C_ (/) <-> "
         "A. x e. A ( B i^i C ) C_ (/) )"),
        ("e", "ss0b", "", "|- ( ( B i^i C ) C_ (/) <-> "
         "( B i^i C ) = (/) )"),
        ("f", "ralbii", "e", "|- ( A. x e. A ( B i^i C ) C_ (/) <-> "
         "A. x e. A ( B i^i C ) = (/) )"),
        ("g", "bitri", "d f"),
        ("h", "bitr3i", "c g"),
        ("qed", "bitr3i", "b h"),
    ],
    dv=["$d x C $."],
)

UCB = "U_ x e. A ( C i^i B )"
iunin2eq0 = thm(
    "iunin2eq0", "disjoint__iUnion__right", DSJ,
    "A class is disjoint from an indexed union iff it is disjoint from "
    "each member of the family.  Compare ~ iunin1eq0 .",
    f"|- ( ( C i^i {UB} ) = (/) <-> A. x e. A ( C i^i B ) = (/) )",
    [
        ("a", "iunin2", "", f"|- {UCB} = ( C i^i {UB} )"),
        ("b", "eqeq1i", "a", f"|- ( {UCB} = (/) <-> "
         f"( C i^i {UB} ) = (/) )"),
        ("c", "ss0b", "", f"|- ( {UCB} C_ (/) <-> {UCB} = (/) )"),
        ("d", "iunss", "", f"|- ( {UCB} C_ (/) <-> "
         "A. x e. A ( C i^i B ) C_ (/) )"),
        ("e", "ss0b", "", "|- ( ( C i^i B ) C_ (/) <-> "
         "( C i^i B ) = (/) )"),
        ("f", "ralbii", "e", "|- ( A. x e. A ( C i^i B ) C_ (/) <-> "
         "A. x e. A ( C i^i B ) = (/) )"),
        ("g", "bitri", "d f"),
        ("h", "bitr3i", "c g"),
        ("qed", "bitr3i", "b h"),
    ],
    dv=["$d x C $."],
)

UX = "U_ x e. A x"
uniin1eq0 = thm(
    "uniin1eq0", "disjoint__sUnion__left", DSJ,
    "The union of a class is disjoint from a class iff each of its "
    "elements is.  Compare ~ iunin1eq0 and ~ uni0c .",
    "|- ( ( U. A i^i B ) = (/) <-> A. x e. A ( x i^i B ) = (/) )",
    [
        ("a", "uniiun", "", f"|- U. A = {UX}"),
        ("b", "ineq1i", "a", f"|- ( U. A i^i B ) = ( {UX} i^i B )"),
        ("c", "eqeq1i", "b", f"|- ( ( U. A i^i B ) = (/) <-> "
         f"( {UX} i^i B ) = (/) )"),
        ("d", "iunin1eq0", "", f"|- ( ( {UX} i^i B ) = (/) <-> "
         "A. x e. A ( x i^i B ) = (/) )"),
        ("qed", "bitri", "c d"),
    ],
    dv=["$d x A $.", "$d x B $."],
)

uniin2eq0 = thm(
    "uniin2eq0", "disjoint__sUnion__right", DSJ,
    "A class is disjoint from the union of a class iff it is disjoint from "
    "each of its elements.  Compare ~ uniin1eq0 .",
    "|- ( ( B i^i U. A ) = (/) <-> A. x e. A ( B i^i x ) = (/) )",
    [
        ("a", "uniiun", "", f"|- U. A = {UX}"),
        ("b", "ineq2i", "a", f"|- ( B i^i U. A ) = ( B i^i {UX} )"),
        ("c", "eqeq1i", "b", f"|- ( ( B i^i U. A ) = (/) <-> "
         f"( B i^i {UX} ) = (/) )"),
        ("d", "iunin2eq0", "", f"|- ( ( B i^i {UX} ) = (/) <-> "
         "A. x e. A ( B i^i x ) = (/) )"),
        ("qed", "bitri", "c d"),
    ],
    dv=["$d x A $.", "$d x B $."],
)

iineqv = thm(
    "iineqv", "iInter__eq__univ", IND,
    "An indexed intersection is the universal class iff each member of "
    "the family is.  Compare ~ ssiin and ~ vss .",
    f"|- ( {IB} = _V <-> A. x e. A B = _V )",
    [
        ("a", "vss", "", f"|- ( _V C_ {IB} <-> {IB} = _V )"),
        ("b", "ssiin", "", f"|- ( _V C_ {IB} <-> A. x e. A _V C_ B )"),
        ("c", "vss", "", "|- ( _V C_ B <-> B = _V )"),
        ("d", "ralbii", "c", "|- ( A. x e. A _V C_ B <-> "
         "A. x e. A B = _V )"),
        ("e", "bitri", "b d"),
        ("qed", "bitr3i", "a e"),
    ],
)

iinv = thm(
    "iinv", "iInter__univ", IND,
    "The indexed intersection of the universal class is the universal "
    "class.  Compare ~ iineqv and ~ 0iin .",
    "|- |^|_ x e. A _V = _V",
    [
        ("a", "iineqv", "", "|- ( |^|_ x e. A _V = _V <-> "
         "A. x e. A _V = _V )"),
        ("b", "eqid", "", "|- _V = _V"),
        ("c", "a1i", "b", "|- ( x e. A -> _V = _V )"),
        ("d", "rgen", "c"),
        ("qed", "mpbir", "d a"),
    ],
)

iuninss = thm(
    "iuninss", "iUnion__inter__subset", IND,
    "The indexed union of intersections is included in the intersection "
    "of the indexed unions.  Compare ~ iuniin and ~ ss2iun .",
    f"|- {UBC} C_ ( {UB} i^i {UC} )",
    [
        ("a", "inss1", "", "|- ( B i^i C ) C_ B"),
        ("b", "a1i", "a", "|- ( x e. A -> ( B i^i C ) C_ B )"),
        ("c", "ss2iun", "", f"|- ( A. x e. A ( B i^i C ) C_ B -> "
         f"{UBC} C_ {UB} )"),
        ("d", "mprg", "c b"),
        ("e", "inss2", "", "|- ( B i^i C ) C_ C"),
        ("f", "a1i", "e", "|- ( x e. A -> ( B i^i C ) C_ C )"),
        ("g", "ss2iun", "", f"|- ( A. x e. A ( B i^i C ) C_ C -> "
         f"{UBC} C_ {UC} )"),
        ("h", "mprg", "g f"),
        ("qed", "ssini", "d h"),
    ],
)

xpunidi = thm(
    "xpunidi", "prod__sUnion", IMG,
    "Distributive law for Cartesian product over the union of a class.  "
    "Compare ~ xpiundi and ~ uniiun .",
    "|- ( C X. U. A ) = U_ x e. A ( C X. x )",
    [
        ("a", "uniiun", "", f"|- U. A = {UX}"),
        ("b", "xpeq2i", "a", f"|- ( C X. U. A ) = ( C X. {UX} )"),
        ("c", "xpiundi", "", f"|- ( C X. {UX} ) = U_ x e. A ( C X. x )"),
        ("qed", "eqtri", "b c"),
    ],
    dv=["$d x A $.", "$d x C $."],
)

xpunidir = thm(
    "xpunidir", "sUnion__prod__const", IMG,
    "Distributive law for Cartesian product over the union of a class.  "
    "Compare ~ xpiundir and ~ xpunidi .",
    "|- ( U. A X. C ) = U_ x e. A ( x X. C )",
    [
        ("a", "uniiun", "", f"|- U. A = {UX}"),
        ("b", "xpeq1i", "a", f"|- ( U. A X. C ) = ( {UX} X. C )"),
        ("c", "xpiundir", "", f"|- ( {UX} X. C ) = U_ x e. A ( x X. C )"),
        ("qed", "eqtri", "b c"),
    ],
    dv=["$d x A $.", "$d x C $."],
)

UAC = "U_ x e. A C"
UBB = "U_ x e. B C"
UD = "U_ x e. ( A \\ B ) C"
DB = "( ( A \\ B ) u. B )"
iundifiunss = thm(
    "iundifiunss", "biUnion__sdiff__biUnion__subset", BND,
    "The difference of two indexed unions of the same family is included "
    "in the indexed union over the difference of the index classes.  "
    "Compare ~ iunxun and ~ iundif1 .",
    f"|- ( {UAC} \\ {UBB} ) C_ {UD}",
    [
        ("a", "ssun1", "", "|- A C_ ( A u. B )"),
        ("b", "undif1", "", f"|- {DB} = ( A u. B )"),
        ("c", "sseqtrri", "a b"),
        ("d0", "iunss1", "", f"|- ( A C_ {DB} -> "
         f"{UAC} C_ U_ x e. {DB} C )"),
        ("d", "ax-mp", "c d0"),
        ("e", "iunxun", "", f"|- U_ x e. {DB} C = ( {UD} u. {UBB} )"),
        ("f", "uncom", "", f"|- ( {UD} u. {UBB} ) = ( {UBB} u. {UD} )"),
        ("g", "eqtri", "e f"),
        ("h", "sseqtri", "d g"),
        ("i", "ssundif", "", f"|- ( {UAC} C_ ( {UBB} u. {UD} ) <-> "
         f"( {UAC} \\ {UBB} ) C_ {UD} )"),
        ("qed", "mpbi", "h i"),
    ],
    dv=["$d x A $.", "$d x B $."],
)

ALL = [
    ss2iin, iincom, iinxun, iinxunsn, iinun1, iunun2, iunun1, uniunsn,
    imaiinss, imaintss, iunin1eq0, iunin2eq0, uniin1eq0, uniin2eq0,
    iineqv, iinv, iuninss, xpunidi, xpunidir, iundifiunss,
]
