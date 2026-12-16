"""Algebra of classes: symmetric difference (Mathlib.Order.SymmDiff,
Mathlib.Data.Set.SymmDiff), differences, singletons and indexed
intersections (Mathlib.Order.BooleanAlgebra.Set, Mathlib.Data.Set.Insert,
Mathlib.Data.Set.Lattice.Indexed)."""
AUTHOR = "opus"
OSD = "Mathlib.Order.SymmDiff"
SSD = "Mathlib.Data.Set.SymmDiff"


def thm(label, lean, text, concl, steps, hyps=(), module=OSD):
    """Packs one theorem."""
    return dict(
        label=label, lean=lean, module=module, text=text, hyps=list(hyps),
        concl=concl, steps=list(steps),
    )


AB = "( A /_\\ B )"
DAB = "( ( A \\ B ) u. ( B \\ A ) )"
UAB = "( A u. B )"
IAB = "( A i^i B )"
D3 = f"( {UAB} \\ {IAB} )"

symdifeq0 = thm(
    "symdifeq0", "symmDiff__eq__empty",
    "The symmetric difference of two classes is empty iff the classes are "
    "equal.  Compare ~ symdifid .",
    f"|- ( {AB} = (/) <-> A = B )",
    [
        ("a", "df-symdif", "", f"|- {AB} = {DAB}"),
        ("b", "eqeq1i", "a", f"|- ( {AB} = (/) <-> {DAB} = (/) )"),
        ("c", "un00", "", "|- ( ( ( A \\ B ) = (/) /\\ ( B \\ A ) = (/) ) "
         f"<-> {DAB} = (/) )"),
        ("d", "bitr4i", "b c"),
        ("e", "ssdif0", "", "|- ( A C_ B <-> ( A \\ B ) = (/) )"),
        ("f", "ssdif0", "", "|- ( B C_ A <-> ( B \\ A ) = (/) )"),
        ("g", "anbi12i", "e f"),
        ("h", "eqss", "", "|- ( A = B <-> ( A C_ B /\\ B C_ A ) )"),
        ("i", "bitri", "h g"),
        ("qed", "bitr4i", "d i"),
    ],
    module=SSD,
)

symdifssun = thm(
    "symdifssun", "symmDiff__subset__union",
    "The symmetric difference of two classes is included in their union.  "
    "Compare ~ difsssymdif .",
    f"|- {AB} C_ {UAB}",
    [
        ("a", "dfsymdif3", "", f"|- {AB} = {D3}"),
        ("b", "difss", "", f"|- {D3} C_ {UAB}"),
        ("qed", "eqsstri", "a b"),
    ],
    module=SSD,
)

insymdifdi = thm(
    "insymdifdi", "inter__symmDiff__distrib__left",
    "Distributive law for intersection over symmetric difference.  Compare "
    "~ indi and ~ indifdi .",
    "|- ( A i^i ( B /_\\ C ) ) = ( ( A i^i B ) /_\\ ( A i^i C ) )",
    [
        ("a", "df-symdif", "", "|- ( B /_\\ C ) = "
         "( ( B \\ C ) u. ( C \\ B ) )"),
        ("b", "ineq2i", "a", "|- ( A i^i ( B /_\\ C ) ) = "
         "( A i^i ( ( B \\ C ) u. ( C \\ B ) ) )"),
        ("c", "indi", "", "|- ( A i^i ( ( B \\ C ) u. ( C \\ B ) ) ) = "
         "( ( A i^i ( B \\ C ) ) u. ( A i^i ( C \\ B ) ) )"),
        ("d", "indifdi", "", "|- ( A i^i ( B \\ C ) ) = "
         "( ( A i^i B ) \\ ( A i^i C ) )"),
        ("e", "indifdi", "", "|- ( A i^i ( C \\ B ) ) = "
         "( ( A i^i C ) \\ ( A i^i B ) )"),
        ("f", "uneq12i", "d e"),
        ("g", "3eqtri", "b c f"),
        ("h", "df-symdif", "", "|- ( ( A i^i B ) /_\\ ( A i^i C ) ) = "
         "( ( ( A i^i B ) \\ ( A i^i C ) ) u. "
         "( ( A i^i C ) \\ ( A i^i B ) ) )"),
        ("qed", "eqtr4i", "g h"),
    ],
    module=SSD,
)

symdifasscan = thm(
    "symdifasscan", "symmDiff__symmDiff__cancel__right",
    "Taking the symmetric difference with the same class twice gives the "
    "original class back.  Compare ~ symdifass and ~ symdifid .",
    f"|- ( {AB} /_\\ B ) = A",
    [
        ("a", "symdifass", "", f"|- ( {AB} /_\\ B ) = "
         "( A /_\\ ( B /_\\ B ) )"),
        ("b", "symdifid", "", "|- ( B /_\\ B ) = (/)"),
        ("c", "symdifeq2", "", "|- ( ( B /_\\ B ) = (/) -> "
         "( A /_\\ ( B /_\\ B ) ) = ( A /_\\ (/) ) )"),
        ("d", "ax-mp", "b c"),
        ("e", "symdif0", "", "|- ( A /_\\ (/) ) = A"),
        ("qed", "3eqtri", "a d e"),
    ],
)


symdifrcan = thm(
    "symdifrcan", "symmDiff__left__inj",
    "Cancellation law for symmetric difference.  Compare ~ symdifasscan .",
    "|- ( ( A /_\\ C ) = ( B /_\\ C ) <-> A = B )",
    [
        ("a", "symdifeq1", "", "|- ( ( A /_\\ C ) = ( B /_\\ C ) -> "
         "( ( A /_\\ C ) /_\\ C ) = ( ( B /_\\ C ) /_\\ C ) )"),
        ("b", "symdifasscan", "", "|- ( ( A /_\\ C ) /_\\ C ) = A"),
        ("c", "symdifasscan", "", "|- ( ( B /_\\ C ) /_\\ C ) = B"),
        ("d", "3eqtr3g", "a b c"),
        ("e", "symdifeq1", "", "|- ( A = B -> "
         "( A /_\\ C ) = ( B /_\\ C ) )"),
        ("qed", "impbii", "d e"),
    ],
)


sssymdif = thm(
    "sssymdif", "symmDiff__of__le",
    "The symmetric difference of a class and a superclass is their "
    "difference.  Compare ~ symdifv .",
    f"|- ( A C_ B -> {AB} = ( B \\ A ) )",
    [
        ("a", "df-symdif", "", f"|- {AB} = {DAB}"),
        ("b", "ssdif0", "", "|- ( A C_ B <-> ( A \\ B ) = (/) )"),
        ("c", "biimpi", "b"),
        ("d", "uneq1d", "c", f"|- ( A C_ B -> {DAB} = "
         "( (/) u. ( B \\ A ) ) )"),
        ("e", "0un", "", "|- ( (/) u. ( B \\ A ) ) = ( B \\ A )"),
        ("f", "eqtrdi", "d e"),
        ("qed", "eqtrid", "a f"),
    ],
)

symdifequn = thm(
    "symdifequn", "symmDiff__eq__sup",
    "The symmetric difference of two classes equals their union iff they "
    "are disjoint.  Compare ~ dfsymdif3 .",
    f"|- ( {AB} = {UAB} <-> {IAB} = (/) )",
    [
        ("a", "dfsymdif3", "", f"|- {AB} = {D3}"),
        ("b", "eqeq1i", "a", f"|- ( {AB} = {UAB} <-> {D3} = {UAB} )"),
        ("c", "disj3", "", f"|- ( ( {UAB} i^i {IAB} ) = (/) <-> "
         f"{UAB} = {D3} )"),
        ("d", "eqcom", "", f"|- ( {UAB} = {D3} <-> {D3} = {UAB} )"),
        ("e", "bitri", "c d"),
        ("f", "bitr4i", "b e"),
        ("g", "inss1", "", f"|- {IAB} C_ A"),
        ("h", "ssun1", "", f"|- A C_ {UAB}"),
        ("i", "sstri", "g h"),
        ("j", "sseqin2", "", f"|- ( {IAB} C_ {UAB} <-> "
         f"( {UAB} i^i {IAB} ) = {IAB} )"),
        ("k", "mpbi", "i j"),
        ("l", "eqeq1i", "k", f"|- ( ( {UAB} i^i {IAB} ) = (/) <-> "
         f"{IAB} = (/) )"),
        ("qed", "bitri", "f l"),
    ],
)

ABBC = "( ( A /_\\ B ) /_\\ ( B /_\\ C ) )"
symdiftri = thm(
    "symdiftri", "symmDiff__triangle",
    "Triangle inequality for symmetric difference.  Compare "
    "~ symdifssun .",
    "|- ( A /_\\ C ) C_ ( ( A /_\\ B ) u. ( B /_\\ C ) )",
    [
        ("a", "symdifass", "", f"|- ( ( {AB} /_\\ B ) /_\\ C ) = {ABBC}"),
        ("b", "symdifasscan", "", f"|- ( {AB} /_\\ B ) = A"),
        ("c", "symdifeq1", "", f"|- ( ( {AB} /_\\ B ) = A -> "
         f"( ( {AB} /_\\ B ) /_\\ C ) = ( A /_\\ C ) )"),
        ("d", "ax-mp", "b c"),
        ("e", "eqtr3i", "a d"),
        ("f", "symdifssun", "", f"|- {ABBC} C_ "
         "( ( A /_\\ B ) u. ( B /_\\ C ) )"),
        ("qed", "eqsstrri", "e f"),
    ],
)


symdifunin = thm(
    "symdifunin", "symmDiff__sup__inf",
    "The union of the symmetric difference and the intersection of two "
    "classes is their union.  Compare ~ dfsymdif3 .",
    f"|- ( {AB} u. {IAB} ) = {UAB}",
    [
        ("a", "dfsymdif3", "", f"|- {AB} = {D3}"),
        ("b", "uneq1i", "a", f"|- ( {AB} u. {IAB} ) = ( {D3} u. {IAB} )"),
        ("c", "undif1", "", f"|- ( {D3} u. {IAB} ) = ( {UAB} u. {IAB} )"),
        ("g", "inss1", "", f"|- {IAB} C_ A"),
        ("h", "ssun1", "", f"|- A C_ {UAB}"),
        ("i", "sstri", "g h"),
        ("j", "ssequn2", "", f"|- ( {IAB} C_ {UAB} <-> "
         f"( {UAB} u. {IAB} ) = {UAB} )"),
        ("k", "mpbi", "i j"),
        ("qed", "3eqtri", "b c k"),
    ],
)

symdifindisj = thm(
    "symdifindisj", "disjoint__symmDiff__inf",
    "The symmetric difference and the intersection of two classes are "
    "disjoint.  Compare ~ dfsymdif3 .",
    f"|- ( {AB} i^i {IAB} ) = (/)",
    [
        ("a", "dfsymdif3", "", f"|- {AB} = {D3}"),
        ("b", "ineq1i", "a", f"|- ( {AB} i^i {IAB} ) = ( {D3} i^i {IAB} )"),
        ("c", "disjdifr", "", f"|- ( {D3} i^i {IAB} ) = (/)"),
        ("qed", "eqtri", "b c"),
    ],
)


symdifdif = thm(
    "symdifdif", "symmDiff__sdiff__left",
    "Removing a class from its symmetric difference with another class.  "
    "Compare ~ difsssymdif .",
    f"|- ( {AB} \\ A ) = ( B \\ A )",
    [
        ("a", "df-symdif", "", f"|- {AB} = {DAB}"),
        ("b", "difeq1i", "a", f"|- ( {AB} \\ A ) = ( {DAB} \\ A )"),
        ("c", "difundir", "", f"|- ( {DAB} \\ A ) = "
         "( ( ( A \\ B ) \\ A ) u. ( ( B \\ A ) \\ A ) )"),
        ("d", "difss", "", "|- ( A \\ B ) C_ A"),
        ("e", "ssdif0", "", "|- ( ( A \\ B ) C_ A <-> "
         "( ( A \\ B ) \\ A ) = (/) )"),
        ("f", "mpbi", "d e"),
        ("g", "difabs", "", "|- ( ( B \\ A ) \\ A ) = ( B \\ A )"),
        ("h", "uneq12i", "f g"),
        ("i", "3eqtri", "b c h"),
        ("j", "0un", "", "|- ( (/) u. ( B \\ A ) ) = ( B \\ A )"),
        ("qed", "eqtri", "i j"),
    ],
)

difsymdif = thm(
    "difsymdif", "sdiff__symmDiff__left",
    "Removing a symmetric difference from one of its classes leaves the "
    "intersection.  Compare ~ dfin4 .",
    f"|- ( A \\ {AB} ) = {IAB}",
    [
        ("a", "dfsymdif3", "", f"|- {AB} = {D3}"),
        ("b", "difeq2i", "a", f"|- ( A \\ {AB} ) = ( A \\ {D3} )"),
        ("c", "difdif2", "", f"|- ( A \\ {D3} ) = "
         f"( ( A \\ {UAB} ) u. ( A i^i {IAB} ) )"),
        ("d", "ssun1", "", f"|- A C_ {UAB}"),
        ("e", "ssdif0", "", f"|- ( A C_ {UAB} <-> ( A \\ {UAB} ) = (/) )"),
        ("f", "mpbi", "d e"),
        ("g1", "inss1", "", f"|- {IAB} C_ A"),
        ("g2", "sseqin2", "", f"|- ( {IAB} C_ A <-> "
         f"( A i^i {IAB} ) = {IAB} )"),
        ("g", "mpbi", "g1 g2"),
        ("h", "uneq12i", "f g"),
        ("i", "3eqtri", "b c h"),
        ("j", "0un", "", f"|- ( (/) u. {IAB} ) = {IAB}"),
        ("qed", "eqtri", "i j"),
    ],
)


symdifss = thm(
    "symdifss", "symmDiff__le__iff",
    "A symmetric difference is included in ` C ` iff each class is "
    "included in the union of the other with ` C ` .  Compare "
    "~ difsymssdifssd .",
    f"|- ( {AB} C_ C <-> ( A C_ ( B u. C ) /\\ B C_ ( A u. C ) ) )",
    [
        ("a", "df-symdif", "", f"|- {AB} = {DAB}"),
        ("b", "sseq1i", "a", f"|- ( {AB} C_ C <-> {DAB} C_ C )"),
        ("c", "unss", "", "|- ( ( ( A \\ B ) C_ C /\\ ( B \\ A ) C_ C ) "
         f"<-> {DAB} C_ C )"),
        ("d", "bitr4i", "b c"),
        ("e", "ssundif", "", "|- ( A C_ ( B u. C ) <-> "
         "( A \\ B ) C_ C )"),
        ("f", "ssundif", "", "|- ( B C_ ( A u. C ) <-> "
         "( B \\ A ) C_ C )"),
        ("g", "anbi12i", "e f"),
        ("qed", "bitr4i", "d g"),
    ],
)



BAS = "Mathlib.Order.BooleanAlgebra.Set"
INS = "Mathlib.Data.Set.Insert"

ssdifb = thm(
    "ssdifb", "subset__sdiff",
    "A class is included in a difference iff it is included in the first "
    "class and disjoint from the second.  Compare ~ ssdifsn and ~ reldisj .",
    "|- ( A C_ ( B \\ C ) <-> ( A C_ B /\\ ( A i^i C ) = (/) ) )",
    [
        ("a", "difss", "", "|- ( B \\ C ) C_ B"),
        ("b", "sstr2", "", "|- ( A C_ ( B \\ C ) -> "
         "( ( B \\ C ) C_ B -> A C_ B ) )"),
        ("c", "mpi", "a b"),
        ("d", "ssdifin0", "", "|- ( A C_ ( B \\ C ) -> "
         "( A i^i C ) = (/) )"),
        ("e", "jca", "c d"),
        ("f", "reldisj", "", "|- ( A C_ B -> ( ( A i^i C ) = (/) <-> "
         "A C_ ( B \\ C ) ) )"),
        ("g", "biimpa", "f"),
        ("qed", "impbii", "e g"),
    ],
    module=BAS,
)

ssdifun = thm(
    "ssdifun", "subset__sdiff__union",
    "A class is included in the union of its difference with any class "
    "and that class.  Compare ~ undif1 .",
    "|- A C_ ( ( A \\ B ) u. B )",
    [
        ("a", "ssun1", "", f"|- A C_ {UAB}"),
        ("b", "undif1", "", f"|- ( ( A \\ B ) u. B ) = {UAB}"),
        ("qed", "sseqtrri", "a b"),
    ],
    module=BAS,
)

difunsn = thm(
    "difunsn", "insert__sdiff__of__mem",
    "Removing a class from the union of a singleton and another class, "
    "when the singleton's element belongs to the removed class.  Compare "
    "~ difun2 .",
    "|- ( B e. C -> ( ( { B } u. A ) \\ C ) = ( A \\ C ) )",
    [
        ("a", "difundir", "", "|- ( ( { B } u. A ) \\ C ) = "
         "( ( { B } \\ C ) u. ( A \\ C ) )"),
        ("b", "snssi", "", "|- ( B e. C -> { B } C_ C )"),
        ("c", "ssdif0", "", "|- ( { B } C_ C <-> ( { B } \\ C ) = (/) )"),
        ("e", "sylib", "b c"),
        ("f", "uneq1d", "e", "|- ( B e. C -> ( ( { B } \\ C ) u. "
         "( A \\ C ) ) = ( (/) u. ( A \\ C ) ) )"),
        ("g", "0un", "", "|- ( (/) u. ( A \\ C ) ) = ( A \\ C )"),
        ("h", "eqtrdi", "f g"),
        ("qed", "eqtrid", "a h"),
    ],
    module=BAS,
)

snunssg = thm(
    "snunssg", "insert__subset__iff",
    "The union of a singleton and a class is included in ` C ` iff the "
    "element belongs to ` C ` and the class is included in ` C ` .  "
    "Compare ~ unss and ~ snssg .",
    "|- ( B e. V -> ( ( { B } u. A ) C_ C <-> ( B e. C /\\ A C_ C ) ) )",
    [
        ("a", "snssg", "", "|- ( B e. V -> ( B e. C <-> { B } C_ C ) )"),
        ("b", "anbi1d", "a", "|- ( B e. V -> ( ( B e. C /\\ A C_ C ) <-> "
         "( { B } C_ C /\\ A C_ C ) ) )"),
        ("c", "unss", "", "|- ( ( { B } C_ C /\\ A C_ C ) <-> "
         "( { B } u. A ) C_ C )"),
        ("d", "bitrdi", "b c"),
        ("qed", "bicomd", "d"),
    ],
    module=INS,
)

pssunsn = thm(
    "pssunsn", "ssubset__insert",
    "Adding a set that is not an element of a class gives a proper "
    "superclass.  Compare ~ nsspssun .",
    "|- ( ( B e. V /\\ -. B e. A ) -> A C. ( { B } u. A ) )",
    [
        ("a", "snssg", "", "|- ( B e. V -> ( B e. A <-> { B } C_ A ) )"),
        ("b", "notbid", "a"),
        ("c", "nsspssun", "", "|- ( -. { B } C_ A <-> "
         "A C. ( { B } u. A ) )"),
        ("d", "bitrdi", "b c"),
        ("qed", "biimpa", "d"),
    ],
    module=INS,
)

IIN = "|^|_ x e. A"
iinin = thm(
    "iinin", "iInter__inter__distrib",
    "Indexed intersection of an intersection.  Compare ~ iunun .",
    f"|- {IIN} ( B i^i C ) = ( {IIN} B i^i {IIN} C )",
    [
        ("a", "eliin", "", f"|- ( y e. _V -> ( y e. {IIN} ( B i^i C ) <-> "
         "A. x e. A y e. ( B i^i C ) ) )"),
        ("b", "elv", "a"),
        ("c", "elin", "", "|- ( y e. ( B i^i C ) <-> "
         "( y e. B /\\ y e. C ) )"),
        ("d", "ralbii", "c", "|- ( A. x e. A y e. ( B i^i C ) <-> "
         "A. x e. A ( y e. B /\\ y e. C ) )"),
        ("e", "r19.26", "", "|- ( A. x e. A ( y e. B /\\ y e. C ) <-> "
         "( A. x e. A y e. B /\\ A. x e. A y e. C ) )"),
        ("f", "3bitri", "b d e"),
        ("g1", "eliin", "", f"|- ( y e. _V -> ( y e. {IIN} B <-> "
         "A. x e. A y e. B ) )"),
        ("g", "elv", "g1"),
        ("h1", "eliin", "", f"|- ( y e. _V -> ( y e. {IIN} C <-> "
         "A. x e. A y e. C ) )"),
        ("h", "elv", "h1"),
        ("i", "anbi12i", "g h"),
        ("j", "bitr4i", "f i"),
        ("k", "elin", "", f"|- ( y e. ( {IIN} B i^i {IIN} C ) <-> "
         f"( y e. {IIN} B /\\ y e. {IIN} C ) )"),
        ("l", "bitr4i", "j k"),
        ("qed", "eqriv", "l"),
    ],
    module="Mathlib.Data.Set.Lattice.Indexed",
)
iinin["dvlines"] = ["$d x y $.", "$d y A $.", "$d y B $.", "$d y C $."]


ALL = [
    symdifeq0, symdifssun, insymdifdi, symdifasscan, symdifrcan, sssymdif,
    symdifequn, symdiftri, symdifunin, symdifindisj, symdifdif, difsymdif,
    symdifss, iinin, ssdifb, ssdifun, difunsn, snunssg, pssunsn,
]
