"""Algebra of classes: more symmetric difference (Mathlib.Order.SymmDiff,
Mathlib.Data.Set.SymmDiff)."""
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
UAB = "( A u. B )"
IAB = "( A i^i B )"

symdif12 = thm(
    "symdif12", "symmDiff__left__comm",
    "A rearrangement of symmetric differences.  Compare ~ un12 and "
    "~ in12 .",
    "|- ( A /_\\ ( B /_\\ C ) ) = ( B /_\\ ( A /_\\ C ) )",
    [
        ("a", "symdifass", "",
         "|- ( ( A /_\\ B ) /_\\ C ) = ( A /_\\ ( B /_\\ C ) )"),
        ("b", "symdifcom", "", f"|- {AB} = ( B /_\\ A )"),
        ("c", "symdifeq1", "",
         f"|- ( {AB} = ( B /_\\ A ) -> ( {AB} /_\\ C ) = "
         "( ( B /_\\ A ) /_\\ C ) )"),
        ("d", "ax-mp", "b c"),
        ("e", "eqtr3i", "a d"),
        ("f", "symdifass", "",
         "|- ( ( B /_\\ A ) /_\\ C ) = ( B /_\\ ( A /_\\ C ) )"),
        ("qed", "eqtri", "e f"),
    ],
)

symdif32 = thm(
    "symdif32", "symmDiff__right__comm",
    "A rearrangement of symmetric differences.  Compare ~ in32 .",
    "|- ( ( A /_\\ B ) /_\\ C ) = ( ( A /_\\ C ) /_\\ B )",
    [
        ("a", "symdifass", "",
         "|- ( ( A /_\\ B ) /_\\ C ) = ( A /_\\ ( B /_\\ C ) )"),
        ("b", "symdifcom", "", "|- ( B /_\\ C ) = ( C /_\\ B )"),
        ("c", "symdifeq2", "",
         "|- ( ( B /_\\ C ) = ( C /_\\ B ) -> ( A /_\\ ( B /_\\ C ) ) = "
         "( A /_\\ ( C /_\\ B ) ) )"),
        ("d", "ax-mp", "b c"),
        ("e", "eqtri", "a d"),
        ("f", "symdifass", "",
         "|- ( ( A /_\\ C ) /_\\ B ) = ( A /_\\ ( C /_\\ B ) )"),
        ("qed", "eqtr4i", "e f"),
    ],
)

symdif4 = thm(
    "symdif4", "symmDiff__symmDiff__symmDiff__comm",
    "Rearrangement of four symmetric differences.  Compare ~ un4 and "
    "~ in4 .",
    "|- ( ( A /_\\ B ) /_\\ ( C /_\\ D ) ) = "
    "( ( A /_\\ C ) /_\\ ( B /_\\ D ) )",
    [
        ("a", "symdifass", "",
         "|- ( ( A /_\\ B ) /_\\ ( C /_\\ D ) ) = "
         "( A /_\\ ( B /_\\ ( C /_\\ D ) ) )"),
        ("b", "symdif12", "",
         "|- ( B /_\\ ( C /_\\ D ) ) = ( C /_\\ ( B /_\\ D ) )"),
        ("c", "symdifeq2", "",
         "|- ( ( B /_\\ ( C /_\\ D ) ) = ( C /_\\ ( B /_\\ D ) ) -> "
         "( A /_\\ ( B /_\\ ( C /_\\ D ) ) ) = "
         "( A /_\\ ( C /_\\ ( B /_\\ D ) ) ) )"),
        ("d", "ax-mp", "b c"),
        ("e", "eqtri", "a d"),
        ("f", "symdifass", "",
         "|- ( ( A /_\\ C ) /_\\ ( B /_\\ D ) ) = "
         "( A /_\\ ( C /_\\ ( B /_\\ D ) ) )"),
        ("qed", "eqtr4i", "e f"),
    ],
)

symdifeqself = thm(
    "symdifeqself", "symmDiff__eq__left",
    "The symmetric difference of ` A ` and ` B ` is ` A ` iff ` B ` is "
    "empty.  Compare ~ symdif0 and ~ symdifeq0 .",
    f"|- ( {AB} = A <-> B = (/) )",
    [
        ("a", "symdifcom", "", f"|- {AB} = ( B /_\\ A )"),
        ("b", "symdif0", "", "|- ( A /_\\ (/) ) = A"),
        ("c", "symdifcom", "", "|- ( A /_\\ (/) ) = ( (/) /_\\ A )"),
        ("d", "eqtr3i", "b c"),
        ("e", "eqeq12i", "a d"),
        ("f", "symdifrcan", "",
         "|- ( ( B /_\\ A ) = ( (/) /_\\ A ) <-> B = (/) )"),
        ("qed", "bitri", "e f"),
    ],
)

symdifdifun = thm(
    "symdifdifun", "symmDiff__sdiff__eq__sup",
    "The symmetric difference of ` A ` and ` ( B \\ A ) ` is the union.  "
    "Compare ~ undif2 .",
    f"|- ( A /_\\ ( B \\ A ) ) = {UAB}",
    [
        ("a", "disjdif", "", "|- ( A i^i ( B \\ A ) ) = (/)"),
        ("b", "symdifequn", "",
         "|- ( ( A /_\\ ( B \\ A ) ) = ( A u. ( B \\ A ) ) <-> "
         "( A i^i ( B \\ A ) ) = (/) )"),
        ("c", "mpbir", "a b"),
        ("d", "undif2", "", f"|- ( A u. ( B \\ A ) ) = {UAB}"),
        ("qed", "eqtri", "c d"),
    ],
)

symdifsymin = thm(
    "symdifsymin", "symmDiff__symmDiff__inf",
    "The symmetric difference of the symmetric difference and the "
    "intersection is the union.  Compare ~ symdifunin .",
    f"|- ( {AB} /_\\ {IAB} ) = {UAB}",
    [
        ("a", "symdifindisj", "", f"|- ( {AB} i^i {IAB} ) = (/)"),
        ("b", "symdifequn", "",
         f"|- ( ( {AB} /_\\ {IAB} ) = ( {AB} u. {IAB} ) <-> "
         f"( {AB} i^i {IAB} ) = (/) )"),
        ("c", "mpbir", "a b"),
        ("d", "symdifunin", "", f"|- ( {AB} u. {IAB} ) = {UAB}"),
        ("qed", "eqtri", "c d"),
    ],
)

sssymdifin = thm(
    "sssymdifin", "le__symmDiff__iff__left",
    "A class is included in its symmetric difference with ` B ` iff it "
    "is disjoint from ` B ` .  Compare ~ difsymdif .",
    f"|- ( A C_ {AB} <-> {IAB} = (/) )",
    [
        ("a", "ssdif0", "", f"|- ( A C_ {AB} <-> ( A \\ {AB} ) = (/) )"),
        ("b", "difsymdif", "", f"|- ( A \\ {AB} ) = {IAB}"),
        ("c", "eqeq1i", "b", f"|- ( ( A \\ {AB} ) = (/) <-> {IAB} = (/) )"),
        ("qed", "bitri", "a c"),
    ],
)

undifsymdif = thm(
    "undifsymdif", "sup__sdiff__symmDiff",
    "Removing the symmetric difference from the union leaves the "
    "intersection.  Compare ~ dfsymdif3 .",
    f"|- ( {UAB} \\ {AB} ) = {IAB}",
    [
        ("a", "inss1", "", f"|- {IAB} C_ A"),
        ("b", "ssun1", "", f"|- A C_ {UAB}"),
        ("c", "sstri", "a b"),
        ("d", "dfss4", "", f"|- ( {IAB} C_ {UAB} <-> "
         f"( {UAB} \\ ( {UAB} \\ {IAB} ) ) = {IAB} )"),
        ("e", "mpbi", "c d"),
        ("f", "dfsymdif3", "", f"|- {AB} = ( {UAB} \\ {IAB} )"),
        ("g", "difeq2i", "f",
         f"|- ( {UAB} \\ {AB} ) = ( {UAB} \\ ( {UAB} \\ {IAB} ) )"),
        ("qed", "eqtri", "g e"),
    ],
)

sssymdifeq = thm(
    "sssymdifeq", "symmDiff__eq__iff__sdiff__eq",
    "When ` A ` is included in ` C ` , the symmetric difference of ` A ` "
    "and ` B ` is ` C ` iff ` ( C \\ A ) ` is ` B ` .  Compare "
    "~ sssymdif .",
    f"|- ( A C_ C -> ( {AB} = C <-> ( C \\ A ) = B ) )",
    [
        ("a", "symdifcom", "", f"|- ( B /_\\ A ) = {AB}"),
        ("b", "symdifasscan", "", "|- ( ( C /_\\ A ) /_\\ A ) = C"),
        ("c", "eqeq12i", "a b"),
        ("d", "symdifrcan", "",
         "|- ( ( B /_\\ A ) = ( ( C /_\\ A ) /_\\ A ) <-> "
         "B = ( C /_\\ A ) )"),
        ("e", "bitr3i", "c d"),
        ("f", "sssymdif", "", "|- ( A C_ C -> ( A /_\\ C ) = ( C \\ A ) )"),
        ("g", "symdifcom", "", "|- ( C /_\\ A ) = ( A /_\\ C )"),
        ("h", "eqtrid", "g f"),
        ("i", "eqeq2d", "h", "|- ( A C_ C -> ( B = ( C /_\\ A ) <-> "
         "B = ( C \\ A ) ) )"),
        ("j", "eqcom", "", "|- ( B = ( C \\ A ) <-> ( C \\ A ) = B )"),
        ("k", "bitrdi", "i j"),
        ("qed", "bitrid", "e k"),
    ],
)

UNR = "( ( A /_\\ C ) u. ( B /_\\ C ) )"
unsymdifss = thm(
    "unsymdifss", "union__symmDiff__subset",
    "The symmetric difference of a union with ` C ` is included in the "
    "union of the symmetric differences.  Compare ~ symdiftri .",
    f"|- ( ( A u. B ) /_\\ C ) C_ {UNR}",
    [
        ("a", "ssid", "", "|- ( A /_\\ C ) C_ ( A /_\\ C )"),
        ("b", "symdifss", "", "|- ( ( A /_\\ C ) C_ ( A /_\\ C ) <-> "
         "( A C_ ( C u. ( A /_\\ C ) ) /\\ C C_ ( A u. ( A /_\\ C ) ) ) )"),
        ("c", "mpbi", "a b"),
        ("d", "simpli", "c"),
        ("e", "simpri", "c"),
        ("f", "ssid", "", "|- ( B /_\\ C ) C_ ( B /_\\ C )"),
        ("g", "symdifss", "", "|- ( ( B /_\\ C ) C_ ( B /_\\ C ) <-> "
         "( B C_ ( C u. ( B /_\\ C ) ) /\\ C C_ ( B u. ( B /_\\ C ) ) ) )"),
        ("h", "mpbi", "f g"),
        ("i", "simpli", "h"),
        ("j", "unss12", "", "|- ( ( A C_ ( C u. ( A /_\\ C ) ) /\\ "
         "B C_ ( C u. ( B /_\\ C ) ) ) -> ( A u. B ) C_ "
         "( ( C u. ( A /_\\ C ) ) u. ( C u. ( B /_\\ C ) ) ) )"),
        ("k", "mp2an", "d i j"),
        ("l", "unundi", "", f"|- ( C u. {UNR} ) = "
         "( ( C u. ( A /_\\ C ) ) u. ( C u. ( B /_\\ C ) ) )"),
        ("m", "sseqtrri", "k l"),
        ("n", "ssun1", "", "|- A C_ ( A u. B )"),
        ("o", "ssun1", "", f"|- ( A /_\\ C ) C_ {UNR}"),
        ("p", "unss12", "", f"|- ( ( A C_ ( A u. B ) /\\ "
         f"( A /_\\ C ) C_ {UNR} ) -> ( A u. ( A /_\\ C ) ) C_ "
         f"( ( A u. B ) u. {UNR} ) )"),
        ("q", "mp2an", "n o p"),
        ("r", "sstri", "e q"),
        ("s", "symdifss", "", f"|- ( ( ( A u. B ) /_\\ C ) C_ {UNR} <-> "
         f"( ( A u. B ) C_ ( C u. {UNR} ) /\\ "
         f"C C_ ( ( A u. B ) u. {UNR} ) ) )"),
        ("qed", "mpbir2an", "m r s"),
    ],
    module=SSD,
)

symdifunss = thm(
    "symdifunss", "symmDiff__union__subset",
    "The symmetric difference of ` A ` with a union is included in the "
    "union of the symmetric differences.  Compare ~ unsymdifss .",
    "|- ( A /_\\ ( B u. C ) ) C_ ( ( A /_\\ B ) u. ( A /_\\ C ) )",
    [
        ("a", "symdifcom", "",
         "|- ( A /_\\ ( B u. C ) ) = ( ( B u. C ) /_\\ A )"),
        ("b", "unsymdifss", "",
         "|- ( ( B u. C ) /_\\ A ) C_ ( ( B /_\\ A ) u. ( C /_\\ A ) )"),
        ("c", "eqsstri", "a b"),
        ("d", "symdifcom", "", "|- ( B /_\\ A ) = ( A /_\\ B )"),
        ("e", "symdifcom", "", "|- ( C /_\\ A ) = ( A /_\\ C )"),
        ("f", "uneq12i", "d e"),
        ("qed", "sseqtri", "c f"),
    ],
    module=SSD,
)

difsymdif2 = thm(
    "difsymdif2", "sdiff__symmDiff",
    "Difference from a symmetric difference.  Compare ~ difsymdif and "
    "~ difdif2 .",
    "|- ( C \\ ( A /_\\ B ) ) = "
    "( ( ( C i^i A ) i^i B ) u. ( ( C \\ A ) i^i ( C \\ B ) ) )",
    [
        ("a", "dfsymdif3", "", f"|- {AB} = ( {UAB} \\ {IAB} )"),
        ("b", "difeq2i", "a",
         f"|- ( C \\ {AB} ) = ( C \\ ( {UAB} \\ {IAB} ) )"),
        ("c", "difdif2", "", f"|- ( C \\ ( {UAB} \\ {IAB} ) ) = "
         f"( ( C \\ {UAB} ) u. ( C i^i {IAB} ) )"),
        ("d", "difundi", "",
         f"|- ( C \\ {UAB} ) = ( ( C \\ A ) i^i ( C \\ B ) )"),
        ("e0", "inass", "", f"|- ( ( C i^i A ) i^i B ) = ( C i^i {IAB} )"),
        ("e", "eqcomi", "e0"),
        ("f", "uneq12i", "d e",
         f"|- ( ( C \\ {UAB} ) u. ( C i^i {IAB} ) ) = "
         "( ( ( C \\ A ) i^i ( C \\ B ) ) u. ( ( C i^i A ) i^i B ) )"),
        ("g", "uncom", "",
         "|- ( ( ( C \\ A ) i^i ( C \\ B ) ) u. ( ( C i^i A ) i^i B ) ) = "
         "( ( ( C i^i A ) i^i B ) u. ( ( C \\ A ) i^i ( C \\ B ) ) )"),
        ("h", "3eqtri", "b c f"),
        ("qed", "eqtri", "h g"),
    ],
)

ALL = [
    symdif12, symdif32, symdif4, symdifeqself, symdifdifun, symdifsymin,
    sssymdifin, undifsymdif, sssymdifeq, unsymdifss, symdifunss, difsymdif2,
]
