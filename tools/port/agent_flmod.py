"""Floor and ceiling of real numbers: order characterizations and sums."""
AUTHOR = "opus"
MRING = "Mathlib.Algebra.Order.Floor.Ring"
MDEFS = "Mathlib.Algebra.Order.Floor.Defs"

FA = "( |_ ` A )"
FB = "( |_ ` B )"
CA = "( |^ ` A )"
CB = "( |^ ` B )"
RZ = "( A e. RR /\\ B e. ZZ )"
RR2 = "( A e. RR /\\ B e. RR )"
RLE = "( A e. RR /\\ B e. RR /\\ A <_ B )"
RLT = "( A e. RR /\\ B e. RR /\\ A < B )"


def thm(label, lean, module, text, concl, steps):
    """Packs one closed form theorem."""
    return dict(
        label=label, lean=lean, module=module, text=text, hyps=[],
        concl=concl, steps=steps,
    )


def fst(p, v):
    """Returns a ` simpl ` step for the first conjunct."""
    return ("a", "simpl", "", f"|- ( {p} -> {v} )")


def snd(p, v, name="b"):
    """Returns a ` simpr ` step for the second conjunct."""
    return (name, "simpr", "", f"|- ( {p} -> {v} )")


def flle(x, hyp, name):
    """Returns steps giving ` ( |_ ` x ) <_ x ` from a membership step."""
    return [
        (name + "i", "flle", "", f"|- ( {x} e. RR -> ( |_ ` {x} ) <_ {x} )"),
        (name, "syl", f"{hyp} {name}i"),
    ]


def ceilge(x, hyp, name):
    """Returns steps giving ` x <_ ( |^ ` x ) ` from a membership step."""
    return [
        (name + "i", "ceilge", "", f"|- ( {x} e. RR -> {x} <_ ( |^ ` {x} ) )"),
        (name, "syl", f"{hyp} {name}i"),
    ]


flleltp1 = thm(
    "flleltp1", "Int.floor__le__iff", MDEFS,
    "The floor of a real number is at most an integer iff the number is "
    "less than the integer plus one.  Compare ~ fllt .",
    f"|- ( {RZ} -> ( {FA} <_ B <-> A < ( B + 1 ) ) )",
    [
        fst(RZ, "A e. RR"),
        snd(RZ, "B e. ZZ"),
        ("fa", "flcld", "a"),
        ("b1", "peano2zd", "b"),
        ("e1i", "zleltp1", "", f"|- ( ( {FA} e. ZZ /\\ B e. ZZ ) -> "
         f"( {FA} <_ B <-> {FA} < ( B + 1 ) ) )"),
        ("e1", "syl2anc", "fa b e1i"),
        ("e2i", "fllt", "", "|- ( ( A e. RR /\\ ( B + 1 ) e. ZZ ) -> "
         f"( A < ( B + 1 ) <-> {FA} < ( B + 1 ) ) )"),
        ("e2", "syl2anc", "a b1 e2i"),
        ("q", "bitr4d", "e1 e2"),
    ],
)

ltflp1le = thm(
    "ltflp1le", "Int.lt__floor__iff", MDEFS,
    "An integer is less than the floor of a real number iff the integer "
    "plus one is at most the number.  Compare ~ flge .",
    f"|- ( {RZ} -> ( B < {FA} <-> ( B + 1 ) <_ A ) )",
    [
        fst(RZ, "A e. RR"),
        snd(RZ, "B e. ZZ"),
        ("fa", "flcld", "a"),
        ("b1", "peano2zd", "b"),
        ("e1i", "zltp1le", "", f"|- ( ( B e. ZZ /\\ {FA} e. ZZ ) -> "
         f"( B < {FA} <-> ( B + 1 ) <_ {FA} ) )"),
        ("e1", "syl2anc", "b fa e1i"),
        ("e2i", "flge", "", "|- ( ( A e. RR /\\ ( B + 1 ) e. ZZ ) -> "
         f"( ( B + 1 ) <_ A <-> ( B + 1 ) <_ {FA} ) )"),
        ("e2", "syl2anc", "a b1 e2i"),
        ("q", "bitr4d", "e1 e2"),
    ],
)

flgt0 = thm(
    "flgt0", "Int.floor__pos", MRING,
    "The floor of a real number is positive iff the number is at least "
    "one.",
    f"|- ( A e. RR -> ( 0 < {FA} <-> 1 <_ A ) )",
    [
        ("z", "0z", ""),
        ("t", "ltflp1le", "", "|- ( ( A e. RR /\\ 0 e. ZZ ) -> "
         f"( 0 < {FA} <-> ( 0 + 1 ) <_ A ) )"),
        ("t2", "mpan2", "z t"),
        ("e", "0p1e1", ""),
        ("e2", "breq1i", "e", "|- ( ( 0 + 1 ) <_ A <-> 1 <_ A )"),
        ("q", "bitrdi", "t2 e2"),
    ],
)

flge0 = thm(
    "flge0", "Int.floor__nonneg", MDEFS,
    "The floor of a real number is nonnegative iff the number is "
    "nonnegative.  Compare ~ flge0nn0 .",
    f"|- ( A e. RR -> ( 0 <_ {FA} <-> 0 <_ A ) )",
    [
        ("z", "0z", ""),
        ("t", "flge", "", "|- ( ( A e. RR /\\ 0 e. ZZ ) -> "
         f"( 0 <_ A <-> 0 <_ {FA} ) )"),
        ("t2", "mpan2", "z t"),
        ("q", "bicomd", "t2"),
    ],
)

ICO = "( 0 <_ A /\\ A < 1 )"
fleq0 = thm(
    "fleq0", "Int.floor__eq__zero__iff", MRING,
    "The floor of a real number is zero iff the number lies in the "
    "half-open unit interval.  Compare ~ ico01fl0 .",
    f"|- ( A e. RR -> ( {FA} = 0 <-> A e. ( 0 [,) 1 ) ) )",
    [
        ("z", "0z", ""),
        ("t", "flbi", "", "|- ( ( A e. RR /\\ 0 e. ZZ ) -> "
         f"( {FA} = 0 <-> ( 0 <_ A /\\ A < ( 0 + 1 ) ) ) )"),
        ("t2", "mpan2", "z t"),
        ("e", "0p1e1", ""),
        ("e2", "breq2i", "e", "|- ( A < ( 0 + 1 ) <-> A < 1 )"),
        ("e3", "anbi2i", "e2",
         f"|- ( ( 0 <_ A /\\ A < ( 0 + 1 ) ) <-> {ICO} )"),
        ("t3", "bitrdi", "t2 e3"),
        ("i", "ibar", "",
         f"|- ( A e. RR -> ( {ICO} <-> ( A e. RR /\\ {ICO} ) ) )"),
        ("t4", "bitrd", "t3 i"),
        ("r0", "0re", ""),
        ("x1", "1xr", ""),
        ("el", "elico2", "", "|- ( ( 0 e. RR /\\ 1 e. RR* ) -> "
         "( A e. ( 0 [,) 1 ) <-> ( A e. RR /\\ 0 <_ A /\\ A < 1 ) ) )"),
        ("el2", "mp2an", "r0 x1 el"),
        ("as", "3anass", "", "|- ( ( A e. RR /\\ 0 <_ A /\\ A < 1 ) <-> "
         f"( A e. RR /\\ {ICO} ) )"),
        ("el3", "bitri", "el2 as"),
        ("q", "bitr4di", "t4 el3"),
    ],
)

SFL = f"( {FA} + {FB} )"
fladdle = thm(
    "fladdle", "Int.le__floor__add", MRING,
    "The sum of the floors of two reals is at most the floor of their "
    "sum.  Compare ~ flmulnn0 .",
    f"|- ( {RR2} -> {SFL} <_ ( |_ ` ( A + B ) ) )",
    [
        fst(RR2, "A e. RR"),
        snd(RR2, "B e. RR"),
        ("fa", "flcld", "a"),
        ("fb", "flcld", "b"),
        ("ra", "zred", "fa"),
        ("rb", "zred", "fb"),
        *flle("A", "a", "la"),
        *flle("B", "b", "lb"),
        ("s", "le2addd", "ra rb a b la lb"),
        ("z", "zaddcld", "fa fb"),
        ("ab", "readdcld", "a b"),
        ("gi", "flge", "", f"|- ( ( ( A + B ) e. RR /\\ {SFL} e. ZZ ) -> "
         f"( {SFL} <_ ( A + B ) <-> {SFL} <_ ( |_ ` ( A + B ) ) ) )"),
        ("g", "syl2anc", "ab z gi"),
        ("q", "mpbid", "s g"),
    ],
)

FAB = "( |_ ` ( A + B ) )"
S2 = f"( ( {SFL} + 1 ) + 1 )"
fladdm1le = thm(
    "fladdm1le", "Int.le__floor__add__floor", MRING,
    "The floor of a sum of two reals, minus one, is at most the sum of "
    "their floors.  Compare ~ fladdle .",
    f"|- ( {RR2} -> ( {FAB} - 1 ) <_ {SFL} )",
    [
        fst(RR2, "A e. RR"),
        snd(RR2, "B e. RR"),
        ("fa", "flcld", "a"),
        ("fb", "flcld", "b"),
        ("ra", "zred", "fa"),
        ("rb", "zred", "fb"),
        ("one", "1red", "", f"|- ( {RR2} -> 1 e. RR )"),
        ("ab", "readdcld", "a b"),
        ("pai", "flltp1", "", f"|- ( A e. RR -> A < ( {FA} + 1 ) )"),
        ("pa", "syl", "a pai"),
        ("pbi", "flltp1", "", f"|- ( B e. RR -> B < ( {FB} + 1 ) )"),
        ("pb", "syl", "b pbi"),
        ("ra1", "readdcld", "ra one"),
        ("rb1", "readdcld", "rb one"),
        ("s", "lt2addd", "a b ra1 rb1 pa pb"),
        ("ca", "zcnd", "fa"),
        ("cb", "zcnd", "fb"),
        ("c1", "1cnd", "", f"|- ( {RR2} -> 1 e. CC )"),
        ("e1", "add4d", "ca c1 cb c1"),
        ("z", "zaddcld", "fa fb"),
        ("cs", "zcnd", "z"),
        ("e2", "addassd", "cs c1 c1"),
        ("eq", "eqtr4d", "e1 e2"),
        ("s2", "breqtrd", "s eq"),
        ("z1", "peano2zd", "z"),
        ("z2", "peano2zd", "z1"),
        ("li", "fllt", "", f"|- ( ( ( A + B ) e. RR /\\ {S2} e. ZZ ) -> "
         f"( ( A + B ) < {S2} <-> {FAB} < {S2} ) )"),
        ("l", "syl2anc", "ab z2 li"),
        ("s3", "mpbid", "s2 l"),
        ("fab", "flcld", "ab"),
        ("ki", "zleltp1", "", f"|- ( ( {FAB} e. ZZ /\\ ( {SFL} + 1 ) e. ZZ ) "
         f"-> ( {FAB} <_ ( {SFL} + 1 ) <-> {FAB} < {S2} ) )"),
        ("k", "syl2anc", "fab z1 ki"),
        ("s4", "mpbird", "s3 k"),
        ("rfab", "zred", "fab"),
        ("rs", "zred", "z"),
        ("m", "lesubaddd", "rfab one rs"),
        ("q", "mpbird", "s4 m"),
    ],
)

flltnzb = thm(
    "flltnzb", "Int.floor__lt__self__iff", MRING,
    "The floor of a real number is less than the number iff the number is "
    "not an integer.  Biconditional form of ~ flltnz .",
    f"|- ( A e. RR -> ( {FA} < A <-> -. A e. ZZ ) )",
    [
        ("a", "id", "", "|- ( A e. RR -> A e. RR )"),
        ("fa", "flcld", "a"),
        ("ra", "zred", "fa"),
        ("l", "flle", "", f"|- ( A e. RR -> {FA} <_ A )"),
        ("t1", "leltned", "ra a l"),
        ("n1", "necom", "", f"|- ( A =/= {FA} <-> {FA} =/= A )"),
        ("t2", "bitrdi", "t1 n1"),
        ("n2", "df-ne", "", f"|- ( {FA} =/= A <-> -. {FA} = A )"),
        ("t3", "bitrdi", "t2 n2"),
        ("z", "flidz", "", f"|- ( A e. RR -> ( {FA} = A <-> A e. ZZ ) )"),
        ("z2", "notbid", "z"),
        ("q", "bitrd", "t3 z2"),
    ],
)

flltceil = thm(
    "flltceil", "Int.floor__lt__ceil__of__lt", MRING,
    "If a real number is less than another, the floor of the first is "
    "less than the ceiling of the second.  Compare ~ flleceil .",
    f"|- ( {RLT} -> {FA} < {CB} )",
    [
        ("a", "simp1", "", f"|- ( {RLT} -> A e. RR )"),
        ("b", "simp2", "", f"|- ( {RLT} -> B e. RR )"),
        ("h", "simp3", "", f"|- ( {RLT} -> A < B )"),
        ("fa", "flcld", "a"),
        ("ra", "zred", "fa"),
        ("cb", "ceilcld", "b"),
        ("rcb", "zred", "cb"),
        *flle("A", "a", "la"),
        ("t", "lelttrd", "ra a b la h"),
        *ceilge("B", "b", "gb"),
        ("q", "ltletrd", "ra b rcb t gb"),
    ],
)

QC = f"( {RZ} /\\ {CA} <_ B )"
ceilleb = thm(
    "ceilleb", "Int.ceil__le", MDEFS,
    "The ceiling of a real number is at most an integer iff the number is "
    "at most the integer.  Biconditional form of ~ ceille .",
    f"|- ( {RZ} -> ( {CA} <_ B <-> A <_ B ) )",
    [
        ("a1", "simpll", "", f"|- ( {QC} -> A e. RR )"),
        ("b1", "simplr", "", f"|- ( {QC} -> B e. ZZ )"),
        ("rb1", "zred", "b1"),
        ("c1", "ceilcld", "a1"),
        ("rc1", "zred", "c1"),
        *ceilge("A", "a1", "g1"),
        ("h", "simpr", "", f"|- ( {QC} -> {CA} <_ B )"),
        ("f1", "letrd", "a1 rc1 rb1 g1 h"),
        ("fw", "ex", "f1"),
        ("cl", "ceille", "", "|- ( ( A e. RR /\\ B e. ZZ /\\ A <_ B ) -> "
         f"{CA} <_ B )"),
        ("bw", "3expia", "cl"),
        ("q", "impbid", "fw bw"),
    ],
)

ltceil = thm(
    "ltceil", "Int.lt__ceil", MDEFS,
    "An integer is less than the ceiling of a real number iff it is less "
    "than the number.",
    f"|- ( {RZ} -> ( B < {CA} <-> B < A ) )",
    [
        fst(RZ, "A e. RR"),
        snd(RZ, "B e. ZZ"),
        ("rb", "zred", "b"),
        ("c", "ceilcld", "a"),
        ("rc", "zred", "c"),
        ("t", "ceilleb", "", f"|- ( {RZ} -> ( {CA} <_ B <-> A <_ B ) )"),
        ("l1", "lenltd", "rc rb"),
        ("l2", "lenltd", "a rb"),
        ("t2", "bitr3d", "l1 t"),
        ("t3", "bitrd", "t2 l2"),
        ("q", "con4bid", "t3"),
    ],
)

ceilltp1 = thm(
    "ceilltp1", "Int.ceil__lt__add__one", MRING,
    "The ceiling of a real number is less than the number plus one.  "
    "Compare ~ ceilm1lt .",
    f"|- ( A e. RR -> {CA} < ( A + 1 ) )",
    [
        ("a", "id", "", "|- ( A e. RR -> A e. RR )"),
        ("c", "ceilcld", "a"),
        ("rc", "zred", "c"),
        ("one", "1red", "", "|- ( A e. RR -> 1 e. RR )"),
        ("m", "ceilm1lt", "", f"|- ( A e. RR -> ( {CA} - 1 ) < A )"),
        ("s", "ltsubaddd", "rc one a"),
        ("q", "mpbid", "m s"),
    ],
)

ceilwordi = thm(
    "ceilwordi", "Int.ceil__le__ceil", MRING,
    "The ceiling function is monotone.  Compare ~ flwordi .",
    f"|- ( {RLE} -> {CA} <_ {CB} )",
    [
        ("a", "simp1", "", f"|- ( {RLE} -> A e. RR )"),
        ("b", "simp2", "", f"|- ( {RLE} -> B e. RR )"),
        ("h", "simp3", "", f"|- ( {RLE} -> A <_ B )"),
        ("cb", "ceilcld", "b"),
        ("rcb", "zred", "cb"),
        *ceilge("B", "b", "g"),
        ("t", "letrd", "a b rcb h g"),
        ("cl", "ceille", "", f"|- ( ( A e. RR /\\ {CB} e. ZZ /\\ A <_ {CB} ) "
         f"-> {CA} <_ {CB} )"),
        ("q", "syl3anc", "a cb t cl"),
    ],
)

RN = "( A e. RR /\\ N e. ZZ )"
FMA = "( |_ ` -u A )"
ceiladdz = thm(
    "ceiladdz", "Int.ceil__add__intCast", MRING,
    "Adding an integer to a real number adds it to the ceiling.  Compare "
    "~ fladdz .",
    f"|- ( {RN} -> ( |^ ` ( A + N ) ) = ( {CA} + N ) )",
    [
        fst(RN, "A e. RR"),
        snd(RN, "N e. ZZ", "n"),
        ("rn", "zred", "n"),
        ("an", "readdcld", "a rn"),
        ("v1", "ceilval", "", "|- ( ( A + N ) e. RR -> ( |^ ` ( A + N ) ) "
         "= -u ( |_ ` -u ( A + N ) ) )"),
        ("v2", "syl", "an v1"),
        ("ca", "recnd", "a"),
        ("cn", "zcnd", "n"),
        ("d1", "negdid", "ca cn"),
        ("d2", "fveq2d", "d1", f"|- ( {RN} -> ( |_ ` -u ( A + N ) ) = "
         "( |_ ` ( -u A + -u N ) ) )"),
        ("ma", "renegcld", "a"),
        ("mn", "znegcld", "n"),
        ("fz", "fladdz", "", "|- ( ( -u A e. RR /\\ -u N e. ZZ ) -> "
         f"( |_ ` ( -u A + -u N ) ) = ( {FMA} + -u N ) )"),
        ("f2", "syl2anc", "ma mn fz"),
        ("d3", "eqtrd", "d2 f2"),
        ("d4", "negeqd", "d3"),
        ("fma", "flcld", "ma"),
        ("cfma", "zcnd", "fma"),
        ("mnc", "zcnd", "mn"),
        ("d5", "negdid", "cfma mnc"),
        ("nn", "negnegd", "cn"),
        ("d6", "oveq2d", "nn", f"|- ( {RN} -> ( -u {FMA} + -u -u N ) = "
         f"( -u {FMA} + N ) )"),
        ("cvi", "ceilval", "", f"|- ( A e. RR -> {CA} = -u {FMA} )"),
        ("cv", "syl", "a cvi"),
        ("d7", "oveq1d", "cv", f"|- ( {RN} -> ( {CA} + N ) = "
         f"( -u {FMA} + N ) )"),
        ("e1", "eqtrd", "v2 d4"),
        ("e2", "eqtrd", "e1 d5"),
        ("e3", "eqtrd", "e2 d6"),
        ("q", "eqtr4d", "e3 d7"),
    ],
)

ceilneg = thm(
    "ceilneg", "Int.ceil__neg", MRING,
    "The ceiling of the negative of a real number is the negative of its "
    "floor.  Compare ~ ceilval .",
    f"|- ( A e. RR -> ( |^ ` -u A ) = -u {FA} )",
    [
        ("a", "id", "", "|- ( A e. RR -> A e. RR )"),
        ("ma", "renegcld", "a"),
        ("v", "ceilval", "", "|- ( -u A e. RR -> ( |^ ` -u A ) = "
         "-u ( |_ ` -u -u A ) )"),
        ("v2", "syl", "ma v"),
        ("ca", "recnd", "a"),
        ("nn", "negnegd", "ca"),
        ("f", "fveq2d", "nn", f"|- ( A e. RR -> ( |_ ` -u -u A ) = {FA} )"),
        ("g", "negeqd", "f"),
        ("q", "eqtrd", "v2 g"),
    ],
)

FA1 = f"( {FA} + 1 )"
ceilleflp1 = thm(
    "ceilleflp1", "Int.ceil__le__floor__add__one", MRING,
    "The ceiling of a real number is at most its floor plus one.  Compare "
    "~ flleceil .",
    f"|- ( A e. RR -> {CA} <_ {FA1} )",
    [
        ("a", "id", "", "|- ( A e. RR -> A e. RR )"),
        ("fa", "flcld", "a"),
        ("f1", "peano2zd", "fa"),
        ("l", "fllep1", "", f"|- ( A e. RR -> A <_ {FA1} )"),
        ("cl", "ceille", "", f"|- ( ( A e. RR /\\ {FA1} e. ZZ /\\ "
         f"A <_ {FA1} ) -> {CA} <_ {FA1} )"),
        ("q", "syl3anc", "a f1 l cl"),
    ],
)

SCE = f"( {CA} + {CB} )"
ceiladdle = thm(
    "ceiladdle", "Int.ceil__add__le", MRING,
    "The ceiling of a sum of two reals is at most the sum of their "
    "ceilings.  Compare ~ fladdle .",
    f"|- ( {RR2} -> ( |^ ` ( A + B ) ) <_ {SCE} )",
    [
        fst(RR2, "A e. RR"),
        snd(RR2, "B e. RR"),
        ("ab", "readdcld", "a b"),
        ("ca", "ceilcld", "a"),
        ("cb", "ceilcld", "b"),
        ("z", "zaddcld", "ca cb"),
        ("rca", "zred", "ca"),
        ("rcb", "zred", "cb"),
        *ceilge("A", "a", "ga"),
        *ceilge("B", "b", "gb"),
        ("s", "le2addd", "a b rca rcb ga gb"),
        ("ti", "ceilleb", "", f"|- ( ( ( A + B ) e. RR /\\ {SCE} e. ZZ ) -> "
         f"( ( |^ ` ( A + B ) ) <_ {SCE} <-> ( A + B ) <_ {SCE} ) )"),
        ("t", "syl2anc", "ab z ti"),
        ("q", "mpbird", "s t"),
    ],
)

NZ = "( A e. RR /\\ -. A e. ZZ )"
IZ = "( A e. RR /\\ A e. ZZ )"
ceileqflp1 = thm(
    "ceileqflp1", "Int.ceil__eq__floor__add__one__iff__notMem", MRING,
    "The ceiling of a real number is its floor plus one iff the number is "
    "not an integer.  Compare ~ fleqceilz .",
    f"|- ( A e. RR -> ( {CA} = {FA1} <-> -. A e. ZZ ) )",
    [
        ("sa", "simpl", "", f"|- ( {IZ} -> A e. RR )"),
        ("sz", "simpr", "", f"|- ( {IZ} -> A e. ZZ )"),
        ("fe", "fleqceilz", "",
         f"|- ( A e. RR -> ( A e. ZZ <-> {FA} = {CA} ) )"),
        ("fe2", "syl", "sa fe"),
        ("fe3", "mpbid", "sz fe2"),
        ("sfa", "flcld", "sa"),
        ("srfa", "zred", "sfa"),
        ("p", "ltp1d", "srfa"),
        ("ne", "ltned", "srfa p"),
        ("ne2i", "neeq1d", "fe3",
         f"|- ( {IZ} -> ( {FA} =/= {FA1} <-> {CA} =/= {FA1} ) )"),
        ("ne2", "mpbid", "ne ne2i"),
        ("ne3", "neneqd", "ne2"),
        ("fw0", "ex", "ne3"),
        ("fw", "con2d", "fw0"),
        ("a", "simpl", "", f"|- ( {NZ} -> A e. RR )"),
        ("fa", "flcld", "a"),
        ("ca", "ceilcld", "a"),
        ("rfa", "zred", "fa"),
        ("rca", "zred", "ca"),
        ("lt", "flltnz", "", f"|- ( {NZ} -> {FA} < A )"),
        *ceilge("A", "a", "g"),
        ("t1", "ltletrd", "rfa a rca lt g"),
        ("zi", "zltp1le", "", f"|- ( ( {FA} e. ZZ /\\ {CA} e. ZZ ) -> "
         f"( {FA} < {CA} <-> {FA1} <_ {CA} ) )"),
        ("z", "syl2anc", "fa ca zi"),
        ("t2", "mpbid", "t1 z"),
        ("c10", "ceilleflp1", "", f"|- ( A e. RR -> {CA} <_ {FA1} )"),
        ("t3", "syl", "a c10"),
        ("one", "1red", "", f"|- ( {NZ} -> 1 e. RR )"),
        ("rf1", "readdcld", "rfa one"),
        ("li", "letri3d", "rca rf1"),
        ("j", "jca", "t3 t2"),
        ("bw0", "mpbird", "j li"),
        ("bw", "ex", "bw0"),
        ("q", "impbid", "fw bw"),
    ],
)

ALL = [
    flleltp1, ltflp1le, flgt0, flge0, fleq0, fladdle, fladdm1le, flltnzb,
    flltceil, ceilleb, ltceil, ceilltp1, ceilwordi, ceiladdz, ceilneg,
    ceilleflp1, ceiladdle, ceileqflp1,
]
