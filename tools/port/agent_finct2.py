"""Countable sets (Mathlib.Data.Set.Countable)."""
AUTHOR = "opus"
SC = "Mathlib.Data.Set.Countable"


def thm(label, lean, text, concl, steps, dv=None):
    """Packs one closed theorem without hypotheses."""
    out = dict(
        label=label, lean=lean, module=SC, text=text, hyps=[],
        concl=concl, steps=steps,
    )
    if dv:
        out["dvlines"] = dv
    return out


AB = "( A u. B )"
unctbb = thm(
    "unctbb", "Set.countable__union",
    "A union is countable iff both classes are countable.  See ~ unctb .",
    f"|- ( {AB} ~<_ _om <-> ( A ~<_ _om /\\ B ~<_ _om ) )",
    [
        ("a1", "ssun1", "", f"|- A C_ {AB}"),
        ("a2", "ssct", "",
         f"|- ( ( A C_ {AB} /\\ {AB} ~<_ _om ) -> A ~<_ _om )"),
        ("a3", "mpan", "a1 a2"),
        ("b1", "ssun2", "", f"|- B C_ {AB}"),
        ("b2", "ssct", "",
         f"|- ( ( B C_ {AB} /\\ {AB} ~<_ _om ) -> B ~<_ _om )"),
        ("b3", "mpan", "b1 b2"),
        ("c", "jca", "a3 b3"),
        ("d", "unctb", "",
         f"|- ( ( A ~<_ _om /\\ B ~<_ _om ) -> {AB} ~<_ _om )"),
        ("s", "impbii", "c d"),
    ],
)

ASN = "( A u. { B } )"
unsnctb = thm(
    "unsnctb", "Set.countable__insert",
    "Adding one element to a class does not change whether it is "
    "countable.",
    f"|- ( {ASN} ~<_ _om <-> A ~<_ _om )",
    [
        ("a1", "snfi", "", "|- { B } e. Fin"),
        ("a2", "fict", "", "|- ( { B } e. Fin -> { B } ~<_ _om )"),
        ("a3", "ax-mp", "a1 a2"),
        ("a4", "unctbb", "",
         f"|- ( {ASN} ~<_ _om <-> ( A ~<_ _om /\\ {{ B }} ~<_ _om ) )"),
        ("a5", "mpbiran2", "a3 a4"),
    ],
)

DB = "( ( A \\ B ) ~<_ _om /\\ B ~<_ _om )"
difctb = thm(
    "difctb", "Set.Countable.of__sdiff",
    "If ` ( A \\ B ) ` and ` B ` are countable, then ` A ` is countable.  "
    "Compare ~ diffib .",
    f"|- ( {DB} -> A ~<_ _om )",
    [
        ("a1", "unctb", "",
         f"|- ( {DB} -> ( ( A \\ B ) u. B ) ~<_ _om )"),
        ("a2", "undif1", "", f"|- ( ( A \\ B ) u. B ) = {AB}"),
        ("a3", "eqbrtrrid", "a2 a1", f"|- ( {DB} -> {AB} ~<_ _om )"),
        ("a4", "unctbb", "",
         f"|- ( {AB} ~<_ _om <-> ( A ~<_ _om /\\ B ~<_ _om ) )"),
        ("a5", "sylib", "a3 a4"),
        ("a6", "simpld", "a5"),
    ],
)

X = "( ~P A i^i Fin )"
K = "( A ~<_ _om /\\ -. A e. Fin )"
pwfict = thm(
    "pwfict", "Set.countable__ofPred__finite__subset",
    "The finite subsets of a countable set form a countable set.  "
    "Compare ~ infpwfien .",
    f"|- ( A ~<_ _om -> {X} ~<_ _om )",
    [
        ("p1", "pwfi", "", "|- ( A e. Fin <-> ~P A e. Fin )"),
        ("p2", "biimpi", "p1"),
        ("p3", "inss1", "", f"|- {X} C_ ~P A"),
        ("p4", "ssfi", "",
         f"|- ( ( ~P A e. Fin /\\ {X} C_ ~P A ) -> {X} e. Fin )"),
        ("p5", "mpan2", "p3 p4"),
        ("p6", "fict", "", f"|- ( {X} e. Fin -> {X} ~<_ _om )"),
        ("p7", "syl", "p2 p5"),
        ("p8", "syl", "p7 p6"),
        ("p9", "adantl", "p8",
         f"|- ( ( A ~<_ _om /\\ A e. Fin ) -> {X} ~<_ _om )"),
        ("q1", "isfinite", "", "|- ( A e. Fin <-> A ~< _om )"),
        ("q2", "notbii", "q1"),
        ("q3", "biimpi", "q2"),
        ("q4", "anim2i", "q3", f"|- ( {K} -> ( A ~<_ _om /\\ -. A ~< _om ) )"),
        ("q5", "bren2", "",
         "|- ( A ~~ _om <-> ( A ~<_ _om /\\ -. A ~< _om ) )"),
        ("q6", "sylibr", "q4 q5"),
        ("q7", "ensymd", "q6"),
        ("q8", "endom", "", "|- ( _om ~~ A -> _om ~<_ A )"),
        ("q9", "syl", "q7 q8"),
        ("q10", "omelon", "", "|- _om e. On"),
        ("q11", "onenon", "", "|- ( _om e. On -> _om e. dom card )"),
        ("q12", "ax-mp", "q10 q11"),
        ("q13", "numdom", "",
         "|- ( ( _om e. dom card /\\ A ~<_ _om ) -> A e. dom card )"),
        ("q14", "mpan", "q12 q13"),
        ("q15", "simpl", "", f"|- ( {K} -> A ~<_ _om )"),
        ("q16", "syl", "q15 q14"),
        ("q17", "infpwfien", "",
         f"|- ( ( A e. dom card /\\ _om ~<_ A ) -> {X} ~~ A )"),
        ("q18", "syl2anc", "q16 q9 q17"),
        ("q19", "endomtr", "",
         f"|- ( ( {X} ~~ A /\\ A ~<_ _om ) -> {X} ~<_ _om )"),
        ("q20", "syl2anc", "q18 q15 q19"),
        ("s", "pm2.61dan", "p9 q20"),
    ],
)

unictbb = thm(
    "unictbb", "Set.Countable.sUnion__iff",
    "The union of a countable class is countable iff each of its members "
    "is countable.  See ~ unictb .",
    "|- ( A ~<_ _om -> ( U. A ~<_ _om <-> A. x e. A x ~<_ _om ) )",
    [
        ("a1", "elssuni", "", "|- ( x e. A -> x C_ U. A )"),
        ("a2", "ssct", "",
         "|- ( ( x C_ U. A /\\ U. A ~<_ _om ) -> x ~<_ _om )"),
        ("a3", "sylan", "a1 a2"),
        ("a4", "ancoms", "a3"),
        ("a5", "ralrimiva", "a4"),
        ("a6", "a1i", "a5",
         "|- ( A ~<_ _om -> ( U. A ~<_ _om -> A. x e. A x ~<_ _om ) )"),
        ("b1", "unictb", "",
         "|- ( ( A ~<_ _om /\\ A. x e. A x ~<_ _om ) -> U. A ~<_ _om )"),
        ("b2", "ex", "b1"),
        ("s", "impbid", "a6 b2"),
    ],
    ["$d x A $."],
)

IU = "U_ x e. A B"
iunctbb = thm(
    "iunctbb", "Set.Countable.biUnion__iff",
    "An indexed union over a countable class is countable iff each of its "
    "members is countable.  See ~ iunctb .",
    f"|- ( A ~<_ _om -> ( {IU} ~<_ _om <-> A. x e. A B ~<_ _om ) )",
    [
        ("a1", "ssiun2", "", f"|- ( x e. A -> B C_ {IU} )"),
        ("a2", "ssct", "",
         f"|- ( ( B C_ {IU} /\\ {IU} ~<_ _om ) -> B ~<_ _om )"),
        ("a3", "sylan", "a1 a2"),
        ("a4", "ex", "a3"),
        ("a5", "com12", "a4"),
        ("n1", "nfiu1", "", f"|- F/_ x {IU}"),
        ("n2", "nfcv", "", "|- F/_ x ~<_"),
        ("n3", "nfcv", "", "|- F/_ x _om"),
        ("n4", "nfbr", "n1 n2 n3"),
        ("a6", "ralrimi", "n4 a5"),
        ("a7", "a1i", "a6",
         f"|- ( A ~<_ _om -> ( {IU} ~<_ _om -> A. x e. A B ~<_ _om ) )"),
        ("b1", "iunctb", "",
         f"|- ( ( A ~<_ _om /\\ A. x e. A B ~<_ _om ) -> {IU} ~<_ _om )"),
        ("b2", "ex", "b1"),
        ("s", "impbid", "a7 b2"),
    ],
    ["$d x A $."],
)

ALL = [unctbb, unsnctb, difctb, pwfict, unictbb, iunctbb]
