"""Equivalence classes and quotient sets, from Mathlib.Order.Setoid.Partition.
Mathlib states these for the classes of a setoid; here the classes are the
elements of the quotient set ( X /. R ) of an equivalence relation R Er X."""
AUTHOR = "opus"
PART = "Mathlib.Order.Setoid.Partition"


def thm(label, lean, text, concl, steps, hyps=(), module=PART, dv=()):
    """Packs one theorem."""
    return dict(
        label=label, lean=lean, module=module, text=text, hyps=list(hyps),
        concl=concl, steps=list(steps), dvlines=list(dv),
    )


Q = "( A /. R )"
P1 = f"( R Er X /\\ ( B e. {Q} /\\ C e. {Q} ) /\\ ( D e. B /\\ D e. C ) )"
qseleq = thm(
    "qseleq", "Setoid.eq__of__mem__classes",
    "Two elements of a quotient set that have a common element are equal.  "
    "Compare ~ qsdisj and ~ qsel .",
    f"|- ( {P1} -> B = C )",
    [
        ("a", "simp1", "", f"|- ( {P1} -> R Er X )"),
        ("b", "simp2l", "", f"|- ( {P1} -> B e. {Q} )"),
        ("c", "simp2r", "", f"|- ( {P1} -> C e. {Q} )"),
        ("d", "simp3l", "", f"|- ( {P1} -> D e. B )"),
        ("e", "simp3r", "", f"|- ( {P1} -> D e. C )"),
        ("f1", "qsel", "", f"|- ( ( R Er X /\\ B e. {Q} /\\ D e. B ) -> "
         "B = [ D ] R )"),
        ("f", "syl3anc", "a b d f1"),
        ("g1", "qsel", "", f"|- ( ( R Er X /\\ C e. {Q} /\\ D e. C ) -> "
         "C = [ D ] R )"),
        ("g", "syl3anc", "a c e g1"),
        ("qed", "eqtr4d", "f g"),
    ],
)

QX = "( X /. R )"
P2 = "( R Er X /\\ R e. V )"
EX = f"E. c e. {QX} ( A e. c /\\ B e. c )"
C2 = f"( ( {P2} /\\ c e. {QX} ) /\\ ( A e. c /\\ B e. c ) )"
erbrqs = thm(
    "erbrqs", "Setoid.rel__iff__exists__classes",
    "Two elements are related by an equivalence relation iff some element "
    "of the quotient set contains both.  Compare ~ erth and ~ qsel .",
    f"|- ( {P2} -> ( A R B <-> {EX} ) )",
    [
        ("a1", "simpll", "", f"|- ( ( {P2} /\\ A R B ) -> R Er X )"),
        ("a2", "simplr", "", f"|- ( ( {P2} /\\ A R B ) -> R e. V )"),
        ("a3", "simpr", "", f"|- ( ( {P2} /\\ A R B ) -> A R B )"),
        ("a4", "ercl", "a1 a3"),
        ("a5a", "ecelqsw", "", f"|- ( ( R e. V /\\ A e. X ) -> "
         f"[ A ] R e. {QX} )"),
        ("a5", "syl2anc", "a2 a4 a5a"),
        ("a6a", "ecref", "", "|- ( ( R Er X /\\ A e. X ) -> "
         "A e. [ A ] R )"),
        ("a6", "syl2anc", "a1 a4 a6a"),
        ("a7a", "errel", "", "|- ( R Er X -> Rel R )"),
        ("a7b", "syl", "a1 a7a"),
        ("a7c", "relelec", "", "|- ( Rel R -> "
         "( B e. [ A ] R <-> A R B ) )"),
        ("a7d", "syl", "a7b a7c"),
        ("a7", "mpbird", "a3 a7d"),
        ("a8", "jca", "a6 a7"),
        ("a9a", "eleq2", "", "|- ( c = [ A ] R -> "
         "( A e. c <-> A e. [ A ] R ) )"),
        ("a9b", "eleq2", "", "|- ( c = [ A ] R -> "
         "( B e. c <-> B e. [ A ] R ) )"),
        ("a9c", "anbi12d", "a9a a9b"),
        ("a9", "rspcev", "a9c", f"|- ( ( [ A ] R e. {QX} /\\ "
         f"( A e. [ A ] R /\\ B e. [ A ] R ) ) -> {EX} )"),
        ("a10", "syl2anc", "a5 a8 a9"),
        ("a11", "ex", "a10"),
        ("b1", "simplll", "", f"|- ( {C2} -> R Er X )"),
        ("b2", "simplr", "", f"|- ( {C2} -> c e. {QX} )"),
        ("b3", "simprl", "", f"|- ( {C2} -> A e. c )"),
        ("b4", "simprr", "", f"|- ( {C2} -> B e. c )"),
        ("b5a", "qsel", "", f"|- ( ( R Er X /\\ c e. {QX} /\\ A e. c ) -> "
         "c = [ A ] R )"),
        ("b5", "syl3anc", "b1 b2 b3 b5a"),
        ("b6", "eleq2d", "b5", f"|- ( {C2} -> ( B e. c <-> "
         "B e. [ A ] R ) )"),
        ("b7", "mpbid", "b4 b6"),
        ("b8a", "syl", "b1 a7a"),
        ("b8", "syl", "b8a a7c"),
        ("b9", "mpbid", "b7 b8"),
        ("b10", "ex", "b9"),
        ("b11", "rexlimdva", "b10"),
        ("qed", "impbid", "a11 b11"),
    ],
    dv=["$d c A $.", "$d c B $.", "$d c R $.", "$d c V $.", "$d c X $."],
)

P3 = "( R Er X /\\ R e. V /\\ A e. X )"
C3 = f"( {P3} /\\ c e. {QX} )"
qseleu = thm(
    "qseleu", "Setoid.classes__eqv__classes",
    "Each element of the base set of an equivalence relation lies in exactly "
    "one element of the quotient set.  Compare ~ qsel and ~ ecref .",
    f"|- ( {P3} -> E! c e. {QX} A e. c )",
    [
        ("a1", "simp2", "", f"|- ( {P3} -> R e. V )"),
        ("a2", "simp3", "", f"|- ( {P3} -> A e. X )"),
        ("a3", "ecelqsw", "", f"|- ( ( R e. V /\\ A e. X ) -> "
         f"[ A ] R e. {QX} )"),
        ("a", "syl2anc", "a1 a2 a3"),
        ("b1", "simpl1", "", f"|- ( {C3} -> R Er X )"),
        ("b2", "simpr", "", f"|- ( {C3} -> c e. {QX} )"),
        ("b3a", "qsel", "", f"|- ( ( R Er X /\\ c e. {QX} /\\ A e. c ) -> "
         "c = [ A ] R )"),
        ("b3b", "3expia", "b3a"),
        ("b3", "syl2anc", "b1 b2 b3b"),
        ("b4", "simpl3", "", f"|- ( {C3} -> A e. X )"),
        ("b5a", "ecref", "", "|- ( ( R Er X /\\ A e. X ) -> "
         "A e. [ A ] R )"),
        ("b5", "syl2anc", "b1 b4 b5a"),
        ("b6a", "eleq2", "", "|- ( c = [ A ] R -> "
         "( A e. c <-> A e. [ A ] R ) )"),
        ("b6", "syl5ibrcom", "b5 b6a"),
        ("b7", "impbid", "b3 b6"),
        ("b", "ralrimiva", "b7", f"|- ( {P3} -> A. c e. {QX} "
         "( A e. c <-> c = [ A ] R ) )"),
        ("c", "reu6i", "", f"|- ( ( [ A ] R e. {QX} /\\ A. c e. {QX} "
         f"( A e. c <-> c = [ A ] R ) ) -> E! c e. {QX} A e. c )"),
        ("qed", "syl2anc", "a b c"),
    ],
    dv=["$d c A $.", "$d c R $.", "$d c V $.", "$d c X $."],
)

QS = "( X /. S )"
P4 = "( ( R Er X /\\ R e. V ) /\\ ( S Er X /\\ S e. W ) )"
C4 = f"( {P4} /\\ {QX} = {QS} )"
erqseqb = thm(
    "erqseqb", "Setoid.classes__inj",
    "Two equivalence relations on the same set are equal iff their quotient "
    "sets are equal.  Compare ~ erbrqs .",
    f"|- ( {P4} -> ( R = S <-> {QX} = {QS} ) )",
    [
        ("a1", "qseq2", "", f"|- ( R = S -> {QX} = {QS} )"),
        ("a", "a1i", "a1", f"|- ( {P4} -> ( R = S -> {QX} = {QS} ) )"),
        ("b1", "simpl", "", f"|- ( {C4} -> {P4} )"),
        ("b2a", "simpll", "", f"|- ( {P4} -> R Er X )"),
        ("b2b", "errel", "", "|- ( R Er X -> Rel R )"),
        ("b2c", "syl", "b2a b2b"),
        ("b2", "syl", "b1 b2c"),
        ("b3a", "simprl", "", f"|- ( {P4} -> S Er X )"),
        ("b3b", "errel", "", "|- ( S Er X -> Rel S )"),
        ("b3c", "syl", "b3a b3b"),
        ("b3", "syl", "b1 b3c"),
        ("b4a", "simpl", "", f"|- ( {P4} -> {P2} )"),
        ("b4b", "erbrqs", "", f"|- ( {P2} -> ( x R y <-> "
         f"E. c e. {QX} ( x e. c /\\ y e. c ) ) )"),
        ("b4c", "syl", "b4a b4b"),
        ("b4", "syl", "b1 b4c"),
        ("b5a", "simpr", "", f"|- ( {P4} -> ( S Er X /\\ S e. W ) )"),
        ("b5b", "erbrqs", "", "|- ( ( S Er X /\\ S e. W ) -> ( x S y <-> "
         f"E. c e. {QS} ( x e. c /\\ y e. c ) ) )"),
        ("b5c", "syl", "b5a b5b"),
        ("b5", "syl", "b1 b5c"),
        ("b6a", "simpr", "", f"|- ( {C4} -> {QX} = {QS} )"),
        ("b6", "rexeqdv", "b6a", f"|- ( {C4} -> ( E. c e. {QX} "
         f"( x e. c /\\ y e. c ) <-> E. c e. {QS} "
         "( x e. c /\\ y e. c ) ) )"),
        ("b7", "bitrd", "b4 b6"),
        ("b8", "bitr4d", "b7 b5"),
        ("b9", "eqbrrdv", "b2 b3 b8"),
        ("b", "ex", "b9"),
        ("qed", "impbid", "a b"),
    ],
    dv=["$d c x y R $.", "$d c x y S $.", "$d c x y X $.", "$d c x y V $.",
        "$d c x y W $.", "$d c x y $."],
)

ALL = [qseleq, erbrqs, qseleu, erqseqb]
