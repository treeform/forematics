"""Injective, surjective and bijective composites and one-sided inverses,
from Mathlib.Logic.Function.Basic and Mathlib.Logic.Function.Defs."""
AUTHOR = "opus"
BASIC = "Mathlib.Logic.Function.Basic"


def thm(label, lean, text, concl, steps, hyps=(), module=BASIC, dv=()):
    """Packs one theorem."""
    return dict(
        label=label, lean=lean, module=module, text=text, hyps=list(hyps),
        concl=concl, steps=list(steps), dvlines=list(dv),
    )


FG = "( F o. G )"
f1co2 = thm(
    "f1co2", "Function.Injective.of__comp",
    "If a composition is one-to-one, then so is its inner function.  "
    "Compare ~ foco2 for the outer function of an onto composition.",
    f"|- ( ( G : A --> B /\\ {FG} : A -1-1-> C ) -> G : A -1-1-> B )",
    [
        ("a", "simpr", "", f"|- ( ( G : A --> B /\\ {FG} : A -1-1-> C ) "
         f"-> {FG} : A -1-1-> C )"),
        ("b", "f1cocnv1", "", f"|- ( {FG} : A -1-1-> C -> "
         f"( `' {FG} o. {FG} ) = ( _I |` A ) )"),
        ("c", "syl", "a b"),
        ("d", "coass", "", f"|- ( ( `' {FG} o. F ) o. G ) = "
         f"( `' {FG} o. {FG} )"),
        ("e", "eqtrid", "d c"),
        ("f", "simpl", "", f"|- ( ( G : A --> B /\\ {FG} : A -1-1-> C ) "
         "-> G : A --> B )"),
        ("g", "fcof1", "", f"|- ( ( G : A --> B /\\ ( ( `' {FG} o. F ) "
         "o. G ) = ( _I |` A ) ) -> G : A -1-1-> B )"),
        ("qed", "syl2anc", "f e g"),
    ],
)

P2 = "( F : B -1-1-> C /\\ G : A --> B )"
f1cob = thm(
    "f1cob", "Function.Injective.of__comp__iff",
    "Composing with a one-to-one function on the left does not change "
    "whether a function is one-to-one.  See ~ f1co and ~ f1co2 .",
    f"|- ( {P2} -> ( {FG} : A -1-1-> C <-> G : A -1-1-> B ) )",
    [
        ("a", "simpr", "", f"|- ( {P2} -> G : A --> B )"),
        ("b", "f1co2", "", f"|- ( ( G : A --> B /\\ {FG} : A -1-1-> C ) "
         "-> G : A -1-1-> B )"),
        ("c", "ex", "b"),
        ("d", "syl", "a c"),
        ("e", "f1co", "", f"|- ( ( F : B -1-1-> C /\\ G : A -1-1-> B ) "
         f"-> {FG} : A -1-1-> C )"),
        ("f", "ex", "e"),
        ("g", "adantr", "f", f"|- ( {P2} -> ( G : A -1-1-> B -> "
         f"{FG} : A -1-1-> C ) )"),
        ("qed", "impbid", "d g"),
    ],
)


def cancel(ph):
    """Steps proving ( ph -> ( `' F o. ( F o. G ) ) = G ) from the
    conjuncts F : B -1-1-onto-> C and G : A --> B of ph."""
    return [
        ("s1", "simpl", "", f"|- ( {ph} -> F : B -1-1-onto-> C )"),
        ("s2", "simpr", "", f"|- ( {ph} -> G : A --> B )"),
        ("s3a", "f1ococnv1", "", "|- ( F : B -1-1-onto-> C -> "
         "( `' F o. F ) = ( _I |` B ) )"),
        ("s3", "syl", "s1 s3a"),
        ("s4", "coeq1d", "s3", f"|- ( {ph} -> ( ( `' F o. F ) o. G ) = "
         "( ( _I |` B ) o. G ) )"),
        ("s5a", "fcoi2", "", "|- ( G : A --> B -> "
         "( ( _I |` B ) o. G ) = G )"),
        ("s5", "syl", "s2 s5a"),
        ("s6", "eqtrd", "s4 s5"),
        ("s7", "coass", "", f"|- ( ( `' F o. F ) o. G ) = "
         f"( `' F o. {FG} )"),
        ("s8", "eqtr3id", "s7 s6"),
        ("s9a", "f1ocnv", "", "|- ( F : B -1-1-onto-> C -> "
         "`' F : C -1-1-onto-> B )"),
        ("s9", "syl", "s1 s9a"),
    ]


P3 = "( F : B -1-1-onto-> C /\\ G : A --> B )"
focob = thm(
    "focob", "Function.Surjective.of__comp__iff'",
    "Composing with a one-to-one onto function on the left does not change "
    "whether a function is onto.  Compare ~ foco and ~ foco2 .",
    f"|- ( {P3} -> ( {FG} : A -onto-> C <-> G : A -onto-> B ) )",
    cancel(P3) + [
        ("t1a", "f1ofo", "", "|- ( `' F : C -1-1-onto-> B -> "
         "`' F : C -onto-> B )"),
        ("t1", "syl", "s9 t1a"),
        ("t2", "foco", "", f"|- ( ( `' F : C -onto-> B /\\ "
         f"{FG} : A -onto-> C ) -> ( `' F o. {FG} ) : A -onto-> B )"),
        ("t3", "sylan", "t1 t2"),
        ("t4a", "foeq1", "", f"|- ( ( `' F o. {FG} ) = G -> "
         f"( ( `' F o. {FG} ) : A -onto-> B <-> G : A -onto-> B ) )"),
        ("t4", "syl", "s8 t4a"),
        ("t5", "adantr", "t4", f"|- ( ( {P3} /\\ {FG} : A -onto-> C ) -> "
         f"( ( `' F o. {FG} ) : A -onto-> B <-> G : A -onto-> B ) )"),
        ("t6", "mpbid", "t3 t5"),
        ("t7", "ex", "t6"),
        ("u1a", "f1ofo", "", "|- ( F : B -1-1-onto-> C -> "
         "F : B -onto-> C )"),
        ("u1", "syl", "s1 u1a"),
        ("u2", "foco", "", "|- ( ( F : B -onto-> C /\\ G : A -onto-> B ) "
         f"-> {FG} : A -onto-> C )"),
        ("u3", "sylan", "u1 u2"),
        ("u4", "ex", "u3"),
        ("qed", "impbid", "t7 u4"),
    ],
)

f1ocob = thm(
    "f1ocob", "Function.Bijective.of__comp__iff'",
    "Composing with a one-to-one onto function on the left does not change "
    "whether a function is one-to-one onto.  Compare ~ f1oco .",
    f"|- ( {P3} -> ( {FG} : A -1-1-onto-> C <-> G : A -1-1-onto-> B ) )",
    cancel(P3) + [
        ("t2", "f1oco", "", f"|- ( ( `' F : C -1-1-onto-> B /\\ "
         f"{FG} : A -1-1-onto-> C ) -> "
         f"( `' F o. {FG} ) : A -1-1-onto-> B )"),
        ("t3", "sylan", "s9 t2"),
        ("t4", "f1oeq1d", "s8", f"|- ( {P3} -> "
         f"( ( `' F o. {FG} ) : A -1-1-onto-> B <-> "
         "G : A -1-1-onto-> B ) )"),
        ("t5", "adantr", "t4", f"|- ( ( {P3} /\\ {FG} : A -1-1-onto-> C ) "
         f"-> ( ( `' F o. {FG} ) : A -1-1-onto-> B <-> "
         "G : A -1-1-onto-> B ) )"),
        ("t6", "mpbid", "t3 t5"),
        ("t7", "ex", "t6"),
        ("u2", "f1oco", "", "|- ( ( F : B -1-1-onto-> C /\\ "
         f"G : A -1-1-onto-> B ) -> {FG} : A -1-1-onto-> C )"),
        ("u3", "sylan", "s1 u2"),
        ("u4", "ex", "u3"),
        ("qed", "impbid", "t7 u4"),
    ],
)

P4 = f"( F : B -1-1-> C /\\ G : A --> B /\\ {FG} : A -onto-> C )"
foco3 = thm(
    "foco3", "Function.Surjective.of__comp__left",
    "If a composition is onto and its outer function is one-to-one, then "
    "the inner function is onto.  Compare ~ foco2 .",
    f"|- ( {P4} -> G : A -onto-> B )",
    [
        ("a", "simp1", "", f"|- ( {P4} -> F : B -1-1-> C )"),
        ("b1", "f1f", "", "|- ( F : B -1-1-> C -> F : B --> C )"),
        ("b", "syl", "a b1"),
        ("c", "simp2", "", f"|- ( {P4} -> G : A --> B )"),
        ("d", "simp3", "", f"|- ( {P4} -> {FG} : A -onto-> C )"),
        ("e", "foco2", "", f"|- ( ( F : B --> C /\\ G : A --> B /\\ "
         f"{FG} : A -onto-> C ) -> F : B -onto-> C )"),
        ("f", "syl3anc", "b c d e"),
        ("g1", "df-f1o", "", "|- ( F : B -1-1-onto-> C <-> "
         "( F : B -1-1-> C /\\ F : B -onto-> C ) )"),
        ("g", "sylanbrc", "a f g1"),
        ("h", "focob", "", f"|- ( {P3} -> "
         f"( {FG} : A -onto-> C <-> G : A -onto-> B ) )"),
        ("i", "syl2anc", "g c h"),
        ("qed", "mpbid", "d i"),
    ],
)

P6 = ("( ( F o. G ) = ( _I |` B ) /\\ ( H o. K ) = ( _I |` C ) /\\ "
      "K : C --> B )")
cocoid = thm(
    "cocoid", "Function.LeftInverse.comp",
    "Composing left inverses gives a left inverse of the composition.  "
    "This is also \"Function.RightInverse.comp\" with the roles of the "
    "letters exchanged.",
    f"|- ( {P6} -> ( ( H o. F ) o. ( G o. K ) ) = ( _I |` C ) )",
    [
        ("a", "coass", "", "|- ( ( H o. F ) o. ( G o. K ) ) = "
         "( H o. ( F o. ( G o. K ) ) )"),
        ("b", "coass", "", "|- ( ( F o. G ) o. K ) = ( F o. ( G o. K ) )"),
        ("c", "simp1", "", f"|- ( {P6} -> ( F o. G ) = ( _I |` B ) )"),
        ("d", "coeq1d", "c", f"|- ( {P6} -> ( ( F o. G ) o. K ) = "
         "( ( _I |` B ) o. K ) )"),
        ("e", "simp3", "", f"|- ( {P6} -> K : C --> B )"),
        ("f1", "fcoi2", "", "|- ( K : C --> B -> "
         "( ( _I |` B ) o. K ) = K )"),
        ("f", "syl", "e f1"),
        ("g", "eqtrd", "d f"),
        ("h", "eqtr3id", "b g"),
        ("i", "coeq2d", "h", f"|- ( {P6} -> ( H o. ( F o. ( G o. K ) ) ) "
         "= ( H o. K ) )"),
        ("j", "simp2", "", f"|- ( {P6} -> ( H o. K ) = ( _I |` C ) )"),
        ("k", "eqtrd", "i j"),
        ("qed", "eqtrid", "a k"),
    ],
)

P7 = "( F : A -1-1-> B /\\ G : B --> A /\\ ( F o. G ) = ( _I |` B ) )"
f1cocoid = thm(
    "f1cocoid", "Function.LeftInverse.rightInverse__of__injective",
    "A right inverse of a one-to-one function is also a left inverse.  "
    "This is also \"Function.RightInverse.leftInverse__of__injective\" "
    "with the roles of the letters exchanged.  Compare ~ fcof1oinvd .",
    f"|- ( {P7} -> ( G o. F ) = ( _I |` A ) )",
    [
        ("a", "simp1", "", f"|- ( {P7} -> F : A -1-1-> B )"),
        ("b1", "f1f", "", "|- ( F : A -1-1-> B -> F : A --> B )"),
        ("b", "syl", "a b1"),
        ("c", "simp2", "", f"|- ( {P7} -> G : B --> A )"),
        ("d", "simp3", "", f"|- ( {P7} -> ( F o. G ) = ( _I |` B ) )"),
        ("e", "fcofo", "", "|- ( ( F : A --> B /\\ G : B --> A /\\ "
         "( F o. G ) = ( _I |` B ) ) -> F : A -onto-> B )"),
        ("f", "syl3anc", "b c d e"),
        ("g1", "df-f1o", "", "|- ( F : A -1-1-onto-> B <-> "
         "( F : A -1-1-> B /\\ F : A -onto-> B ) )"),
        ("g", "sylanbrc", "a f g1"),
        ("h", "fcof1oinvd", "g c d"),
        ("i1", "f1ococnv1", "", "|- ( F : A -1-1-onto-> B -> "
         "( `' F o. F ) = ( _I |` A ) )"),
        ("i", "syl", "g i1"),
        ("j", "coeq1d", "h", f"|- ( {P7} -> ( `' F o. F ) = ( G o. F ) )"),
        ("qed", "eqtr3d", "j i"),
    ],
)

P8 = "( F : A --> B /\\ G : B -onto-> A /\\ ( F o. G ) = ( _I |` B ) )"
fococoid = thm(
    "fococoid", "Function.LeftInverse.rightInverse__of__surjective",
    "A function that has an onto right inverse is also a right inverse of "
    "it.  This is also \"Function.RightInverse.leftInverse__of__surjective\""
    " with the roles of the letters exchanged.  Compare ~ f1cocoid .",
    f"|- ( {P8} -> ( G o. F ) = ( _I |` A ) )",
    [
        ("a", "simp1", "", f"|- ( {P8} -> F : A --> B )"),
        ("b", "simp2", "", f"|- ( {P8} -> G : B -onto-> A )"),
        ("c", "simp3", "", f"|- ( {P8} -> ( F o. G ) = ( _I |` B ) )"),
        ("d1", "fof", "", "|- ( G : B -onto-> A -> G : B --> A )"),
        ("d", "syl", "b d1"),
        ("e", "fcof1", "", "|- ( ( G : B --> A /\\ ( F o. G ) = "
         "( _I |` B ) ) -> G : B -1-1-> A )"),
        ("f", "syl2anc", "d c e"),
        ("g1", "df-f1o", "", "|- ( G : B -1-1-onto-> A <-> "
         "( G : B -1-1-> A /\\ G : B -onto-> A ) )"),
        ("g", "sylanbrc", "f b g1"),
        ("h1", "f1ococnv2", "", "|- ( G : B -1-1-onto-> A -> "
         "( G o. `' G ) = ( _I |` A ) )"),
        ("h", "syl", "g h1"),
        ("i", "coeq2d", "h", f"|- ( {P8} -> ( F o. ( G o. `' G ) ) = "
         "( F o. ( _I |` A ) ) )"),
        ("j1", "fcoi1", "", "|- ( F : A --> B -> "
         "( F o. ( _I |` A ) ) = F )"),
        ("j", "syl", "a j1"),
        ("k", "eqtrd", "i j"),
        ("l", "coass", "", "|- ( ( F o. G ) o. `' G ) = "
         "( F o. ( G o. `' G ) )"),
        ("m", "eqtrid", "l k"),
        ("n", "coeq1d", "c", f"|- ( {P8} -> ( ( F o. G ) o. `' G ) = "
         "( ( _I |` B ) o. `' G ) )"),
        ("o1", "f1ocnv", "", "|- ( G : B -1-1-onto-> A -> "
         "`' G : A -1-1-onto-> B )"),
        ("o", "syl", "g o1"),
        ("p1", "f1of", "", "|- ( `' G : A -1-1-onto-> B -> "
         "`' G : A --> B )"),
        ("p", "syl", "o p1"),
        ("q1", "fcoi2", "", "|- ( `' G : A --> B -> "
         "( ( _I |` B ) o. `' G ) = `' G )"),
        ("q", "syl", "p q1"),
        ("r", "eqtrd", "n q"),
        ("s", "eqtr3d", "m r"),
        ("t", "coeq2d", "s", f"|- ( {P8} -> ( G o. F ) = ( G o. `' G ) )"),
        ("qed", "eqtrd", "t h"),
    ],
)

P9 = ("( ( G : B --> A /\\ H : B --> A ) /\\ "
      "( ( G o. F ) = ( _I |` A ) /\\ ( F o. H ) = ( _I |` B ) ) )")
fcoinveq = thm(
    "fcoinveq", "Function.LeftInverse.eq__rightInverse",
    "A left inverse and a right inverse of the same function are equal.  "
    "Compare ~ fcof1oinvd .",
    f"|- ( {P9} -> G = H )",
    [
        ("a", "simpll", "", f"|- ( {P9} -> G : B --> A )"),
        ("b", "simplr", "", f"|- ( {P9} -> H : B --> A )"),
        ("c", "simprl", "", f"|- ( {P9} -> ( G o. F ) = ( _I |` A ) )"),
        ("d", "simprr", "", f"|- ( {P9} -> ( F o. H ) = ( _I |` B ) )"),
        ("e1", "fcoi1", "", "|- ( G : B --> A -> "
         "( G o. ( _I |` B ) ) = G )"),
        ("e", "syl", "a e1"),
        ("f", "coeq2d", "d", f"|- ( {P9} -> ( G o. ( F o. H ) ) = "
         "( G o. ( _I |` B ) ) )"),
        ("g", "eqtrd", "f e"),
        ("h", "coass", "", "|- ( ( G o. F ) o. H ) = ( G o. ( F o. H ) )"),
        ("i", "coeq1d", "c", f"|- ( {P9} -> ( ( G o. F ) o. H ) = "
         "( ( _I |` A ) o. H ) )"),
        ("j1", "fcoi2", "", "|- ( H : B --> A -> "
         "( ( _I |` A ) o. H ) = H )"),
        ("j", "syl", "b j1"),
        ("k", "eqtrd", "i j"),
        ("l", "eqtr3id", "h k"),
        ("qed", "eqtr3d", "g l"),
    ],
)

NV = "( F : A --> A /\\ A. x e. A ( F ` ( F ` x ) ) = x )"
P10 = f"( {NV} /\\ ( X e. A /\\ Y e. A ) )"
nvofveqb = thm(
    "nvofveqb", "Function.Involutive.eq__iff",
    "For an involution, the value at ` X ` is ` Y ` iff the value at "
    "` Y ` is ` X ` .  Compare ~ nvocnv and ~ f1ocnvfvb .",
    f"|- ( {P10} -> ( ( F ` X ) = Y <-> X = ( F ` Y ) ) )",
    [
        ("a", "simpl", "", f"|- ( {P10} -> {NV} )"),
        ("b1", "nvocnv", "", f"|- ( {NV} -> `' F = F )"),
        ("b", "syl", "a b1"),
        ("c1", "simpll", "", f"|- ( {P10} -> F : A --> A )"),
        ("c2a", "ffn", "", "|- ( F : A --> A -> F Fn A )"),
        ("c2", "syl", "c1 c2a"),
        ("c3", "nvof1o", "", "|- ( ( F Fn A /\\ `' F = F ) -> "
         "F : A -1-1-onto-> A )"),
        ("c", "syl2anc", "c2 b c3"),
        ("d", "simprl", "", f"|- ( {P10} -> X e. A )"),
        ("e", "simprr", "", f"|- ( {P10} -> Y e. A )"),
        ("f", "f1ocnvfvb", "", "|- ( ( F : A -1-1-onto-> A /\\ X e. A /\\ "
         "Y e. A ) -> ( ( F ` X ) = Y <-> ( `' F ` Y ) = X ) )"),
        ("g", "syl3anc", "c d e f"),
        ("h", "fveq1d", "b", f"|- ( {P10} -> ( `' F ` Y ) = ( F ` Y ) )"),
        ("i", "eqeq1d", "h", f"|- ( {P10} -> ( ( `' F ` Y ) = X <-> "
         "( F ` Y ) = X ) )"),
        ("j", "eqcom", "", "|- ( ( F ` Y ) = X <-> X = ( F ` Y ) )"),
        ("k", "bitrdi", "i j"),
        ("qed", "bitrd", "g k"),
    ],
    dv=["$d x A $.", "$d x F $.", "$d x X $.", "$d x Y $."],
)

ALL = [f1co2, f1cob, focob, f1ocob, foco3, cocoid, f1cocoid, fococoid,
       fcoinveq, nvofveqb]
