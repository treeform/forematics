"""Elementary facts about the unit interval, from Mathlib.Topology."""
AUTHOR = "opus"
UNIT = "Mathlib.Topology.UnitInterval"
ICC = "Mathlib.Algebra.Order.Interval.Set.Instances"

I = "( 0 [,] 1 )"


def thm(label, lean, text, ante, concl, steps, module=UNIT):
    """Packs one closed theorem."""
    return dict(
        label=label, lean=lean, module=module, text=text, hyps=[],
        concl=f"|- ( {ante} -> {concl} )", steps=steps,
    )


def e01(x):
    """The statement of ~ elicc01 for ` x ` ."""
    return (f"|- ( {x} e. {I} <-> ( {x} e. RR /\\ 0 <_ {x} /\\ "
            f"{x} <_ 1 ) )")


elunitle1 = thm(
    "elunitle1", "unitInterval.le__one",
    "An element of the unit interval is at most one.  Compare ~ elicc01 .",
    f"A e. {I}", "A <_ 1",
    [
        ("e", "elicc01", "", e01("A")),
        ("qed", "simp3bi", "e"),
    ],
)

R = "( 1 - X )"
iirevge0 = thm(
    "iirevge0", "unitInterval.one__sub__nonneg",
    "One minus an element of the unit interval is nonnegative.  Compare "
    "~ iirev .",
    f"X e. {I}", f"0 <_ {R}",
    [
        ("r", "iirev", "", f"|- ( X e. {I} -> {R} e. {I} )"),
        ("e", "elicc01", "", e01(R)),
        ("s", "simp2bi", "e"),
        ("qed", "syl", "r s"),
    ],
)

iirevle1 = thm(
    "iirevle1", "unitInterval.one__sub__le__one",
    "One minus an element of the unit interval is at most one.  Compare "
    "~ iirev .",
    f"X e. {I}", f"{R} <_ 1",
    [
        ("r", "iirev", "", f"|- ( X e. {I} -> {R} e. {I} )"),
        ("e", "elicc01", "", e01(R)),
        ("s", "simp3bi", "e"),
        ("qed", "syl", "r s"),
    ],
)

AB = f"( A e. {I} /\\ B e. {I} )"


def parts():
    """Steps giving the real number facts of ` A ` and ` B ` from AB."""
    return [
        ("sl", "simpl", "", f"|- ( {AB} -> A e. {I} )"),
        ("sr", "simpr", "", f"|- ( {AB} -> B e. {I} )"),
        ("ea", "elicc01", "", e01("A")),
        ("eb", "elicc01", "", e01("B")),
        ("ar1", "simp1bi", "ea"),
        ("ar", "syl", "sl ar1"),
        ("a01", "simp2bi", "ea"),
        ("a0", "syl", "sl a01"),
        ("br1", "simp1bi", "eb"),
        ("br", "syl", "sr br1"),
        ("b01", "simp2bi", "eb"),
        ("b0", "syl", "sr b01"),
        ("b11", "simp3bi", "eb"),
        ("b1", "syl", "sr b11"),
        ("a11", "simp3bi", "ea"),
        ("a1", "syl", "sl a11"),
        ("one", "1re", ""),
        ("on", "a1i", "one", f"|- ( {AB} -> 1 e. RR )"),
    ]


iimulle1 = thm(
    "iimulle1", "unitInterval.mul__le__left",
    "The product of two elements of the unit interval is at most the "
    "first factor.  Compare ~ iimulcl .",
    AB, "( A x. B ) <_ A",
    parts() + [
        ("l", "lemul2ad", "br on ar a0 b1"),
        ("ac", "recnd", "ar"),
        ("m", "mulrid", "", "|- ( A e. CC -> ( A x. 1 ) = A )"),
        ("mr", "syl", "ac m"),
        ("qed", "breqtrd", "l mr"),
    ],
)

iimulle2 = thm(
    "iimulle2", "unitInterval.mul__le__right",
    "The product of two elements of the unit interval is at most the "
    "second factor.  Compare ~ iimulcl .",
    AB, "( A x. B ) <_ B",
    parts() + [
        ("l", "lemul1ad", "ar on br b0 a1"),
        ("bc", "recnd", "br"),
        ("m", "mullid", "", "|- ( B e. CC -> ( 1 x. B ) = B )"),
        ("mr", "syl", "bc m"),
        ("qed", "breqtrd", "l mr"),
    ],
)

R2 = "( 1 - ( 1 - X ) )"
iirevb = thm(
    "iirevb", "Set.Icc.mem__iff__one__sub__mem",
    "A real number lies in the unit interval iff one minus it does.  "
    "Compare ~ iirev .",
    "X e. RR", f"( X e. {I} <-> {R} e. {I} )",
    [
        ("r", "recn", "", "|- ( X e. RR -> X e. CC )"),
        ("one", "ax-1cn", ""),
        ("n", "nncan", "", f"|- ( ( 1 e. CC /\\ X e. CC ) -> {R2} = X )"),
        ("nn", "mpan", "one n"),
        ("nx", "syl", "r nn"),
        ("e", "eleq1d", "nx", f"|- ( X e. RR -> ( {R2} e. {I} <-> "
         f"X e. {I} ) )"),
        ("a", "iirev", "", f"|- ( {R} e. {I} -> {R2} e. {I} )"),
        ("aa", "a1i", "a", f"|- ( X e. RR -> ( {R} e. {I} -> "
         f"{R2} e. {I} ) )"),
        ("b", "sylibd", "aa e"),
        ("c", "iirev", "", f"|- ( X e. {I} -> {R} e. {I} )"),
        ("ca", "a1i", "c", f"|- ( X e. RR -> ( X e. {I} -> {R} e. {I} ) )"),
        ("qed", "impbid", "ca b"),
    ],
    module=ICC,
)

H = "( 1 / 2 )"
halfle1m = thm(
    "halfle1m", "unitInterval.half__le__symm__iff",
    "One half is at most one minus a real number iff the number is at "
    "most one half.",
    "T e. RR", f"( {H} <_ ( 1 - T ) <-> T <_ {H} )",
    [
        ("hr", "halfre", ""),
        ("one", "1re", ""),
        ("l", "lesub", "", f"|- ( ( {H} e. RR /\\ 1 e. RR /\\ T e. RR ) -> "
         f"( {H} <_ ( 1 - T ) <-> T <_ ( 1 - {H} ) ) )"),
        ("l1", "mp3an12", "hr one l"),
        ("m", "1mhlfehlf", ""),
        ("m2", "breq2i", "m", f"|- ( T <_ ( 1 - {H} ) <-> T <_ {H} )"),
        ("qed", "bitrdi", "l1 m2"),
    ],
)

TT = "( 2 x. T )"
W = f"( {TT} - 1 )"
iihalf2b = thm(
    "iihalf2b", "unitInterval.two__mul__sub__one__mem__iff",
    "Twice a real number minus one lies in the unit interval iff the "
    "number lies in the second half of the unit interval.  Compare "
    "~ iihalf2 .",
    "T e. RR", f"( {W} e. {I} <-> T e. ( {H} [,] 1 ) )",
    [
        ("two", "2re", ""),
        ("one", "1re", ""),
        ("tr", "remulcl", "", f"|- ( ( 2 e. RR /\\ T e. RR ) -> "
         f"{TT} e. RR )"),
        ("t1", "mpan", "two tr"),
        ("pr", "peano2rem", "", f"|- ( {TT} e. RR -> {W} e. RR )"),
        ("wr", "syl", "t1 pr"),
        ("idt", "id", "", "|- ( T e. RR -> T e. RR )"),
        ("a", "2thd", "wr idt"),
        ("sg", "subge0", "", f"|- ( ( {TT} e. RR /\\ 1 e. RR ) -> "
         f"( 0 <_ {W} <-> 1 <_ {TT} ) )"),
        ("sg1", "mpan2", "one sg"),
        ("sg2", "syl", "t1 sg1"),
        ("p2", "2pos", ""),
        ("tp", "pm3.2i", "two p2"),
        ("ld", "ledivmul", "", f"|- ( ( 1 e. RR /\\ T e. RR /\\ "
         f"( 2 e. RR /\\ 0 < 2 ) ) -> ( {H} <_ T <-> 1 <_ {TT} ) )"),
        ("ld1", "mp3an13", "one tp ld"),
        ("b", "bitr4d", "sg2 ld1"),
        ("ls", "lesubadd", "", f"|- ( ( {TT} e. RR /\\ 1 e. RR /\\ "
         f"1 e. RR ) -> ( {W} <_ 1 <-> {TT} <_ ( 1 + 1 ) ) )"),
        ("ls1", "mp3an23", "one one ls"),
        ("ls2", "syl", "t1 ls1"),
        ("pe", "1p1e2", ""),
        ("pe2", "breq2i", "pe", f"|- ( {TT} <_ ( 1 + 1 ) <-> {TT} <_ 2 )"),
        ("ls3", "bitrdi", "ls2 pe2"),
        ("lm", "lemul2", "", f"|- ( ( T e. RR /\\ 1 e. RR /\\ "
         f"( 2 e. RR /\\ 0 < 2 ) ) -> ( T <_ 1 <-> {TT} <_ ( 2 x. 1 ) ) )"),
        ("lm1", "mp3an23", "one tp lm"),
        ("te", "2t1e2", ""),
        ("te2", "breq2i", "te", f"|- ( {TT} <_ ( 2 x. 1 ) <-> "
         f"{TT} <_ 2 )"),
        ("lm2", "bitrdi", "lm1 te2"),
        ("c", "bitr4d", "ls3 lm2"),
        ("abc", "3anbi123d", "a b c"),
        ("e1", "elicc01", "", e01(W)),
        ("hr", "halfre", ""),
        ("e2", "elicc2i", "hr one", f"|- ( T e. ( {H} [,] 1 ) <-> "
         f"( T e. RR /\\ {H} <_ T /\\ T <_ 1 ) )"),
        ("qed", "3bitr4g", "abc e1 e2"),
    ],
)

ALL = [
    elunitle1, iirevge0, iirevle1, iimulle1, iimulle2, iirevb, halfle1m,
    iihalf2b,
]
