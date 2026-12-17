"""Images of real intervals under translations, from Mathlib's
Mathlib.Algebra.Order.Interval.Set.Monoid."""
AUTHOR = "opus"
MO = "Mathlib.Algebra.Order.Interval.Set.Monoid"

A3 = "( A e. RR /\\ B e. RR /\\ C e. RR )"
FX = "( x e. RR |-> ( x + C ) )"
FL = "( x e. RR |-> ( C + x ) )"
DV = ["$d x y A $.", "$d x y B $.", "$d x y C $.", "$d x y $."]


def thm(label, lean, text, concl, steps):
    """Packs one closed theorem with antecedent A3."""
    return dict(
        label=label, lean=lean, module=MO, text=text, hyps=[],
        concl=f"|- ( {A3} -> {concl} )", steps=steps, dvlines=DV,
    )


def ran(op, ss):
    """Returns steps ending in i2, the image as the range of the translation
    restricted to the interval, given steps ending in ss, the interval is a
    subset of the reals."""
    iv = f"( A {op} B )"
    return [
        ("a", "simp1", "", f"|- ( {A3} -> A e. RR )"),
        ("b", "simp2", "", f"|- ( {A3} -> B e. RR )"),
        ("c", "simp3", "", f"|- ( {A3} -> C e. RR )"),
        ("i1", "mptima", "", f"|- ( {FX} \" {iv} ) = "
         f"ran ( x e. ( RR i^i {iv} ) |-> ( x + C ) )"),
    ] + ss + [
        ("in0", "sseqin2", "", f"|- ( {iv} C_ RR <-> "
         f"( RR i^i {iv} ) = {iv} )"),
        ("in", "sylib", "ss in0"),
        ("mp", "mpteq1d", "in", f"|- ( {A3} -> "
         f"( x e. ( RR i^i {iv} ) |-> ( x + C ) ) = "
         f"( x e. {iv} |-> ( x + C ) ) )"),
        ("rn", "rneqd", "mp"),
        ("i2", "eqtrid", "i1 rn"),
    ]


def image(op, ss, fwd, bwd):
    """Returns the steps of an interval image proof by extensionality.

    fwd must end in w, ` ( y - C ) ` lies in the interval, from the context
    E with steps ea, eb, ec, ey, eyr; bwd must end in gw, ` ( x + C ) ` lies
    in the shifted interval, from the context G with ga, gb, gc, gx, gxr.
    """
    iv = f"( A {op} B )"
    r = f"( ( A + C ) {op} ( B + C ) )"
    e = f"( {A3} /\\ y e. {r} )"
    g = f"( {A3} /\\ x e. {iv} )"
    ex = f"E. x e. {iv} y = ( x + C )"
    return ran(op, ss) + [
        ("i3", "eqid", "", f"|- ( x e. {iv} |-> ( x + C ) ) = "
         f"( x e. {iv} |-> ( x + C ) )"),
        ("i4", "rnmpt", "i3", f"|- ran ( x e. {iv} |-> ( x + C ) ) = "
         f"{{ y | {ex} }}"),
        ("i5", "eqtrdi", "i2 i4"),
        ("ea", "simpl1", "", f"|- ( {e} -> A e. RR )"),
        ("eb", "simpl2", "", f"|- ( {e} -> B e. RR )"),
        ("ec", "simpl3", "", f"|- ( {e} -> C e. RR )"),
        ("ey", "simpr", "", f"|- ( {e} -> y e. {r} )"),
    ] + fwd + [
        ("yc", "recnd", "eyr"), ("cc", "recnd", "ec"),
        ("np", "npcand", "yc cc"),
        ("eqc", "eqcomd", "np"),
        ("r1", "oveq1", "", "|- ( x = ( y - C ) -> ( x + C ) = "
         "( ( y - C ) + C ) )"),
        ("r2", "eqeq2d", "r1", "|- ( x = ( y - C ) -> ( y = ( x + C ) <-> "
         "y = ( ( y - C ) + C ) ) )"),
        ("r3", "rspcev", "r2", f"|- ( ( ( y - C ) e. {iv} /\\ "
         f"y = ( ( y - C ) + C ) ) -> {ex} )"),
        ("r4", "syl2anc", "w eqc r3"),
        ("fw", "ex", "r4"),
        ("ga", "simpl1", "", f"|- ( {g} -> A e. RR )"),
        ("gb", "simpl2", "", f"|- ( {g} -> B e. RR )"),
        ("gc", "simpl3", "", f"|- ( {g} -> C e. RR )"),
        ("gx", "simpr", "", f"|- ( {g} -> x e. {iv} )"),
        ("gxr", "sselda", "ss", f"|- ( {g} -> x e. RR )"),
    ] + bwd + [
        ("gb0", "eleq1a", "", f"|- ( ( x + C ) e. {r} -> "
         f"( y = ( x + C ) -> y e. {r} ) )"),
        ("gbb", "syl", "gw gb0"),
        ("bw", "rexlimdva", "gbb"),
        ("ib", "impbid", "fw bw"),
        ("ab", "eqabdv", "ib"),
        ("qed", "eqtr4d", "i5 ab"),
    ]


IC = "( A [,] B )"
RC = "( ( A + C ) [,] ( B + C ) )"
iccimaadd = thm(
    "iccimaadd", "Set.image__add__const__Icc",
    "The image of a closed real interval under a translation.  Image form "
    "of ~ iccshftr .",
    f"( {FX} \" {IC} ) = {RC}",
    image(
        "[,]",
        [
            ("ss0", "iccssre", "", f"|- ( ( A e. RR /\\ B e. RR ) -> "
             f"{IC} C_ RR )"),
            ("ss", "syl2anc", "a b ss0"),
        ],
        [
            ("eac", "readdcld", "ea ec"), ("ebc", "readdcld", "eb ec"),
            ("ers0", "iccssre", "", "|- ( ( ( A + C ) e. RR /\\ "
             f"( B + C ) e. RR ) -> {RC} C_ RR )"),
            ("ers", "syl2anc", "eac ebc ers0"),
            ("eyr", "sseldd", "ers ey"),
            ("d", "resubcld", "eyr ec"),
            ("h1", "eqid", "", "|- ( A + C ) = ( A + C )"),
            ("h2", "eqid", "", "|- ( B + C ) = ( B + C )"),
            ("sh0", "iccshftr", "h1 h2", "|- ( ( ( A e. RR /\\ B e. RR ) "
             "/\\ ( ( y - C ) e. RR /\\ C e. RR ) ) -> ( ( y - C ) e. "
             f"{IC} <-> ( ( y - C ) + C ) e. {RC} ) )"),
            ("sh", "syl22anc", "ea eb d ec sh0"),
            ("yc0", "recnd", "eyr"), ("cc0", "recnd", "ec"),
            ("np0", "npcand", "yc0 cc0"),
            ("el", "eleq1d", "np0", f"|- ( ( {A3} /\\ y e. {RC} ) -> "
             f"( ( ( y - C ) + C ) e. {RC} <-> y e. {RC} ) )"),
            ("bb", "bitrd", "sh el"),
            ("w", "mpbird", "ey bb"),
        ],
        [
            ("g1", "eqid", "", "|- ( A + C ) = ( A + C )"),
            ("g2", "eqid", "", "|- ( B + C ) = ( B + C )"),
            ("gm0", "iccshftr", "g1 g2", "|- ( ( ( A e. RR /\\ B e. RR ) "
             f"/\\ ( x e. RR /\\ C e. RR ) ) -> ( x e. {IC} <-> "
             f"( x + C ) e. {RC} ) )"),
            ("gm", "syl22anc", "ga gb gxr gc gm0"),
            ("gw", "mpbid", "gx gm"),
        ],
    ),
)

IO = "( A (,) B )"
RO = "( ( A + C ) (,) ( B + C ) )"
iooimaadd = thm(
    "iooimaadd", "Set.image__add__const__Ioo",
    "The image of an open real interval under a translation.  Image form "
    "of ~ iooshf .",
    f"( {FX} \" {IO} ) = {RO}",
    image(
        "(,)",
        [
            ("ss0", "ioossre", "", f"|- {IO} C_ RR"),
            ("ss", "a1i", "ss0", f"|- ( {A3} -> {IO} C_ RR )"),
        ],
        [
            ("ers", "ioossre", "", f"|- {RO} C_ RR"),
            ("eyr", "sselid", "ers ey"),
            ("sh0", "iooshf", "", "|- ( ( ( y e. RR /\\ C e. RR ) /\\ "
             f"( A e. RR /\\ B e. RR ) ) -> ( ( y - C ) e. {IO} <-> "
             f"y e. {RO} ) )"),
            ("sh", "syl22anc", "eyr ec ea eb sh0"),
            ("w", "mpbird", "ey sh"),
        ],
        [
            ("xc", "readdcld", "gxr gc"),
            ("gm0", "iooshf", "", "|- ( ( ( ( x + C ) e. RR /\\ C e. RR ) "
             f"/\\ ( A e. RR /\\ B e. RR ) ) -> ( ( ( x + C ) - C ) e. {IO} "
             f"<-> ( x + C ) e. {RO} ) )"),
            ("gm", "syl22anc", "xc gc ga gb gm0"),
            ("gxc", "recnd", "gxr"), ("gcc", "recnd", "gc"),
            ("pn", "pncand", "gxc gcc"),
            ("el", "eleq1d", "pn", f"|- ( ( {A3} /\\ x e. {IO} ) -> "
             f"( ( ( x + C ) - C ) e. {IO} <-> x e. {IO} ) )"),
            ("gv", "mpbird", "gx el"),
            ("gw", "mpbid", "gv gm"),
        ],
    ),
)

IH = "( A [,) B )"
RH = "( ( A + C ) [,) ( B + C ) )"
FH = f"( x e. {IH} |-> ( x + C ) )"
icoimaadd = thm(
    "icoimaadd", "Set.image__add__const__Ico",
    "The image of a left-closed right-open real interval under a "
    "translation.  Image form of ~ icoshftf1o .",
    f"( {FX} \" {IH} ) = {RH}",
    ran(
        "[,)",
        [
            ("bx", "rexrd", "b"),
            ("ss0", "icossre", "", "|- ( ( A e. RR /\\ B e. RR* ) -> "
             f"{IH} C_ RR )"),
            ("ss", "syl2anc", "a bx ss0"),
        ],
    ) + [
        ("f", "eqid", "", f"|- {FH} = {FH}"),
        ("f1", "icoshftf1o", "f", f"|- ( {A3} -> {FH} : {IH} -1-1-onto-> "
         f"{RH} )"),
        ("f2", "f1ofo", "", f"|- ( {FH} : {IH} -1-1-onto-> {RH} -> "
         f"{FH} : {IH} -onto-> {RH} )"),
        ("f3", "forn", "", f"|- ( {FH} : {IH} -onto-> {RH} -> "
         f"ran {FH} = {RH} )"),
        ("f4", "syl", "f1 f2"),
        ("f5", "syl", "f4 f3"),
        ("qed", "eqtrd", "i2 f5"),
    ],
)

CX = f"( {A3} /\\ x e. RR )"
iccimaaddl = thm(
    "iccimaaddl", "Set.image__const__add__Icc",
    "The image of a closed real interval under a translation written with "
    "the constant on the left.  Compare ~ iccimaadd .",
    f"( {FL} \" {IC} ) = ( ( C + A ) [,] ( C + B ) )",
    [
        ("ck", "simpl3", "", f"|- ( {CX} -> C e. RR )"),
        ("cx", "simpr", "", f"|- ( {CX} -> x e. RR )"),
        ("ckc", "recnd", "ck"), ("cxc", "recnd", "cx"),
        ("cm", "addcomd", "ckc cxc", f"|- ( {CX} -> ( C + x ) = "
         "( x + C ) )"),
        ("f", "mpteq2dva", "cm", f"|- ( {A3} -> {FL} = {FX} )"),
        ("g", "imaeq1d", "f", f"|- ( {A3} -> ( {FL} \" {IC} ) = "
         f"( {FX} \" {IC} ) )"),
        ("h", "iccimaadd", "", f"|- ( {A3} -> ( {FX} \" {IC} ) = {RC} )"),
        ("i", "eqtrd", "g h"),
        ("a", "simp1", "", f"|- ( {A3} -> A e. RR )"),
        ("b", "simp2", "", f"|- ( {A3} -> B e. RR )"),
        ("c", "simp3", "", f"|- ( {A3} -> C e. RR )"),
        ("ac", "recnd", "a"), ("bc", "recnd", "b"), ("cc", "recnd", "c"),
        ("j1", "addcomd", "ac cc", f"|- ( {A3} -> ( A + C ) = ( C + A ) )"),
        ("j2", "addcomd", "bc cc", f"|- ( {A3} -> ( B + C ) = ( C + B ) )"),
        ("j", "oveq12d", "j1 j2", f"|- ( {A3} -> {RC} = "
         "( ( C + A ) [,] ( C + B ) ) )"),
        ("qed", "eqtrd", "i j"),
    ],
)

ALL = [iccimaadd, iooimaadd, icoimaadd, iccimaaddl]
