"""Sizes of finite sets, from Mathlib.Data.Finset.Card and relatives."""
AUTHOR = "opus"
FC = "Mathlib.Data.Finset.Card"
SC = "Mathlib.Data.Set.Card"
TC = "Mathlib.Data.Fintype.Card"


def H(x):
    """Returns the size of a class."""
    return f"( # ` {x} )"


def thm(label, lean, module, text, ante, concl, steps, dv=None):
    """Packs one closed theorem."""
    out = dict(
        label=label, lean=lean, module=module, text=text, hyps=[],
        concl=f"|- ( {ante} -> {concl} )", steps=steps,
    )
    if dv:
        out["dvlines"] = dv
    return out


def num(tag, s, ante, fin, kind="CC"):
    """Steps from ` ( ante -> s e. Fin ) ` (step fin) to a complex or real
    size, ending in step tag."""
    last = "nn0cnd" if kind == "CC" else "nn0red"
    return [
        (tag + "h", "hashcl", "", f"|- ( {s} e. Fin -> {H(s)} e. NN0 )"),
        (tag + "n", "syl", f"{fin} {tag}h",
         f"|- ( {ante} -> {H(s)} e. NN0 )"),
        (tag, last, tag + "n", f"|- ( {ante} -> {H(s)} e. {kind} )"),
    ]


P = "( A e. Fin /\\ B e. Fin )"
HA, HB = H("A"), H("B")
UN, IN, DF = "( A u. B )", "( A i^i B )", "( A \\ B )"
HU, HI, HD = H(UN), H(IN), H(DF)
FINS = [
    ("fa", "simpl", "", f"|- ( {P} -> A e. Fin )"),
    ("fb", "simpr", "", f"|- ( {P} -> B e. Fin )"),
    ("fi0", "infi", "", f"|- ( A e. Fin -> {IN} e. Fin )"),
    ("fi", "syl", "fa fi0", f"|- ( {P} -> {IN} e. Fin )"),
    ("fu2", "unfi", "", f"|- ( {P} -> {UN} e. Fin )"),
]

hashuninadd = thm(
    "hashuninadd", "Finset.card__union__add__card__inter", FC,
    "The size of the union plus the size of the intersection of two finite "
    "sets is the sum of their sizes.  Compare ~ hashun3 .",
    P, f"( {HU} + {HI} ) = ( {HA} + {HB} )",
    FINS + num("ca", "A", P, "fa") + num("cb", "B", P, "fb")
    + num("ci", IN, P, "fi") + [
        ("u", "hashun3", "",
         f"|- ( {P} -> {HU} = ( ( {HA} + {HB} ) - {HI} ) )"),
        ("v", "oveq1d", "u", f"|- ( {P} -> ( {HU} + {HI} ) = "
         f"( ( ( {HA} + {HB} ) - {HI} ) + {HI} ) )"),
        ("c", "addcld", "ca cb", f"|- ( {P} -> ( {HA} + {HB} ) e. CC )"),
        ("w", "npcand", "c ci", f"|- ( {P} -> ( ( ( {HA} + {HB} ) - {HI} ) "
         f"+ {HI} ) = ( {HA} + {HB} ) )"),
        ("qed", "eqtrd", "v w"),
    ],
)

hashin3 = thm(
    "hashin3", "Finset.card__inter", FC,
    "The size of the intersection of two finite sets.  Compare ~ hashun3 .",
    P, f"{HI} = ( ( {HA} + {HB} ) - {HU} )",
    FINS + num("ca", "A", P, "fa") + num("cb", "B", P, "fb")
    + num("ci", IN, P, "fi") + num("cu", UN, P, "fu2") + [
        ("t", "hashuninadd", "", f"|- ( {P} -> ( {HU} + {HI} ) = "
         f"( {HA} + {HB} ) )"),
        ("t2", "addcomd", "cu ci", f"|- ( {P} -> ( {HU} + {HI} ) = "
         f"( {HI} + {HU} ) )"),
        ("t3", "eqtr3d", "t2 t", f"|- ( {P} -> ( {HI} + {HU} ) = "
         f"( {HA} + {HB} ) )"),
        ("c", "addcld", "ca cb", f"|- ( {P} -> ( {HA} + {HB} ) e. CC )"),
        ("s", "subadd2d", "c cu ci", f"|- ( {P} -> ( ( ( {HA} + {HB} ) - "
         f"{HU} ) = {HI} <-> ( {HI} + {HU} ) = ( {HA} + {HB} ) ) )"),
        ("s2", "mpbird", "t3 s"),
        ("qed", "eqcomd", "s2"),
    ],
)

Q = "( A e. Fin /\\ B C_ A )"
hashssdifadd = thm(
    "hashssdifadd", "Finset.card__sdiff__add__card__eq__card", FC,
    "The size of the difference of a finite set and a subset, plus the size "
    "of the subset, is the size of the set.  Compare ~ hashssdif .",
    Q, f"( {HD} + {HB} ) = {HA}",
    [
        ("fa", "simpl", "", f"|- ( {Q} -> A e. Fin )"),
        ("fb", "ssfi", "", f"|- ( {Q} -> B e. Fin )"),
    ] + num("ca", "A", Q, "fa") + num("cb", "B", Q, "fb") + [
        ("u", "hashssdif", "", f"|- ( {Q} -> {HD} = ( {HA} - {HB} ) )"),
        ("v", "oveq1d", "u", f"|- ( {Q} -> ( {HD} + {HB} ) = "
         f"( ( {HA} - {HB} ) + {HB} ) )"),
        ("w", "npcand", "ca cb", f"|- ( {Q} -> ( ( {HA} - {HB} ) + {HB} ) "
         f"= {HA} )"),
        ("qed", "eqtrd", "v w"),
    ],
)

AF = "A e. Fin"
hashdifinadd = thm(
    "hashdifinadd", "Finset.card__sdiff__add__card__inter", FC,
    "A finite set splits into its difference with and its intersection "
    "with another class.  Compare ~ hashdif .",
    AF, f"( {HD} + {HI} ) = {HA}",
    [
        ("fa", "id", "", f"|- ( {AF} -> {AF} )"),
        ("fi", "infi", "", f"|- ( {AF} -> {IN} e. Fin )"),
    ] + num("ca", "A", AF, "fa") + num("ci", IN, AF, "fi") + [
        ("u", "hashdif", "", f"|- ( {AF} -> {HD} = ( {HA} - {HI} ) )"),
        ("v", "oveq1d", "u", f"|- ( {AF} -> ( {HD} + {HI} ) = "
         f"( ( {HA} - {HI} ) + {HI} ) )"),
        ("w", "npcand", "ca ci", f"|- ( {AF} -> ( ( {HA} - {HI} ) + {HI} ) "
         f"= {HA} )"),
        ("qed", "eqtrd", "v w"),
    ],
)

DB = f"( {DF} i^i B )"
hashdifadd = thm(
    "hashdifadd", "Finset.card__sdiff__add__card", FC,
    "The size of the difference of two finite sets plus the size of the "
    "second is the size of their union.  Compare ~ hashun .",
    P, f"( {HD} + {HB} ) = {HU}",
    [
        ("f1", "diffi", "", f"|- ( {AF} -> {DF} e. Fin )"),
        ("f2", "adantr", "f1", f"|- ( {P} -> {DF} e. Fin )"),
        ("f3", "simpr", "", f"|- ( {P} -> B e. Fin )"),
        ("dj", "disjdifr", "", f"|- {DB} = (/)"),
        ("dj2", "a1i", "dj", f"|- ( {P} -> {DB} = (/) )"),
        ("h0", "hashun", "", f"|- ( ( {DF} e. Fin /\\ B e. Fin /\\ {DB} = "
         f"(/) ) -> {H(f'( {DF} u. B )')} = ( {HD} + {HB} ) )"),
        ("h", "syl3anc", "f2 f3 dj2 h0"),
        ("g", "undif1", "", f"|- ( {DF} u. B ) = {UN}"),
        ("g2", "fveq2i", "g", f"|- {H(f'( {DF} u. B )')} = {HU}"),
        ("qed", "eqtr3di", "h g2"),
    ],
)

hashdifaddle = thm(
    "hashdifaddle", "Finset.card__le__card__sdiff__add__card", FC,
    "The size of a finite set is at most the size of its difference with "
    "another finite set plus the size of that set.",
    P, f"{HA} <_ ( {HD} + {HB} )",
    [
        ("u", "unfi", "", f"|- ( {P} -> {UN} e. Fin )"),
        ("s", "ssun1", "", f"|- A C_ {UN}"),
        ("l0", "hashss", "", f"|- ( ( {UN} e. Fin /\\ A C_ {UN} ) -> "
         f"{HA} <_ {HU} )"),
        ("l", "sylancl", "u s l0"),
        ("e", "hashdifadd", "", f"|- ( {P} -> ( {HD} + {HB} ) = {HU} )"),
        ("qed", "breqtrrd", "l e"),
    ],
)

hashsubdif = thm(
    "hashsubdif", "Finset.le__card__sdiff", FC,
    "The size of a finite set minus the size of another finite set is at "
    "most the size of their difference.",
    P, f"( {HA} - {HB} ) <_ {HD}",
    [
        ("fa", "simpl", "", f"|- ( {P} -> A e. Fin )"),
        ("fb", "simpr", "", f"|- ( {P} -> B e. Fin )"),
        ("fd0", "diffi", "", f"|- ( {AF} -> {DF} e. Fin )"),
        ("fd", "syl", "fa fd0", f"|- ( {P} -> {DF} e. Fin )"),
    ] + num("ra", "A", P, "fa", "RR") + num("rb", "B", P, "fb", "RR")
    + num("rd", DF, P, "fd", "RR") + [
        ("l", "hashdifaddle", "", f"|- ( {P} -> {HA} <_ ( {HD} + {HB} ) )"),
        ("q", "lesubaddd", "ra rb rd", f"|- ( {P} -> ( ( {HA} - {HB} ) <_ "
         f"{HD} <-> {HA} <_ ( {HD} + {HB} ) ) )"),
        ("qed", "mpbird", "l q"),
    ],
)

DBA = "( B \\ A )"


def difcmp(label, lean, text, rel, lemma):
    """The sizes of the two differences compare like the sizes."""
    hab = f"( {HA} - {HI} )"
    hbb = f"( {HB} - {HI} )"
    return thm(
        label, lean, FC, text,
        P, f"( {HD} {rel} {H(DBA)} <-> {HA} {rel} {HB} )",
        FINS + num("ca", "A", P, "fa", "RR") + num("cb", "B", P, "fb", "RR")
        + num("ci", IN, P, "fi", "RR") + [
            ("d1", "hashdif", "", f"|- ( {AF} -> {HD} = {hab} )"),
            ("d1a", "adantr", "d1", f"|- ( {P} -> {HD} = {hab} )"),
            ("d2", "hashdif", "", f"|- ( B e. Fin -> {H(DBA)} = "
             f"( {HB} - {H('( B i^i A )')} ) )"),
            ("d2a", "adantl", "d2", f"|- ( {P} -> {H(DBA)} = "
             f"( {HB} - {H('( B i^i A )')} ) )"),
            ("i", "incom", "", f"|- ( B i^i A ) = {IN}"),
            ("i2", "fveq2i", "i", f"|- {H('( B i^i A )')} = {HI}"),
            ("i3", "oveq2i", "i2", f"|- ( {HB} - {H('( B i^i A )')} ) = "
             f"{hbb}"),
            ("d2b", "eqtrdi", "d2a i3", f"|- ( {P} -> {H(DBA)} = {hbb} )"),
            ("e", "breq12d" if rel != "=" else "eqeq12d", "d1a d2b",
             f"|- ( {P} -> ( {HD} {rel} {H(DBA)} <-> {hab} {rel} {hbb} ) )"),
        ] + (
            [("ca2", "recnd", "ca", f"|- ( {P} -> {HA} e. CC )"),
             ("cb2", "recnd", "cb", f"|- ( {P} -> {HB} e. CC )"),
             ("ci2", "recnd", "ci", f"|- ( {P} -> {HI} e. CC )"),
             ("c", lemma, "ca2 cb2 ci2", f"|- ( {P} -> ( {hab} = {hbb} <-> "
              f"{HA} = {HB} ) )"),
             ("qed", "bitrd", "e c")]
            if rel == "=" else
            [("c", lemma, "ca cb ci", f"|- ( {P} -> ( {HA} {rel} {HB} <-> "
              f"{hab} {rel} {hbb} ) )"),
             ("qed", "bitr4d", "e c")]
        ),
    )


hashdifeqb = difcmp(
    "hashdifeqb", "Finset.card__sdiff__eq__card__sdiff__iff",
    "Two finite sets have differences of the same size iff they have the "
    "same size.  Compare ~ hashdif .", "=", "subcan2ad")
hashdifleb = difcmp(
    "hashdifleb", "Finset.card__sdiff__le__card__sdiff__iff",
    "The difference of two finite sets is at most as large as the reverse "
    "difference iff the first set is at most as large as the second.",
    "<_", "lesub1d")
hashdifltb = difcmp(
    "hashdifltb", "Finset.card__sdiff__lt__card__sdiff__iff",
    "The difference of two finite sets is smaller than the reverse "
    "difference iff the first set is smaller than the second.",
    "<", "ltsub1d")

AS = "( A u. { B } )"
hashunsnel = thm(
    "hashunsnel", "Set.ncard__insert__of__mem", SC,
    "Adding an element that is already in a class does not change its "
    "size.  Compare ~ hashunsng .",
    "B e. A", f"{H(AS)} = {HA}",
    [
        ("s", "snssi", "", "|- ( B e. A -> { B } C_ A )"),
        ("e", "ssequn2", "", f"|- ( {{ B }} C_ A <-> {AS} = A )"),
        ("e2", "sylib", "s e"),
        ("qed", "fveq2d", "e2", f"|- ( B e. A -> {H(AS)} = {HA} )"),
    ],
)

SB = "{ B }"
hashunsnle = thm(
    "hashunsnle", "Finset.card__insert__le", FC,
    "Adding an element to a finite set increases its size by at most one.  "
    "Compare ~ hashunsng .",
    AF, f"{H(AS)} <_ ( {HA} + 1 )",
    [
        ("f", "snfi", "", f"|- {SB} e. Fin"),
        ("u0", "hashun2", "", f"|- ( ( {AF} /\\ {SB} e. Fin ) -> {H(AS)} <_ "
         f"( {HA} + {H(SB)} ) )"),
        ("u", "mpan2", "f u0"),
        ("uf0", "unfi", "", f"|- ( ( {AF} /\\ {SB} e. Fin ) -> {AS} e. Fin )"),
        ("uf", "mpan2", "f uf0"),
        ("fa", "id", "", f"|- ( {AF} -> {AF} )"),
        ("fs", "a1i", "f", f"|- ( {AF} -> {SB} e. Fin )"),
    ] + num("ru", AS, AF, "uf", "RR") + num("ra", "A", AF, "fa", "RR")
    + num("rs", SB, AF, "fs", "RR") + [
        ("r1", "1red", "", f"|- ( {AF} -> 1 e. RR )"),
        ("s1", "hashsnle1", "", f"|- {H(SB)} <_ 1"),
        ("s2", "a1i", "s1", f"|- ( {AF} -> {H(SB)} <_ 1 )"),
        ("l", "leadd2d", "rs r1 ra", f"|- ( {AF} -> ( {H(SB)} <_ 1 <-> "
         f"( {HA} + {H(SB)} ) <_ ( {HA} + 1 ) ) )"),
        ("l2", "mpbid", "s2 l"),
        ("rs2", "readdcld", "ra rs", f"|- ( {AF} -> ( {HA} + {H(SB)} ) "
         "e. RR )"),
        ("r12", "readdcld", "ra r1", f"|- ( {AF} -> ( {HA} + 1 ) e. RR )"),
        ("qed", "letrd", "ru rs2 r12 u l2"),
    ],
)

R = "( A e. Fin /\\ B e. V )"
IFU = f"if ( B e. A , {HA} , ( {HA} + 1 ) )"
hashunsnif = thm(
    "hashunsnif", "Finset.card__insert__eq__ite", FC,
    "The size of a finite set with one element added, by cases.  Compare "
    "~ hashunsng and ~ hashunsnel .",
    R, f"{H(AS)} = {IFU}",
    [
        ("a1", "hashunsnel", "", f"|- ( B e. A -> {H(AS)} = {HA} )"),
        ("a2", "iftrue", "", f"|- ( B e. A -> {IFU} = {HA} )"),
        ("a3", "eqtr4d", "a1 a2"),
        ("a4", "adantl", "a3", f"|- ( ( {R} /\\ B e. A ) -> {H(AS)} = "
         f"{IFU} )"),
        ("b1", "hashunsng", "", f"|- ( B e. V -> ( ( {AF} /\\ -. B e. A ) "
         f"-> {H(AS)} = ( {HA} + 1 ) ) )"),
        ("b2", "impcom", "b1", f"|- ( ( ( {AF} /\\ -. B e. A ) /\\ B e. V ) "
         f"-> {H(AS)} = ( {HA} + 1 ) )"),
        ("b3", "an32s", "b2", f"|- ( ( {R} /\\ -. B e. A ) -> {H(AS)} = "
         f"( {HA} + 1 ) )"),
        ("b4", "iffalse", "", f"|- ( -. B e. A -> {IFU} = ( {HA} + 1 ) )"),
        ("b5", "adantl", "b4", f"|- ( ( {R} /\\ -. B e. A ) -> {IFU} = "
         f"( {HA} + 1 ) )"),
        ("b6", "eqtr4d", "b3 b5"),
        ("qed", "pm2.61dan", "a4 b6"),
    ],
)

AE = "( A \\ { B } )"
S = "( A e. Fin /\\ B e. A )"
hashdifsnadd = thm(
    "hashdifsnadd", "Finset.card__erase__add__one", FC,
    "Removing an element from a finite set and adding one to the size "
    "gives back the size.  Compare ~ hashdifsn .",
    S, f"( {H(AE)} + 1 ) = {HA}",
    [
        ("fa", "simpl", "", f"|- ( {S} -> A e. Fin )"),
    ] + num("ca", "A", S, "fa") + [
        ("c1", "1cnd", "", f"|- ( {S} -> 1 e. CC )"),
        ("u", "hashdifsn", "", f"|- ( {S} -> {H(AE)} = ( {HA} - 1 ) )"),
        ("v", "oveq1d", "u", f"|- ( {S} -> ( {H(AE)} + 1 ) = "
         f"( ( {HA} - 1 ) + 1 ) )"),
        ("w", "npcand", "ca c1", f"|- ( {S} -> ( ( {HA} - 1 ) + 1 ) = "
         f"{HA} )"),
        ("qed", "eqtrd", "v w"),
    ],
)

hashdifsnge = thm(
    "hashdifsnge", "Finset.pred__card__le__card__erase", FC,
    "Removing a class from a finite set decreases its size by at most one.  "
    "Compare ~ hashdifsn .",
    AF, f"( {HA} - 1 ) <_ {H(AE)}",
    [
        ("f", "snfi", "", f"|- {SB} e. Fin"),
        ("t0", "hashsubdif", "", f"|- ( ( {AF} /\\ {SB} e. Fin ) -> "
         f"( {HA} - {H(SB)} ) <_ {H(AE)} )"),
        ("t", "mpan2", "f t0"),
        ("fa", "id", "", f"|- ( {AF} -> {AF} )"),
        ("fs", "a1i", "f", f"|- ( {AF} -> {SB} e. Fin )"),
        ("fd", "diffi", "", f"|- ( {AF} -> {AE} e. Fin )"),
    ] + num("ra", "A", AF, "fa", "RR") + num("rs", SB, AF, "fs", "RR")
    + num("rd", AE, AF, "fd", "RR") + [
        ("r1", "1red", "", f"|- ( {AF} -> 1 e. RR )"),
        ("s1", "hashsnle1", "", f"|- {H(SB)} <_ 1"),
        ("s2", "a1i", "s1", f"|- ( {AF} -> {H(SB)} <_ 1 )"),
        ("l", "lesub2d", "rs r1 ra", f"|- ( {AF} -> ( {H(SB)} <_ 1 <-> "
         f"( {HA} - 1 ) <_ ( {HA} - {H(SB)} ) ) )"),
        ("l2", "mpbid", "s2 l"),
        ("x1", "resubcld", "ra r1", f"|- ( {AF} -> ( {HA} - 1 ) e. RR )"),
        ("x2", "resubcld", "ra rs", f"|- ( {AF} -> ( {HA} - {H(SB)} ) "
         "e. RR )"),
        ("qed", "letrd", "x1 x2 rd l2 t"),
    ],
)

IFD = f"if ( B e. A , ( {HA} - 1 ) , {HA} )"
hashdifsnif = thm(
    "hashdifsnif", "Finset.card__erase__eq__ite", FC,
    "The size of a finite set with one class removed, by cases.  Compare "
    "~ hashdifsn .",
    AF, f"{H(AE)} = {IFD}",
    [
        ("a1", "hashdifsn", "", f"|- ( {S} -> {H(AE)} = ( {HA} - 1 ) )"),
        ("a2", "iftrue", "", f"|- ( B e. A -> {IFD} = ( {HA} - 1 ) )"),
        ("a3", "adantl", "a2", f"|- ( {S} -> {IFD} = ( {HA} - 1 ) )"),
        ("a4", "eqtr4d", "a1 a3"),
        ("b1", "difsn", "", f"|- ( -. B e. A -> {AE} = A )"),
        ("b2", "fveq2d", "b1", f"|- ( -. B e. A -> {H(AE)} = {HA} )"),
        ("b3", "iffalse", "", f"|- ( -. B e. A -> {IFD} = {HA} )"),
        ("b4", "eqtr4d", "b2 b3"),
        ("b5", "adantl", "b4", f"|- ( ( {AF} /\\ -. B e. A ) -> {H(AE)} = "
         f"{IFD} )"),
        ("qed", "pm2.61dan", "a4 b5"),
    ],
)

HV = H("V")
EE = "E. a e. V E. b e. V a =/= b"
VW = "V e. W"
hashgt12elb = thm(
    "hashgt12elb", "Finset.one__lt__card", FC,
    "A class has more than one element iff it contains two different "
    "elements.  Compare ~ hashgt12el and ~ hashge2el2difb .",
    VW, f"( 1 < {HV} <-> {EE} )",
    [
        ("f", "hashgt12el", "", f"|- ( ( {VW} /\\ 1 < {HV} ) -> {EE} )"),
        ("g1", "hashge2el2difr", "", f"|- ( ( {VW} /\\ {EE} ) -> "
         f"2 <_ {HV} )"),
        ("x1", "1xr", "", "|- 1 e. RR*"),
        ("x1a", "a1i", "x1", f"|- ( ( {VW} /\\ {EE} ) -> 1 e. RR* )"),
        ("x2", "2re", "", "|- 2 e. RR"),
        ("x2b", "rexri", "x2", "|- 2 e. RR*"),
        ("x2c", "a1i", "x2b", f"|- ( ( {VW} /\\ {EE} ) -> 2 e. RR* )"),
        ("x3", "hashxrcl", "", f"|- ( {VW} -> {HV} e. RR* )"),
        ("x3a", "adantr", "x3", f"|- ( ( {VW} /\\ {EE} ) -> {HV} e. RR* )"),
        ("l", "1lt2", "", "|- 1 < 2"),
        ("la", "a1i", "l", f"|- ( ( {VW} /\\ {EE} ) -> 1 < 2 )"),
        ("g", "xrltletrd", "x1a x2c x3a la g1"),
        ("qed", "impbida", "f g"),
    ],
    dv=["$d a b V $.", "$d a b W $."],
)

AA = "A. a e. V A. b e. V a = b"
hashle1ral = thm(
    "hashle1ral", "Finset.card__le__one", FC,
    "A class has at most one element iff any two of its elements are "
    "equal.  Compare ~ hashgt12elb and ~ hash1snb .",
    VW, f"( {HV} <_ 1 <-> {AA} )",
    [
        ("x3", "hashxrcl", "", f"|- ( {VW} -> {HV} e. RR* )"),
        ("x1", "1xr", "", "|- 1 e. RR*"),
        ("x1a", "a1i", "x1", f"|- ( {VW} -> 1 e. RR* )"),
        ("n", "xrlenltd", "x3 x1a", f"|- ( {VW} -> ( {HV} <_ 1 <-> "
         f"-. 1 < {HV} ) )"),
        ("g", "hashgt12elb", "", f"|- ( {VW} -> ( 1 < {HV} <-> {EE} ) )"),
        ("g2", "notbid", "g", f"|- ( {VW} -> ( -. 1 < {HV} <-> -. {EE} ) )"),
        ("r1", "nne", "", "|- ( -. a =/= b <-> a = b )"),
        ("r2", "2ralbii", "r1", "|- ( A. a e. V A. b e. V -. a =/= b <-> "
         f"{AA} )"),
        ("r3", "ralnex2", "", "|- ( A. a e. V A. b e. V -. a =/= b <-> "
         f"-. {EE} )"),
        ("r4", "bitr3i", "r3 r2"),
        ("b", "bitrd", "n g2"),
        ("qed", "bitrdi", "b r4"),
    ],
    dv=["$d a b V $.", "$d a b W $."],
)

IM = '( F " A )'
hashimale = thm(
    "hashimale", "Set.encard__image__le", SC,
    "The image of a set under a function is at most as large as the set.  "
    "Compare ~ imadomg .",
    "( A e. V /\\ Fun F )", f"{H(IM)} <_ {HA}",
    [
        ("d", "imadomg", "", f"|- ( A e. V -> ( Fun F -> {IM} ~<_ A ) )"),
        ("d2", "imp", "d"),
        ("h", "hashdomi", "", f"|- ( {IM} ~<_ A -> {H(IM)} <_ {HA} )"),
        ("qed", "syl", "d2 h"),
    ],
)

hashfole = thm(
    "hashfole", "Fintype.card__le__of__surjective", TC,
    "The codomain of a function onto from a finite set is at most as large "
    "as the domain.  Compare ~ fodomfi and ~ hashf1dmcdm .",
    "( A e. Fin /\\ F : A -onto-> B )", f"{HB} <_ {HA}",
    [
        ("d", "fodomfi", "", "|- ( ( A e. Fin /\\ F : A -onto-> B ) -> "
         "B ~<_ A )"),
        ("h", "hashdomi", "", f"|- ( B ~<_ A -> {HB} <_ {HA} )"),
        ("qed", "syl", "d h"),
    ],
)

T = "( Fun F /\\ A C_ dom F /\\ A e. Fin )"
RA = "( F |` A )"
FO = f"{RA} : A -onto-> {IM}"
F1O = f"{RA} : A -1-1-onto-> {IM}"
CN = f"Fun `' {RA}"
EQ = f"{H(IM)} = {HA}"
hashimaeqb = thm(
    "hashimaeqb", "Set.ncard__image__iff", SC,
    "The image of a finite set under a function has the same size as the "
    "set iff the function is one-to-one on it.  Compare ~ hashimale .",
    T, f"( {EQ} <-> {CN} )",
    [
        ("fo0", "fores", "", f"|- ( ( Fun F /\\ A C_ dom F ) -> {FO} )"),
        ("fo", "3adant3", "fo0", f"|- ( {T} -> {FO} )"),
        ("af", "simp3", "", f"|- ( {T} -> A e. Fin )"),
        ("imf0", "imafi", "", f"|- ( ( Fun F /\\ A e. Fin ) -> {IM} e. Fin )"),
        ("imf", "3adant2", "imf0", f"|- ( {T} -> {IM} e. Fin )"),
        ("en0", "hashen", "", f"|- ( ( A e. Fin /\\ {IM} e. Fin ) -> "
         f"( {HA} = {H(IM)} <-> A ~~ {IM} ) )"),
        ("en1", "syl2anc", "af imf en0"),
        ("en3", "adantr", "en1", f"|- ( ( {T} /\\ {EQ} ) -> "
         f"( {HA} = {H(IM)} <-> A ~~ {IM} ) )"),
        ("ec", "simpr", "", f"|- ( ( {T} /\\ {EQ} ) -> {EQ} )"),
        ("ec2", "eqcomd", "ec", f"|- ( ( {T} /\\ {EQ} ) -> "
         f"{HA} = {H(IM)} )"),
        ("en4", "mpbid", "ec2 en3"),
        ("fo1", "adantr", "fo", f"|- ( ( {T} /\\ {EQ} ) -> {FO} )"),
        ("imf1", "adantr", "imf", f"|- ( ( {T} /\\ {EQ} ) -> {IM} e. Fin )"),
        ("f1o0", "fofinf1o", "", f"|- ( ( {FO} /\\ A ~~ {IM} /\\ "
         f"{IM} e. Fin ) -> {F1O} )"),
        ("f1o", "syl3anc", "fo1 en4 imf1 f1o0"),
        ("d0", "dff1o3", "", f"|- ( {F1O} <-> ( {FO} /\\ {CN} ) )"),
        ("d1", "simprbi", "d0", f"|- ( {F1O} -> {CN} )"),
        ("fw", "syl", "f1o d1"),
        ("bfo", "adantr", "fo", f"|- ( ( {T} /\\ {CN} ) -> {FO} )"),
        ("bcn", "simpr", "", f"|- ( ( {T} /\\ {CN} ) -> {CN} )"),
        ("bf1o", "sylanbrc", "bfo bcn d0"),
        ("baf", "adantr", "af", f"|- ( ( {T} /\\ {CN} ) -> A e. Fin )"),
        ("ben0", "f1oeng", "", f"|- ( ( A e. Fin /\\ {F1O} ) -> "
         f"A ~~ {IM} )"),
        ("ben", "syl2anc", "baf bf1o ben0"),
        ("bh0", "hasheni", "", f"|- ( A ~~ {IM} -> {HA} = {H(IM)} )"),
        ("bh", "syl", "ben bh0"),
        ("bw", "eqcomd", "bh"),
        ("qed", "impbida", "fw bw"),
    ],
)

R1 = "{ x e. A | ph }"
R2 = "{ x e. A | -. ph }"
RU = f"( {R1} u. {R2} )"
hashrabxm = thm(
    "hashrabxm", "Finset.card__filter__add__card__filter__not", FC,
    "A finite set splits into the elements where a property holds and those "
    "where it fails.  Compare ~ rabxm .",
    AF, f"( {H(R1)} + {H(R2)} ) = {HA}",
    [
        ("r1", "rabfi", "", f"|- ( {AF} -> {R1} e. Fin )"),
        ("r2", "rabfi", "", f"|- ( {AF} -> {R2} e. Fin )"),
        ("dj", "rabnc", "", f"|- ( {R1} i^i {R2} ) = (/)"),
        ("dj2", "a1i", "dj", f"|- ( {AF} -> ( {R1} i^i {R2} ) = (/) )"),
        ("u0", "hashun", "", f"|- ( ( {R1} e. Fin /\\ {R2} e. Fin /\\ "
         f"( {R1} i^i {R2} ) = (/) ) -> {H(RU)} = ( {H(R1)} + {H(R2)} ) )"),
        ("u", "syl3anc", "r1 r2 dj2 u0"),
        ("x", "rabxm", "", f"|- A = {RU}"),
        ("x2", "fveq2i", "x", f"|- {HA} = {H(RU)}"),
        ("x3", "eqcomi", "x2", f"|- {H(RU)} = {HA}"),
        ("qed", "eqtr3di", "u x3"),
    ],
    dv=["$d x A $."],
)

LT = f"( A e. V /\\ {HA} < {HB} )"
SS = "( A e. V /\\ B C_ A )"
hashltdifn0 = thm(
    "hashltdifn0", "Finset.sdiff__nonempty__of__card__lt__card", FC,
    "If a set is smaller than another class, some element of the class is "
    "not in the set.  Compare ~ hashss .",
    LT, f"{DBA} =/= (/)",
    [
        ("s", "hashss", "", f"|- ( {SS} -> {HB} <_ {HA} )"),
        ("e0", "ssexg", "", "|- ( ( B C_ A /\\ A e. V ) -> B e. _V )"),
        ("e1", "ancoms", "e0", f"|- ( {SS} -> B e. _V )"),
        ("e2", "hashxrcl", "", f"|- ( B e. _V -> {HB} e. RR* )"),
        ("e3", "syl", "e1 e2"),
        ("a0", "hashxrcl", "", f"|- ( A e. V -> {HA} e. RR* )"),
        ("a1", "adantr", "a0", f"|- ( {SS} -> {HA} e. RR* )"),
        ("n", "xrlenltd", "e3 a1", f"|- ( {SS} -> ( {HB} <_ {HA} <-> "
         f"-. {HA} < {HB} ) )"),
        ("m", "mpbid", "s n"),
        ("m2", "ex", "m", f"|- ( A e. V -> ( B C_ A -> -. {HA} < {HB} ) )"),
        ("d", "ssdif0", "", f"|- ( B C_ A <-> {DBA} = (/) )"),
        ("m3", "biimtrrid", "d m2", f"|- ( A e. V -> ( {DBA} = (/) -> "
         f"-. {HA} < {HB} ) )"),
        ("m4", "con2d", "m3", f"|- ( A e. V -> ( {HA} < {HB} -> "
         f"-. {DBA} = (/) ) )"),
        ("m5", "imp", "m4"),
        ("qed", "neqned", "m5"),
    ],
)

U = f"( B e. Fin /\\ A C_ B /\\ {HB} <_ {HA} )"
hashsseqle = thm(
    "hashsseqle", "Finset.eq__of__subset__of__card__le", FC,
    "A subset of a finite set that is at least as large as the set is "
    "equal to it.  Compare ~ phphashd .",
    U, "A = B",
    [
        ("b", "simp1", "", f"|- ( {U} -> B e. Fin )"),
        ("s", "simp2", "", f"|- ( {U} -> A C_ B )"),
        ("l", "simp3", "", f"|- ( {U} -> {HB} <_ {HA} )"),
        ("s2", "hashss", "", f"|- ( ( B e. Fin /\\ A C_ B ) -> {HA} <_ {HB} )"),
        ("s3", "3adant3", "s2", f"|- ( {U} -> {HA} <_ {HB} )"),
        ("af0", "ssfi", "", "|- ( ( B e. Fin /\\ A C_ B ) -> A e. Fin )"),
        ("af", "3adant3", "af0", f"|- ( {U} -> A e. Fin )"),
    ] + num("ra", "A", U, "af", "RR") + num("rb", "B", U, "b", "RR") + [
        ("eq", "letri3d", "ra rb", f"|- ( {U} -> ( {HA} = {HB} <-> "
         f"( {HA} <_ {HB} /\\ {HB} <_ {HA} ) ) )"),
        ("eq2", "mpbir2and", "s3 l eq"),
        ("eq3", "eqcomd", "eq2", f"|- ( {U} -> {HB} = {HA} )"),
        ("p", "phphashd", "b s eq3", f"|- ( {U} -> B = A )"),
        ("qed", "eqcomd", "p"),
    ],
)

W2 = f"( B e. Fin /\\ {HB} <_ {HA} )"
hashsseqb = thm(
    "hashsseqb", "Finset.subset__iff__eq__of__card__le", FC,
    "A class is a subset of a finite set that is at most as large iff "
    "the two are equal.  Compare ~ hashsseqle .",
    W2, "( A C_ B <-> A = B )",
    [
        ("a", "hashsseqle", "", f"|- ( {U} -> A = B )"),
        ("a2", "3com23", "a", f"|- ( ( B e. Fin /\\ {HB} <_ {HA} /\\ "
         "A C_ B ) -> A = B )"),
        ("a3", "3expa", "a2"),
        ("e", "eqimss", "", "|- ( A = B -> A C_ B )"),
        ("e2", "adantl", "e", f"|- ( ( {W2} /\\ A = B ) -> A C_ B )"),
        ("qed", "impbida", "a3 e2"),
    ],
)

ALL = [
    hashuninadd, hashin3, hashssdifadd, hashdifinadd, hashdifadd,
    hashdifaddle, hashsubdif, hashdifeqb, hashdifleb, hashdifltb,
    hashunsnel, hashunsnle, hashunsnif, hashdifsnadd, hashdifsnge,
    hashdifsnif, hashgt12elb, hashle1ral, hashimale, hashfole, hashimaeqb,
    hashrabxm, hashltdifn0, hashsseqle, hashsseqb,
]
