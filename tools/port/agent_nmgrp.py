"""Normed groups: norms, distances, balls and multiples, from Mathlib."""
AUTHOR = "opus"
GB = "Mathlib.Analysis.Normed.Group.Basic"
GU = "Mathlib.Analysis.Normed.Group.Uniform"
GI = "Mathlib.Analysis.Normed.Group.Int"
NAMES = {
    "x": "|- X = ( Base ` G )",
    "n": "|- N = ( norm ` G )",
    "z": "|- .0. = ( 0g ` G )",
    "m": "|- .- = ( -g ` G )",
    "p": "|- .+ = ( +g ` G )",
    "d": "|- D = ( dist ` G )",
    "r": "|- D = ( ( dist ` G ) |` ( X X. X ) )",
    "t": "|- .x. = ( .g ` G )",
}
NG = "G e. NrmGrp"
P2 = f"( {NG} /\\ A e. X )"
P3 = f"( {NG} /\\ A e. X /\\ B e. X )"
Q3 = f"( {NG} /\\ ( A e. X /\\ B e. X /\\ C e. X ) )"
NA, NB = "( N ` A )", "( N ` B )"
SM, AD, NM = "( -g ` G )", "( +g ` G )", "( norm ` G )"
Z0 = "( 0g ` G )"
EQ = {
    "ez": f"|- {Z0} = {Z0}",
    "em": f"|- {SM} = {SM}",
    "ep": f"|- {AD} = {AD}",
    "en": f"|- {NM} = {NM}",
    "ed": "|- ( dist ` G ) = ( dist ` G )",
    "ei": "|- ( invg ` G ) = ( invg ` G )",
}


def thm(label, lean, module, text, hyps, ante, concl, steps, dv=None,
        closed=True):
    """Packs one theorem; hyps is a string of short names."""
    hs = [("d" if c == "r" else c, NAMES[c]) for c in hyps.split()]
    out = dict(
        label=label, lean=lean, module=module, text=text, hyps=hs,
        concl=f"|- ( {ante} -> {concl} )" if closed else concl,
        steps=steps,
    )
    if dv:
        out["dvlines"] = dv
    return out


def eqids(*names):
    """Returns eqid steps for structure components not in the statement."""
    return [(n, "eqid", "", EQ[n]) for n in names]


def nm(a):
    """Returns the norm of an expression."""
    return f"( N ` {a} )"


def grp(ph, src="g"):
    """Returns a step proving that a normed group is a group."""
    return [
        ("gri", "ngpgrp", "", f"|- ( {NG} -> G e. Grp )"),
        ("gr", "syl", f"{src} gri"),
    ]


def ncl(name, ph, a, fg, fa, x="x", n="n"):
    """Returns steps proving that a norm is real."""
    return [
        (name + "i", "nmcl", f"{x} {n}", f"|- ( ( {NG} /\\ {a} e. X ) -> "
         f"( N ` {a} ) e. RR )"),
        (name, "syl2anc", f"{fg} {fa} {name}i"),
    ]


def op(name, lab, o, a, b, fg, fa, fb, hy):
    """Returns steps proving closure of a group operation."""
    return [
        (name + "i", lab, hy, f"|- ( ( G e. Grp /\\ {a} e. X /\\ {b} e. X ) "
         f"-> ( {a} {o} {b} ) e. X )"),
        (name, "syl3anc", f"{fg} {fa} {fb} {name}i"),
    ]


S2 = [("g", "simpl", "", f"|- ( {P2} -> {NG} )"),
      ("a", "simpr", "", f"|- ( {P2} -> A e. X )")]
S3 = [("g", "simp1", "", f"|- ( {P3} -> {NG} )"),
      ("a", "simp2", "", f"|- ( {P3} -> A e. X )"),
      ("b", "simp3", "", f"|- ( {P3} -> B e. X )")]

nm0ds = thm(
    "nm0ds", "dist__zero__left", GB,
    "The distance from zero to an element of a normed group is its norm.  "
    "Compare ~ nmval .",
    "n x z d", P2, f"( .0. D A ) = {NA}",
    S2 + grp(P2) + [
        ("xi", "ngpxms", "", f"|- ( {NG} -> G e. *MetSp )"),
        ("xm", "syl", "g xi"),
        ("zi", "grpidcl", "x z", "|- ( G e. Grp -> .0. e. X )"),
        ("z0", "syl", "gr zi"),
        ("si", "xmssym", "x d", "|- ( ( G e. *MetSp /\\ .0. e. X /\\ "
         "A e. X ) -> ( .0. D A ) = ( A D .0. ) )"),
        ("s", "syl3anc", "xm z0 a si"),
        ("vi", "nmval", "n x z d", f"|- ( A e. X -> {NA} = ( A D .0. ) )"),
        ("v", "syl", "a vi"),
        ("qed", "eqtr4d", "s v"),
    ],
)

nmle0 = thm(
    "nmle0", "norm__le__zero__iff", GB,
    "The norm of an element of a normed group is at most zero exactly when "
    "the element is zero.  Compare ~ nmeq0 .",
    "x n z", P2, f"( {NA} <_ 0 <-> A = .0. )",
    S2 + ncl("c", P2, "A", "g", "a") + [
        ("gei", "nmge0", "x n", f"|- ( {P2} -> 0 <_ {NA} )"),
        ("ge", "syl2anc", "g a gei"),
        ("zr", "0red", "", f"|- ( {P2} -> 0 e. RR )"),
        ("ti", "letri3", "", f"|- ( ( {NA} e. RR /\\ 0 e. RR ) -> "
         f"( {NA} = 0 <-> ( {NA} <_ 0 /\\ 0 <_ {NA} ) ) )"),
        ("t", "syl2anc", "c zr ti"),
        ("bt", "biantrud", "ge", f"|- ( {P2} -> ( {NA} <_ 0 <-> "
         f"( {NA} <_ 0 /\\ 0 <_ {NA} ) ) )"),
        ("e", "bitr4d", "bt t"),
        ("qi", "nmeq0", "x n z", f"|- ( {P2} -> ( {NA} = 0 <-> A = .0. ) )"),
        ("qed", "bitrd", "e qi"),
    ],
)

nmne0b = thm(
    "nmne0b", "norm__ne__zero__iff", GB,
    "The norm of an element of a normed group is nonzero exactly when the "
    "element is nonzero.  Compare ~ nmne0 and ~ nmgt0 .",
    "x n z", P2, f"( {NA} =/= 0 <-> A =/= .0. )",
    [
        ("qi", "nmeq0", "x n z", f"|- ( {P2} -> ( {NA} = 0 <-> A = .0. ) )"),
        ("qed", "necon3bid", "qi"),
    ],
)

AB = "( A .- B )"
SUBP = S3 + grp(P3) + op("s", "grpsubcl", ".-", "A", "B", "gr", "a", "b",
                         "x m") + eqids("ez") + [
    ("ri", "grpsubeq0", "x ez m", f"|- ( ( G e. Grp /\\ A e. X /\\ B e. X ) "
     f"-> ( {AB} = {Z0} <-> A = B ) )"),
    ("r", "syl3anc", "gr a b ri"),
]

nmsubeq0 = thm(
    "nmsubeq0", "norm__sub__eq__zero__iff", GB,
    "The norm of a difference in a normed group is zero exactly when the "
    "two elements are equal.  Compare ~ nmeq0 and ~ grpsubeq0 .",
    "x n m", P3, f"( {nm(AB)} = 0 <-> A = B )",
    SUBP + [
        ("qi", "nmeq0", "x n ez", f"|- ( ( {NG} /\\ {AB} e. X ) -> "
         f"( {nm(AB)} = 0 <-> {AB} = {Z0} ) )"),
        ("q", "syl2anc", "g s qi"),
        ("qed", "bitrd", "q r"),
    ],
)

nmsubgt0 = thm(
    "nmsubgt0", "norm__sub__pos__iff", GB,
    "The norm of a difference in a normed group is positive exactly when "
    "the two elements are different.  Compare ~ nmgt0 .",
    "x n m", P3, f"( 0 < {nm(AB)} <-> A =/= B )",
    SUBP + [
        ("ti", "nmgt0", "x n ez", f"|- ( ( {NG} /\\ {AB} e. X ) -> "
         f"( {AB} =/= {Z0} <-> 0 < {nm(AB)} ) )"),
        ("t", "syl2anc", "g s ti"),
        ("rn", "necon3bid", "r"),
        ("qed", "bitr3d", "t rn"),
    ],
)

ABP = "( A .+ B )"
ABC = f"( {ABP} .+ C )"

nmtri3 = thm(
    "nmtri3", "norm__add<HTML>&#8323;</HTML>__le", GB,
    "Triangle inequality for the norm of a sum of three elements of a "
    "normed group.  Compare ~ nmtri .",
    "x n p", Q3, f"{nm(ABC)} <_ ( ( {NA} + {NB} ) + ( N ` C ) )",
    [
        ("g", "simpl", "", f"|- ( {Q3} -> {NG} )"),
        ("a", "simpr1", "", f"|- ( {Q3} -> A e. X )"),
        ("b", "simpr2", "", f"|- ( {Q3} -> B e. X )"),
        ("c", "simpr3", "", f"|- ( {Q3} -> C e. X )"),
    ] + grp(Q3) + op("ab", "grpcl", ".+", "A", "B", "gr", "a", "b", "x p")
    + op("abc", "grpcl", ".+", ABP, "C", "gr", "ab", "c", "x p") + [
        ("t1i", "nmtri", "x n p", f"|- ( ( {NG} /\\ {ABP} e. X /\\ C e. X ) "
         f"-> {nm(ABC)} <_ ( {nm(ABP)} + ( N ` C ) ) )"),
        ("t1", "syl3anc", "g ab c t1i"),
        ("t2i", "nmtri", "x n p", f"|- ( {P3} -> {nm(ABP)} <_ "
         f"( {NA} + {NB} ) )"),
        ("t2", "syl3anc", "g a b t2i"),
    ] + ncl("nab", Q3, ABP, "g", "ab") + ncl("na", Q3, "A", "g", "a")
    + ncl("nb", Q3, "B", "g", "b") + ncl("nc", Q3, "C", "g", "c")
    + ncl("nabc", Q3, ABC, "g", "abc") + [
        ("nanb", "readdcld", "na nb"),
        ("s1", "readdcld", "nab nc"),
        ("s2", "readdcld", "nanb nc"),
        ("l1b", "leadd1d", "nab nanb nc"),
        ("l1", "mpbid", "t2 l1b"),
        ("qed", "letrd", "nabc s1 s2 t1 l1"),
    ],
)


def trile(label, lean, text, o, lab, tri, h):
    """Builds the triangle inequality with bounds on both norms."""
    hyps = [
        ("g", f"|- ( ph -> {NG} )"),
        ("a", "|- ( ph -> A e. X )"),
        ("b", "|- ( ph -> B e. X )"),
        ("r", "|- ( ph -> R e. RR )"),
        ("s", "|- ( ph -> S e. RR )"),
        ("1", f"|- ( ph -> {NA} <_ R )"),
        ("2", f"|- ( ph -> {NB} <_ S )"),
    ]
    e = f"( A {o} B )"
    return thm(
        label, lean, GB, text, f"x n {h}", "ph",
        f"|- ( ph -> {nm(e)} <_ ( R + S ) )",
        [
            ("ti", tri, f"x n {h}", f"|- ( {P3} -> {nm(e)} <_ "
             f"( {NA} + {NB} ) )"),
            ("t", "syl3anc", "g a b ti"),
        ] + grp("ph") + op("e", lab, o, "A", "B", "gr", "a", "b", f"x {h}")
        + ncl("ne", "ph", e, "g", "e") + ncl("na", "ph", "A", "g", "a")
        + ncl("nb", "ph", "B", "g", "b") + [
            ("nanb", "readdcld", "na nb"),
            ("rs", "readdcld", "r s"),
            ("l", "le2addd", "na nb r s 1 2"),
            ("qed", "letrd", "ne nanb rs t l"),
        ],
        closed=False,
    ) | {"hyps": [("x", NAMES["x"]), ("n", NAMES["n"]), (h, NAMES[h])]
         + hyps}


nmtrile = trile(
    "nmtrile", "norm__add__le__of__le",
    "Triangle inequality for the norm of a sum, with bounds on the norms "
    "of the terms.  Compare ~ nmtri .",
    ".+", "grpcl", "nmtri", "p",
)

nmmtrile = trile(
    "nmmtrile", "norm__sub__le__of__le",
    "Triangle inequality for the norm of a difference, with bounds on the "
    "norms of the terms.  Compare ~ nmmtri .",
    ".-", "grpsubcl", "nmmtri", "m",
)

nmlesub = thm(
    "nmlesub", "norm__le__norm__add__norm__sub'", GB,
    "The norm of an element of a normed group is at most the norm of a "
    "second element plus the norm of their difference.  Mathlib also calls "
    "this norm__le__insert' .  Compare ~ nmtri2 .",
    "x n m", P3, f"{NA} <_ ( {NB} + {nm(AB)} )",
    S3 + grp(P3) + eqids("ez") + [
        ("zi", "grpidcl", "x ez", f"|- ( G e. Grp -> {Z0} e. X )"),
        ("z", "syl", "gr zi"),
        ("ti", "nmtri2", "x n m", f"|- ( ( {NG} /\\ ( A e. X /\\ B e. X /\\ "
         f"{Z0} e. X ) ) -> {nm(f'( A .- {Z0} )')} <_ ( {nm(AB)} + "
         f"{nm(f'( B .- {Z0} )')} ) )"),
        ("t", "syl13anc", "g a b z ti"),
        ("e1i", "grpsubid1", "x ez m", f"|- ( ( G e. Grp /\\ A e. X ) -> "
         f"( A .- {Z0} ) = A )"),
        ("e1", "syl2anc", "gr a e1i"),
        ("e2i", "grpsubid1", "x ez m", f"|- ( ( G e. Grp /\\ B e. X ) -> "
         f"( B .- {Z0} ) = B )"),
        ("e2", "syl2anc", "gr b e2i"),
        ("f1", "fveq2d", "e1", f"|- ( {P3} -> {nm(f'( A .- {Z0} )')} = "
         f"{NA} )"),
        ("f2", "fveq2d", "e2", f"|- ( {P3} -> {nm(f'( B .- {Z0} )')} = "
         f"{NB} )"),
        ("o", "oveq2d", "f2", f"|- ( {P3} -> ( {nm(AB)} + "
         f"{nm(f'( B .- {Z0} )')} ) = ( {nm(AB)} + {NB} ) )"),
        ("t2", "3brtr3d", "t f1 o"),
    ] + op("s", "grpsubcl", ".-", "A", "B", "gr", "a", "b", "x m")
    + ncl("ns", P3, AB, "g", "s") + ncl("nb", P3, "B", "g", "b") + [
        ("nsc", "recnd", "ns"),
        ("nbc", "recnd", "nb"),
        ("cm", "addcomd", "nsc nbc"),
        ("qed", "breqtrd", "t2 cm"),
    ],
)

nmlesub2 = thm(
    "nmlesub2", "norm__le__norm__add__norm__sub", GB,
    "The norm of an element of a normed group is at most the norm of a "
    "second element plus the norm of their difference.  Mathlib also calls "
    "this norm__le__insert .  Compare ~ nmlesub .",
    "x n m", P3, f"{NB} <_ ( {NA} + {nm(AB)} )",
    S3 + [
        ("li", "nmlesub", "x n m", f"|- ( ( {NG} /\\ B e. X /\\ A e. X ) -> "
         f"{NB} <_ ( {NA} + {nm('( B .- A )')} ) )"),
        ("l", "syl3anc", "g b a li"),
        ("si", "nmsub", "x n m", f"|- ( ( {NG} /\\ B e. X /\\ A e. X ) -> "
         f"{nm('( B .- A )')} = {nm(AB)} )"),
        ("s", "syl3anc", "g b a si"),
        ("o", "oveq2d", "s", f"|- ( {P3} -> ( {NA} + {nm('( B .- A )')} ) = "
         f"( {NA} + {nm(AB)} ) )"),
        ("qed", "breqtrd", "l o"),
    ],
)

AB2 = f"( {ABP} {SM} B )"

nmleadd = thm(
    "nmleadd", "norm__le__add__norm__add", GB,
    "The norm of an element of a normed group is at most the norm of its "
    "sum with a second element plus the norm of the second element.  "
    "Compare ~ nmmtri .",
    "x n p", P3, f"{NA} <_ ( {nm(ABP)} + {NB} )",
    S3 + grp(P3) + eqids("em")
    + op("ab", "grpcl", ".+", "A", "B", "gr", "a", "b", "x p") + [
        ("ti", "nmmtri", "x n em", f"|- ( ( {NG} /\\ {ABP} e. X /\\ B e. X ) "
         f"-> {nm(AB2)} <_ ( {nm(ABP)} + {NB} ) )"),
        ("t", "syl3anc", "g ab b ti"),
        ("ei", "grppncan", "x p em", f"|- ( {P3.replace(NG, 'G e. Grp')} -> "
         f"{AB2} = A )"),
        ("e", "syl3anc", "gr a b ei"),
        ("f", "fveq2d", "e", f"|- ( {P3} -> {nm(AB2)} = {NA} )"),
        ("qed", "eqbrtrrd", "f t"),
    ],
)

B3 = f"( {NG} /\\ R e. RR* /\\ ( P e. X /\\ A e. X ) )"
BALL = "( P ( ball ` D ) R )"
RD = "( ( dist ` G ) |` ( X X. X ) )"


def met(src="g"):
    """Returns steps proving that the restricted distance is a metric."""
    return [
        ("mi", "ngpmet", "x d", f"|- ( {NG} -> D e. ( Met ` X ) )"),
        ("me", "syl", f"{src} mi"),
        ("xmi", "metxmet", "", "|- ( D e. ( Met ` X ) -> D e. ( *Met ` X ) )"),
        ("xm", "syl", "me xmi"),
    ]


def elball(label, lean, text, ds, res):
    """Builds membership in a ball through the norm of a difference."""
    return thm(
        label, lean, GB, text, "n x m r", B3,
        f"( A e. {BALL} <-> {nm(res)} < R )",
        [
            ("g", "simp1", "", f"|- ( {B3} -> {NG} )"),
            ("r", "simp2", "", f"|- ( {B3} -> R e. RR* )"),
            ("p", "simp3l", "", f"|- ( {B3} -> P e. X )"),
            ("a", "simp3r", "", f"|- ( {B3} -> A e. X )"),
        ] + met() + eqids("ed") + [
            ("ei", "elbl", "", f"|- ( ( D e. ( *Met ` X ) /\\ P e. X /\\ "
             f"R e. RR* ) -> ( A e. {BALL} <-> ( A e. X /\\ ( P D A ) < R ) "
             ") )"),
            ("e", "syl3anc", "xm p r ei"),
            ("bt", "biantrurd", "a", f"|- ( {B3} -> ( ( P D A ) < R <-> "
             "( A e. X /\\ ( P D A ) < R ) ) )"),
            ("e2", "bitr4d", "e bt"),
            ("o1", "oveqi", "d", f"|- ( P D A ) = ( P {RD} A )"),
            ("o2i", "ovres", "", f"|- ( ( P e. X /\\ A e. X ) -> "
             f"( P {RD} A ) = ( P ( dist ` G ) A ) )"),
            ("o2", "syl2anc", "p a o2i"),
            ("o3i", ds, "n x m ed", f"|- ( ( {NG} /\\ P e. X /\\ A e. X ) -> "
             f"( P ( dist ` G ) A ) = {nm(res)} )"),
            ("o3", "syl3anc", "g p a o3i"),
            ("o4", "eqtrd", "o2 o3"),
            ("o5", "eqtrid", "o1 o4"),
            ("bl", "breq1d", "o5", f"|- ( {B3} -> ( ( P D A ) < R <-> "
             f"{nm(res)} < R ) )"),
            ("qed", "bitrd", "e2 bl"),
        ],
    )


ngpelbl = elball(
    "ngpelbl", "mem__ball__iff__norm",
    "Membership in a ball of a normed group, in terms of the norm of a "
    "difference.  Compare ~ ngpocelbl .",
    "ngpdsr", "( A .- P )",
)

ngpelbl2 = elball(
    "ngpelbl2", "mem__ball__iff__norm'",
    "Membership in a ball of a normed group, in terms of the norm of a "
    "difference.  Compare ~ ngpelbl .",
    "ngpds", "( P .- A )",
)

B0 = f"( {NG} /\\ R e. RR* /\\ A e. X )"
A0 = f"( A {SM} .0. )"

ngpelbl0 = thm(
    "ngpelbl0", "mem__ball__zero__iff", GB,
    "Membership in a ball around zero of a normed group.  Compare "
    "~ ngpelbl .",
    "n x z r", B0, f"( A e. ( .0. ( ball ` D ) R ) <-> {NA} < R )",
    [
        ("g", "simp1", "", f"|- ( {B0} -> {NG} )"),
        ("r", "simp2", "", f"|- ( {B0} -> R e. RR* )"),
        ("a", "simp3", "", f"|- ( {B0} -> A e. X )"),
    ] + grp(B0) + eqids("em") + [
        ("zi", "grpidcl", "x z", "|- ( G e. Grp -> .0. e. X )"),
        ("z0", "syl", "gr zi"),
        ("ei", "ngpelbl", "n x em d", f"|- ( ( {NG} /\\ R e. RR* /\\ "
         f"( .0. e. X /\\ A e. X ) ) -> ( A e. ( .0. ( ball ` D ) R ) <-> "
         f"{nm(A0)} < R ) )"),
        ("e", "syl112anc", "g r z0 a ei"),
        ("si", "grpsubid1", "x z em", f"|- ( ( G e. Grp /\\ A e. X ) -> "
         f"{A0} = A )"),
        ("s", "syl2anc", "gr a si"),
        ("f", "fveq2d", "s", f"|- ( {B0} -> {nm(A0)} = {NA} )"),
        ("b", "breq1d", "f", f"|- ( {B0} -> ( {nm(A0)} < R <-> {NA} < R ) )"),
        ("qed", "bitrd", "e b"),
    ],
)

R0 = f"( {NG} /\\ R e. RR* )"
CX = f"( {R0} /\\ x e. X )"

ngpbl0 = thm(
    "ngpbl0", "ball__zero__eq", GB,
    "A ball around zero of a normed group is the set of elements of norm "
    "less than the radius.  Compare ~ ngpelbl0 .",
    "n x z r", R0,
    "( .0. ( ball ` D ) R ) = { x e. X | ( N ` x ) < R }",
    [
        ("g", "simpl", "", f"|- ( {R0} -> {NG} )"),
        ("r", "simpr", "", f"|- ( {R0} -> R e. RR* )"),
    ] + grp(R0) + met() + eqids("ed") + [
        ("zi", "grpidcl", "x z", "|- ( G e. Grp -> .0. e. X )"),
        ("z0", "syl", "gr zi"),
        ("bi", "blval", "", "|- ( ( D e. ( *Met ` X ) /\\ .0. e. X /\\ "
         "R e. RR* ) -> ( .0. ( ball ` D ) R ) = "
         "{ x e. X | ( .0. D x ) < R } )"),
        ("b", "syl3anc", "xm z0 r bi"),
        ("cg", "simpll", "", f"|- ( {CX} -> {NG} )"),
        ("cx", "simpr", "", f"|- ( {CX} -> x e. X )"),
        ("cz", "adantr", "z0", f"|- ( {CX} -> .0. e. X )"),
        ("o1", "oveqi", "d", f"|- ( .0. D x ) = ( .0. {RD} x )"),
        ("o2i", "ovres", "", f"|- ( ( .0. e. X /\\ x e. X ) -> "
         f"( .0. {RD} x ) = ( .0. ( dist ` G ) x ) )"),
        ("o2", "syl2anc", "cz cx o2i"),
        ("o3i", "nm0ds", "n x z ed", f"|- ( ( {NG} /\\ x e. X ) -> "
         "( .0. ( dist ` G ) x ) = ( N ` x ) )"),
        ("o3", "syl2anc", "cg cx o3i"),
        ("o4", "eqtrd", "o2 o3"),
        ("o5", "eqtrid", "o1 o4"),
        ("bl", "breq1d", "o5", f"|- ( {CX} -> ( ( .0. D x ) < R <-> "
         "( N ` x ) < R ) )"),
        ("rb", "rabbidva", "bl", f"|- ( {R0} -> "
         "{ x e. X | ( .0. D x ) < R } = { x e. X | ( N ` x ) < R } )"),
        ("qed", "eqtrd", "b rb"),
    ],
    ["$d x D $.", "$d x G $.", "$d x N $.", "$d x R $.", "$d x X $.",
     "$d x .0. $."],
)

L3 = f"( {NG} /\\ R e. RR /\\ ( P e. X /\\ A e. {BALL} ) )"
AP = f"( A {SM} P )"

nmltbl = thm(
    "nmltbl", "norm__lt__of__mem__ball", GB,
    "The norm of an element of a ball in a normed group is less than the "
    "norm of the center plus the radius.  Compare ~ ngpelbl .",
    "n x r", L3, f"{NA} < ( ( N ` P ) + R )",
    [
        ("g", "simp1", "", f"|- ( {L3} -> {NG} )"),
        ("r", "simp2", "", f"|- ( {L3} -> R e. RR )"),
        ("p", "simp3l", "", f"|- ( {L3} -> P e. X )"),
        ("ab", "simp3r", "", f"|- ( {L3} -> A e. {BALL} )"),
        ("rx", "rexrd", "r"),
    ] + grp(L3) + met() + eqids("em") + [
        ("ei", "elbl", "", f"|- ( ( D e. ( *Met ` X ) /\\ P e. X /\\ "
         f"R e. RR* ) -> ( A e. {BALL} <-> ( A e. X /\\ ( P D A ) < R ) ) )"),
        ("e", "syl3anc", "xm p rx ei"),
        ("ea", "mpbid", "ab e"),
        ("a", "simpld", "ea"),
        ("li", "ngpelbl", "n x em d", f"|- ( {B3} -> ( A e. {BALL} <-> "
         f"{nm(AP)} < R ) )"),
        ("l", "syl112anc", "g rx p a li"),
        ("lt", "mpbid", "ab l"),
        ("ui", "nmlesub", "x n em", f"|- ( ( {NG} /\\ A e. X /\\ P e. X ) -> "
         f"{NA} <_ ( ( N ` P ) + {nm(AP)} ) )"),
        ("u", "syl3anc", "g a p ui"),
    ] + op("s", "grpsubcl", SM, "A", "P", "gr", "a", "p", "x em")
    + ncl("na", L3, "A", "g", "a") + ncl("np", L3, "P", "g", "p")
    + ncl("ns", L3, AP, "g", "s") + [
        ("la", "ltadd2d", "ns r np"),
        ("lb", "mpbid", "lt la"),
        ("s1", "readdcld", "np ns"),
        ("s2", "readdcld", "np r"),
        ("qed", "lelttrd", "na s1 s2 u lb"),
    ],
)

H4 = ("( ( G e. NrmGrp /\\ G e. Abel ) /\\ ( A e. X /\\ B e. X ) /\\ "
      "( C e. X /\\ E e. X ) )")
CE = "( C .+ E )"
AC, BE = f"( A {SM} C )", f"( B {SM} E )"

ngpaddle = thm(
    "ngpaddle", "dist__add__add__le", GU,
    "The distance between two sums in an abelian normed group is at most "
    "the sum of the distances of the terms.  Compare ~ ngprcan and "
    "~ ngplcan .",
    "x p d", H4, f"( {ABP} D {CE} ) <_ ( ( A D C ) + ( B D E ) )",
    [
        ("g", "simp1l", "", f"|- ( {H4} -> {NG} )"),
        ("ab", "simp1r", "", f"|- ( {H4} -> G e. Abel )"),
        ("a", "simp2l", "", f"|- ( {H4} -> A e. X )"),
        ("b", "simp2r", "", f"|- ( {H4} -> B e. X )"),
        ("c", "simp3l", "", f"|- ( {H4} -> C e. X )"),
        ("e", "simp3r", "", f"|- ( {H4} -> E e. X )"),
    ] + grp(H4) + eqids("en", "em")
    + op("s1", "grpcl", ".+", "A", "B", "gr", "a", "b", "x p")
    + op("s2", "grpcl", ".+", "C", "E", "gr", "c", "e", "x p")
    + op("u1", "grpsubcl", SM, "A", "C", "gr", "a", "c", "x em")
    + op("u2", "grpsubcl", SM, "B", "E", "gr", "b", "e", "x em") + [
        ("d1i", "ngpds", "en x em d", f"|- ( ( {NG} /\\ {ABP} e. X /\\ "
         f"{CE} e. X ) -> ( {ABP} D {CE} ) = ( {NM} ` ( {ABP} {SM} {CE} ) ) "
         ")"),
        ("d1", "syl3anc", "g s1 s2 d1i"),
        ("c1i", "ablsub4", "x p em", f"|- ( ( G e. Abel /\\ ( A e. X /\\ "
         f"B e. X ) /\\ ( C e. X /\\ E e. X ) ) -> ( {ABP} {SM} {CE} ) = "
         f"( {AC} .+ {BE} ) )"),
        ("c1", "syl122anc", "ab a b c e c1i"),
        ("f", "fveq2d", "c1", f"|- ( {H4} -> ( {NM} ` ( {ABP} {SM} {CE} ) ) "
         f"= ( {NM} ` ( {AC} .+ {BE} ) ) )"),
        ("ti", "nmtri", "x en p", f"|- ( ( {NG} /\\ {AC} e. X /\\ {BE} e. X "
         f") -> ( {NM} ` ( {AC} .+ {BE} ) ) <_ ( ( {NM} ` {AC} ) + "
         f"( {NM} ` {BE} ) ) )"),
        ("t", "syl3anc", "g u1 u2 ti"),
        ("d2i", "ngpds", "en x em d", f"|- ( ( {NG} /\\ A e. X /\\ C e. X ) "
         f"-> ( A D C ) = ( {NM} ` {AC} ) )"),
        ("d2", "syl3anc", "g a c d2i"),
        ("d3i", "ngpds", "en x em d", f"|- ( ( {NG} /\\ B e. X /\\ E e. X ) "
         f"-> ( B D E ) = ( {NM} ` {BE} ) )"),
        ("d3", "syl3anc", "g b e d3i"),
        ("o", "oveq12d", "d2 d3", f"|- ( {H4} -> ( ( A D C ) + ( B D E ) ) "
         f"= ( ( {NM} ` {AC} ) + ( {NM} ` {BE} ) ) )"),
        ("e1", "eqtrd", "d1 f"),
        ("qed", "3brtr4d", "t e1 o"),
    ],
)

M3 = f"( {NG} /\\ M e. NN0 /\\ A e. X )"
PH = P2
TL = "( N ` ( x .x. A ) )"


def leq(tag, v):
    """Steps proving the substitution hypothesis for the value v."""
    return [
        (tag + "a", "oveq1", "", f"|- ( x = {v} -> ( x .x. A ) = "
         f"( {v} .x. A ) )"),
        (tag + "b", "fveq2d", tag + "a", f"|- ( x = {v} -> {TL} = "
         f"( N ` ( {v} .x. A ) ) )"),
        (tag + "c", "oveq1", "", f"|- ( x = {v} -> ( x x. {NA} ) = "
         f"( {v} x. {NA} ) )"),
        (tag, "breq12d", f"{tag}b {tag}c", f"|- ( x = {v} -> ( {TL} <_ "
         f"( x x. {NA} ) <-> ( N ` ( {v} .x. A ) ) <_ ( {v} x. {NA} ) ) )"),
    ]


YA, Y1A = "( y .x. A )", "( ( y + 1 ) .x. A )"
TH = f"{nm(YA)} <_ ( y x. {NA} )"
CS = f"( ( {PH} /\\ y e. NN0 ) /\\ {TH} )"
YAA = f"( {YA} {AD} A )"

nsbase = S2 + eqids("ez") + [
    ("b1i", "mulg0", "x ez t", f"|- ( A e. X -> ( 0 .x. A ) = {Z0} )"),
    ("b1", "syl", "a b1i"),
    ("b2", "fveq2d", "b1", f"|- ( {PH} -> ( N ` ( 0 .x. A ) ) = "
     f"( N ` {Z0} ) )"),
    ("b3i", "nm0", "n ez", f"|- ( {NG} -> ( N ` {Z0} ) = 0 )"),
    ("b3", "syl", "g b3i"),
    ("b4", "eqtrd", "b2 b3"),
] + ncl("na", PH, "A", "g", "a") + [
    ("nac", "recnd", "na"),
    ("b5", "mul02d", "nac"),
    ("b6", "0le0", "", "|- 0 <_ 0"),
    ("b7", "a1i", "b6", f"|- ( {PH} -> 0 <_ 0 )"),
    ("base", "3brtr4d", "b7 b4 b5"),
]

nsstep = [
    ("sp", "simpll", "", f"|- ( {CS} -> {PH} )"),
    ("sg", "syl", "sp g"),
    ("sa", "syl", "sp a"),
    ("sn", "simplr", "", f"|- ( {CS} -> y e. NN0 )"),
    ("st", "simpr", "", f"|- ( {CS} -> {TH} )"),
    ("sgri", "ngpgrp", "", f"|- ( {NG} -> G e. Grp )"),
    ("sgr", "syl", "sg sgri"),
    ("smi", "grpmnd", "", "|- ( G e. Grp -> G e. Mnd )"),
    ("sm", "syl", "sgr smi"),
] + eqids("ep") + [
    ("e1i", "mulgnn0p1", "x t ep", f"|- ( ( G e. Mnd /\\ y e. NN0 /\\ "
     f"A e. X ) -> {Y1A} = {YAA} )"),
    ("e1", "syl3anc", "sm sn sa e1i"),
    ("f1", "fveq2d", "e1", f"|- ( {CS} -> {nm(Y1A)} = {nm(YAA)} )"),
    ("yci", "mulgnn0cl", "x t", f"|- ( ( G e. Mnd /\\ y e. NN0 /\\ A e. X ) "
     f"-> {YA} e. X )"),
    ("yc", "syl3anc", "sm sn sa yci"),
    ("yaci", "grpcl", "x ep", f"|- ( ( G e. Grp /\\ {YA} e. X /\\ A e. X ) "
     f"-> {YAA} e. X )"),
    ("yac", "syl3anc", "sgr yc sa yaci"),
    ("t1i", "nmtri", "x n ep", f"|- ( ( {NG} /\\ {YA} e. X /\\ A e. X ) -> "
     f"{nm(YAA)} <_ ( {nm(YA)} + {NA} ) )"),
    ("t1", "syl3anc", "sg yc sa t1i"),
] + ncl("ny", CS, YA, "sg", "yc") + ncl("sna", CS, "A", "sg", "sa") + ncl(
    "nya", CS, YAA, "sg", "yac") + [
    ("yr", "nn0red", "sn"),
    ("yna", "remulcld", "yr sna"),
    ("l1", "leadd1d", "ny yna sna"),
    ("l2", "mpbid", "st l1"),
    ("s1", "readdcld", "ny sna"),
    ("s2", "readdcld", "yna sna"),
    ("m1", "letrd", "nya s1 s2 t1 l2"),
    ("yc2", "nn0cnd", "sn"),
    ("snc", "recnd", "sna"),
    ("ad", "adddirp1d", "yc2 snc"),
    ("step", "3brtr4d", "m1 f1 ad"),
]

nmmulgle = thm(
    "nmmulgle", "norm__nsmul__le", GB,
    "The norm of a nonnegative integer multiple in a normed group is at "
    "most the multiple of the norm.  The proof is by induction, see "
    "~ nn0indd .",
    "x n t", M3, f"( N ` ( M .x. A ) ) <_ ( M x. {NA} )",
    leq("h0", "0") + leq("hy", "y") + leq("h1", "( y + 1 )")
    + leq("hn", "M") + nsbase + nsstep + [
        ("ind", "nn0indd", "h0 hy h1 hn base step"),
        ("fg", "simp1", "", f"|- ( {M3} -> {NG} )"),
        ("fm", "simp2", "", f"|- ( {M3} -> M e. NN0 )"),
        ("fa", "simp3", "", f"|- ( {M3} -> A e. X )"),
        ("fp", "jca", "fg fa", f"|- ( {M3} -> {PH} )"),
        ("qed", "syl2anc", "fp fm ind"),
    ],
    [f"$d x y {v} $." for v in ("A", "G", "M", "N", "X", ".x.")],
)

Z3 = f"( {NG} /\\ M e. ZZ /\\ A e. X )"
AM = "( abs ` M )"
C1 = f"( {Z3} /\\ 0 <_ M )"
C2 = f"( {Z3} /\\ M <_ 0 )"
IA = "( ( invg ` G ) ` A )"
MA = "( M .x. A )"

nmmulgzle = thm(
    "nmmulgzle", "norm__zsmul__le", GI,
    "The norm of an integer multiple in a normed group is at most the "
    "absolute value of the integer times the norm.  Mathlib states this "
    "for abelian groups.  Compare ~ nmmulgle .",
    "x n t", Z3, f"( N ` {MA} ) <_ ( {AM} x. {NA} )",
    [
        ("g", "simp1", "", f"|- ( {Z3} -> {NG} )"),
        ("m", "simp2", "", f"|- ( {Z3} -> M e. ZZ )"),
        ("a", "simp3", "", f"|- ( {Z3} -> A e. X )"),
        ("mr", "zred", "m"),
        ("zr", "0red", "", f"|- ( {Z3} -> 0 e. RR )"),
    ] + grp(Z3) + eqids("ei") + [
        # Case 0 <_ M.
        ("pg", "adantr", "g", f"|- ( {C1} -> {NG} )"),
        ("pm", "adantr", "m", f"|- ( {C1} -> M e. ZZ )"),
        ("pa", "adantr", "a", f"|- ( {C1} -> A e. X )"),
        ("pr", "adantr", "mr", f"|- ( {C1} -> M e. RR )"),
        ("pz", "simpr", "", f"|- ( {C1} -> 0 <_ M )"),
        ("pni", "elnn0z", "", "|- ( M e. NN0 <-> ( M e. ZZ /\\ 0 <_ M ) )"),
        ("pn", "sylanbrc", "pm pz pni"),
        ("pli", "nmmulgle", "x n t", f"|- ( ( {NG} /\\ M e. NN0 /\\ A e. X ) "
         f"-> ( N ` {MA} ) <_ ( M x. {NA} ) )"),
        ("pl", "syl3anc", "pg pn pa pli"),
        ("pei", "absid", "", f"|- ( ( M e. RR /\\ 0 <_ M ) -> {AM} = M )"),
        ("pe", "syl2anc", "pr pz pei"),
        ("po", "oveq1d", "pe", f"|- ( {C1} -> ( {AM} x. {NA} ) = "
         f"( M x. {NA} ) )"),
        ("c1", "breqtrrd", "pl po"),
        # Case M <_ 0.
        ("ng", "adantr", "g", f"|- ( {C2} -> {NG} )"),
        ("nr", "adantr", "gr", f"|- ( {C2} -> G e. Grp )"),
        ("nm", "adantr", "m", f"|- ( {C2} -> M e. ZZ )"),
        ("na", "adantr", "a", f"|- ( {C2} -> A e. X )"),
        ("nh", "simpr", "", f"|- ( {C2} -> M <_ 0 )"),
        ("nei", "mulgabsinv", "x t ei", f"|- ( ( ( G e. Grp /\\ M e. ZZ /\\ "
         f"A e. X ) /\\ M <_ 0 ) -> {MA} = ( {AM} .x. {IA} ) )"),
        ("ne", "syl31anc", "nr nm na nh nei"),
        ("nf", "fveq2d", "ne", f"|- ( {C2} -> ( N ` {MA} ) = "
         f"( N ` ( {AM} .x. {IA} ) ) )"),
        ("nai", "nn0abscl", "", f"|- ( M e. ZZ -> {AM} e. NN0 )"),
        ("nab", "syl", "nm nai"),
        ("nii", "grpinvcl", "x ei", f"|- ( ( G e. Grp /\\ A e. X ) -> "
         f"{IA} e. X )"),
        ("ni", "syl2anc", "nr na nii"),
        ("nli", "nmmulgle", "x n t", f"|- ( ( {NG} /\\ {AM} e. NN0 /\\ "
         f"{IA} e. X ) -> ( N ` ( {AM} .x. {IA} ) ) <_ ( {AM} x. "
         f"( N ` {IA} ) ) )"),
        ("nl", "syl3anc", "ng nab ni nli"),
        ("nvi", "nminv", "x n ei", f"|- ( ( {NG} /\\ A e. X ) -> "
         f"( N ` {IA} ) = {NA} )"),
        ("nv", "syl2anc", "ng na nvi"),
        ("no", "oveq2d", "nv", f"|- ( {C2} -> ( {AM} x. ( N ` {IA} ) ) = "
         f"( {AM} x. {NA} ) )"),
        ("n1", "eqbrtrd", "nf nl"),
        ("c2", "breqtrd", "n1 no"),
        ("lti", "letric", "", "|- ( ( 0 e. RR /\\ M e. RR ) -> "
         "( 0 <_ M \\/ M <_ 0 ) )"),
        ("lt", "syl2anc", "zr mr lti"),
        ("qed", "mpjaodan", "c1 c2 lt"),
    ],
)

ALL = [
    nm0ds, nmle0, nmne0b, nmsubeq0, nmsubgt0, nmtri3, nmtrile, nmmtrile,
    nmlesub, nmlesub2, nmleadd, ngpelbl, ngpelbl2, ngpelbl0, ngpbl0, nmltbl,
    ngpaddle, nmmulgle, nmmulgzle,
]
