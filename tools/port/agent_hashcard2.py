"""Sizes of finite sets, second pass (Mathlib.Data.Finset.Card)."""
AUTHOR = "opus"
FC = "Mathlib.Data.Finset.Card"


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


HA, HB, HC, HV = H("A"), H("B"), H("C"), H("V")
VW = "V e. W"
DIF = "( a =/= b /\\ a =/= c /\\ b =/= c )"
EX3 = f"E. a e. V E. b e. V E. c e. V {DIF}"
TP = "{ a , b , c }"
K = f"( ( ( ( {VW} /\\ a e. V ) /\\ b e. V ) /\\ c e. V ) /\\ {DIF} )"
K3 = f"( ( ( {VW} /\\ a e. V ) /\\ b e. V ) /\\ c e. V )"
K2 = f"( ( {VW} /\\ a e. V ) /\\ b e. V )"
K1 = f"( {VW} /\\ a e. V )"
GT = f"2 < {HV}"
hashgt2b = thm(
    "hashgt2b", "Finset.two__lt__card", FC,
    "A class has more than two elements iff it contains three different "
    "elements.  Compare ~ hashgt23el and ~ hashgt12elb .",
    VW, f"( {GT} <-> {EX3} )",
    [
        ("f0", "hashgt23el", "", f"|- ( ( {VW} /\\ {GT} ) -> {EX3} )"),
        ("f", "ex", "f0"),
        ("kw", "simp-4l", "", f"|- ( {K} -> {VW} )"),
        ("ka", "simp-4r", "", f"|- ( {K} -> a e. V )"),
        ("kb", "simpllr", "", f"|- ( {K} -> b e. V )"),
        ("kc", "simplr", "", f"|- ( {K} -> c e. V )"),
        ("kd", "simpr", "", f"|- ( {K} -> {DIF} )"),
        ("t0", "tpssi", "", f"|- ( ( a e. V /\\ b e. V /\\ c e. V ) -> "
         f"{TP} C_ V )"),
        ("t", "syl3anc", "ka kb kc t0"),
        ("s0", "hashss", "", f"|- ( ( {VW} /\\ {TP} C_ V ) -> "
         f"{H(TP)} <_ {HV} )"),
        ("s", "syl2anc", "kw t s0"),
        ("d1", "simp1d", "kd"),
        ("d2", "simp3d", "kd"),
        ("d3", "simp2d", "kd"),
        ("d4", "necomd", "d3"),
        ("d5", "3jca", "d1 d2 d4"),
        ("h0", "hashtpg", "", "|- ( ( a e. V /\\ b e. V /\\ c e. V ) -> "
         f"( ( a =/= b /\\ b =/= c /\\ c =/= a ) <-> {H(TP)} = 3 ) )"),
        ("h1", "syl3anc", "ka kb kc h0"),
        ("h2", "mpbid", "d5 h1"),
        ("h3", "eqbrtrrd", "h2 s"),
        ("x2", "2re", "", "|- 2 e. RR"),
        ("x2b", "rexri", "x2", "|- 2 e. RR*"),
        ("x2c", "a1i", "x2b", f"|- ( {K} -> 2 e. RR* )"),
        ("x3", "3re", "", "|- 3 e. RR"),
        ("x3b", "rexri", "x3", "|- 3 e. RR*"),
        ("x3c", "a1i", "x3b", f"|- ( {K} -> 3 e. RR* )"),
        ("xv0", "hashxrcl", "", f"|- ( {VW} -> {HV} e. RR* )"),
        ("xv", "syl", "kw xv0"),
        ("l0", "2lt3", "", "|- 2 < 3"),
        ("l", "a1i", "l0", f"|- ( {K} -> 2 < 3 )"),
        ("g", "xrltletrd", "x2c x3c xv l h3"),
        ("g1", "ex", "g", f"|- ( {K3} -> ( {DIF} -> {GT} ) )"),
        ("g2", "rexlimdva", "g1",
         f"|- ( {K2} -> ( E. c e. V {DIF} -> {GT} ) )"),
        ("g3", "rexlimdva", "g2",
         f"|- ( {K1} -> ( E. b e. V E. c e. V {DIF} -> {GT} ) )"),
        ("g4", "rexlimdva", "g3", f"|- ( {VW} -> ( {EX3} -> {GT} ) )"),
        ("qed", "impbid", "f g4"),
    ],
    dv=["$d a b c V $.", "$d a b c W $."],
)

hashle1sssn = thm(
    "hashle1sssn", "Finset.card__le__one__iff__subset__singleton", FC,
    "A class has at most one element iff it is included in a singleton.  "
    "Compare ~ hashle1ral and ~ moel .",
    VW, f"( {HV} <_ 1 <-> E. x V C_ {{ x }} )",
    [
        ("a", "hashle1ral", "", f"|- ( {VW} -> ( {HV} <_ 1 <-> "
         "A. a e. V A. b e. V a = b ) )"),
        ("b", "moel", "",
         "|- ( E* a a e. V <-> A. a e. V A. b e. V a = b )"),
        ("m", "dfmo", "",
         "|- ( E* a a e. V <-> E. x A. a ( a e. V -> a = x ) )"),
        ("s1", "velsn", "", "|- ( a e. { x } <-> a = x )"),
        ("s2", "imbi2i", "s1", "|- ( ( a e. V -> a e. { x } ) <-> "
         "( a e. V -> a = x ) )"),
        ("s3", "albii", "s2", "|- ( A. a ( a e. V -> a e. { x } ) <-> "
         "A. a ( a e. V -> a = x ) )"),
        ("s4", "df-ss", "", "|- ( V C_ { x } <-> "
         "A. a ( a e. V -> a e. { x } ) )"),
        ("s5", "bitri", "s4 s3"),
        ("s6", "exbii", "s5", "|- ( E. x V C_ { x } <-> "
         "E. x A. a ( a e. V -> a = x ) )"),
        ("c", "bitr4i", "m s6"),
        ("d", "bitr3i", "b c"),
        ("qed", "bitrdi", "a d"),
    ],
    dv=["$d a b x V $.", "$d a b x W $."],
)

IM = '( F " A )'
T3 = f"( A e. V /\\ Fun F /\\ B C_ {IM} )"
hashssimale = thm(
    "hashssimale", "Finset.card__le__card__of__surjOn", FC,
    "A class included in the image of a set under a function is at most as "
    "large as the set.  Compare ~ hashimale .",
    T3, f"{HB} <_ {HA}",
    [
        ("p", "3simpa", "", f"|- ( {T3} -> ( A e. V /\\ Fun F ) )"),
        ("q0", "hashimale", "", f"|- ( ( A e. V /\\ Fun F ) -> "
         f"{H(IM)} <_ {HA} )"),
        ("q", "syl", "p q0"),
        ("av", "simp1", "", f"|- ( {T3} -> A e. V )"),
        ("ff", "simp2", "", f"|- ( {T3} -> Fun F )"),
        ("bs", "simp3", "", f"|- ( {T3} -> B C_ {IM} )"),
        ("e0", "funimaexg", "", f"|- ( ( Fun F /\\ A e. V ) -> "
         f"{IM} e. _V )"),
        ("e", "syl2anc", "ff av e0"),
        ("r0", "hashss", "", f"|- ( ( {IM} e. _V /\\ B C_ {IM} ) -> "
         f"{HB} <_ {H(IM)} )"),
        ("r", "syl2anc", "e bs r0"),
        ("b0", "ssexg", "", f"|- ( ( B C_ {IM} /\\ {IM} e. _V ) -> "
         "B e. _V )"),
        ("bv", "syl2anc", "bs e b0"),
        ("xb0", "hashxrcl", "", f"|- ( B e. _V -> {HB} e. RR* )"),
        ("xb", "syl", "bv xb0"),
        ("xi0", "hashxrcl", "", f"|- ( {IM} e. _V -> {H(IM)} e. RR* )"),
        ("xi", "syl", "e xi0"),
        ("xa0", "hashxrcl", "", f"|- ( A e. V -> {HA} e. RR* )"),
        ("xa", "syl", "av xa0"),
        ("qed", "xrletrd", "xb xi xa r q"),
    ],
)

P = "( A e. Fin /\\ B e. Fin )"
DAB, DBA = H("( A \\ B )"), H("( B \\ A )")
IAB = H("( A i^i B )")
hashsub2dif = thm(
    "hashsub2dif", "Finset.card__sub__card__eq", FC,
    "The difference of the sizes of two finite sets is the difference of "
    "the sizes of their two set differences.  Compare ~ hashdifinadd .",
    P, f"( {HB} - {HA} ) = ( {DBA} - {DAB} )",
    [
        ("fa", "simpl", "", f"|- ( {P} -> A e. Fin )"),
        ("fb", "simpr", "", f"|- ( {P} -> B e. Fin )"),
        ("u0", "hashdifinadd", "", f"|- ( B e. Fin -> ( {DBA} + "
         f"{H('( B i^i A )')} ) = {HB} )"),
        ("i1", "incom", "", "|- ( B i^i A ) = ( A i^i B )"),
        ("i2", "fveq2i", "i1", f"|- {H('( B i^i A )')} = {IAB}"),
        ("i3", "oveq2i", "i2", f"|- ( {DBA} + {H('( B i^i A )')} ) = "
         f"( {DBA} + {IAB} )"),
        ("ua", "syl", "fb u0"),
        ("u", "eqtr3id", "i3 ua"),
        ("v0", "hashdifinadd", "", f"|- ( A e. Fin -> ( {DAB} + {IAB} ) = "
         f"{HA} )"),
        ("v", "syl", "fa v0"),
        ("w", "oveq12d", "u v", f"|- ( {P} -> ( ( {DBA} + {IAB} ) - "
         f"( {DAB} + {IAB} ) ) = ( {HB} - {HA} ) )"),
        ("fd1", "diffi", "", f"|- ( B e. Fin -> ( B \\ A ) e. Fin )"),
        ("fd", "syl", "fb fd1"),
        ("fe1", "diffi", "", f"|- ( A e. Fin -> ( A \\ B ) e. Fin )"),
        ("fe", "syl", "fa fe1"),
        ("fi1", "infi", "", f"|- ( A e. Fin -> ( A i^i B ) e. Fin )"),
        ("fi", "syl", "fa fi1"),
    ] + num("cd", "( B \\ A )", P, "fd") + num("ce", "( A \\ B )", P, "fe")
    + num("ci", "( A i^i B )", P, "fi") + [
        ("z0", "pnpcan2", "", f"|- ( ( {DBA} e. CC /\\ {DAB} e. CC /\\ "
         f"{IAB} e. CC ) -> ( ( {DBA} + {IAB} ) - ( {DAB} + {IAB} ) ) = "
         f"( {DBA} - {DAB} ) )"),
        ("z", "syl3anc", "cd ce ci z0"),
        ("qed", "eqtr3d", "w z"),
    ],
)

R = "{ x e. A | ph }"
AF = "A e. Fin"
Q = f"( {AF} /\\ {H(R)} = {HA} )"
hashrabeqb = thm(
    "hashrabeqb", "Finset.card__filter__eq__iff", FC,
    "The elements of a finite set satisfying a property are as many as the "
    "elements of the set iff all elements satisfy it.  Compare ~ rabid2 .",
    AF, f"( {H(R)} = {HA} <-> A. x e. A ph )",
    [
        ("f1", "simpl", "", f"|- ( {Q} -> {AF} )"),
        ("f2a", "ssrab2", "", f"|- {R} C_ A"),
        ("f2", "a1i", "f2a", f"|- ( {Q} -> {R} C_ A )"),
        ("f3a", "simpr", "", f"|- ( {Q} -> {H(R)} = {HA} )"),
        ("f3", "eqcomd", "f3a"),
        ("f4", "phphashd", "f1 f2 f3", f"|- ( {Q} -> A = {R} )"),
        ("r", "rabid2", "", f"|- ( A = {R} <-> A. x e. A ph )"),
        ("f5", "sylib", "f4 r"),
        ("f", "ex", "f5"),
        ("b1", "biimpri", "r"),
        ("b2", "fveq2d", "b1", f"|- ( A. x e. A ph -> {HA} = {H(R)} )"),
        ("b3", "eqcomd", "b2"),
        ("b", "a1i", "b3", f"|- ( {AF} -> ( A. x e. A ph -> "
         f"{H(R)} = {HA} ) )"),
        ("qed", "impbid", "f b"),
    ],
    dv=["$d x A $."],
)

hashrab0 = thm(
    "hashrab0", "Finset.card__filter__eq__zero__iff", FC,
    "No element of a set satisfies a property iff the class of elements "
    "satisfying it has size zero.  Compare ~ rabeq0 .",
    "A e. V", f"( {H(R)} = 0 <-> A. x e. A -. ph )",
    [
        ("e", "rabexg", "", f"|- ( A e. V -> {R} e. _V )"),
        ("h0", "hasheq0", "", f"|- ( {R} e. _V -> ( {H(R)} = 0 <-> "
         f"{R} = (/) ) )"),
        ("h", "syl", "e h0"),
        ("r", "rabeq0", "", f"|- ( {R} = (/) <-> A. x e. A -. ph )"),
        ("qed", "bitrdi", "h r"),
    ],
    dv=["$d x A $.", "$d x V $."],
)

S3 = "( A e. Fin /\\ B C_ A /\\ C C_ A )"
IBC = "( B i^i C )"
UBC = "( B u. C )"
ADD = f"( {HB} + {HC} )"
J = f"( {S3} /\\ {IBC} = (/) )"
hashinn0 = thm(
    "hashinn0", "Finset.inter__nonempty__of__card__lt__card__add__card", FC,
    "Two subsets of a finite set whose sizes add up to more than its size "
    "intersect.  Compare ~ hashun .",
    S3, f"( {HA} < {ADD} -> {IBC} =/= (/) )",
    [
        ("af", "simp1", "", f"|- ( {S3} -> A e. Fin )"),
        ("ba", "simp2", "", f"|- ( {S3} -> B C_ A )"),
        ("ca", "simp3", "", f"|- ( {S3} -> C C_ A )"),
        ("bf0", "ssfi", "", "|- ( ( A e. Fin /\\ B C_ A ) -> B e. Fin )"),
        ("bf", "syl2anc", "af ba bf0"),
        ("cf0", "ssfi", "", "|- ( ( A e. Fin /\\ C C_ A ) -> C e. Fin )"),
        ("cf", "syl2anc", "af ca cf0"),
        ("ua", "unssd", "ba ca", f"|- ( {S3} -> {UBC} C_ A )"),
        ("s0", "hashss", "", f"|- ( ( A e. Fin /\\ {UBC} C_ A ) -> "
         f"{H(UBC)} <_ {HA} )"),
        ("s", "syl2anc", "af ua s0"),
        ("js", "adantr", "s", f"|- ( {J} -> {H(UBC)} <_ {HA} )"),
        ("jb", "adantr", "bf", f"|- ( {J} -> B e. Fin )"),
        ("jc", "adantr", "cf", f"|- ( {J} -> C e. Fin )"),
        ("jd", "simpr", "", f"|- ( {J} -> {IBC} = (/) )"),
        ("u0", "hashun", "", f"|- ( ( B e. Fin /\\ C e. Fin /\\ "
         f"{IBC} = (/) ) -> {H(UBC)} = {ADD} )"),
        ("u", "syl3anc", "jb jc jd u0"),
        ("l", "eqbrtrrd", "u js"),
        ("ja", "adantr", "af", f"|- ( {J} -> A e. Fin )"),
    ] + num("rb", "B", J, "jb", "RR") + num("rc", "C", J, "jc", "RR")
    + num("ra", "A", J, "ja", "RR") + [
        ("rs", "readdcld", "rb rc", f"|- ( {J} -> {ADD} e. RR )"),
        ("n0", "lenltd", "rs ra", f"|- ( {J} -> ( {ADD} <_ {HA} <-> "
         f"-. {HA} < {ADD} ) )"),
        ("n", "mpbid", "l n0"),
        ("m", "ex", "n", f"|- ( {S3} -> ( {IBC} = (/) -> "
         f"-. {HA} < {ADD} ) )"),
        ("qed", "necon2ad", "m"),
    ],
)

ALL = [
    hashgt2b, hashle1sssn, hashssimale, hashsub2dif, hashrabeqb, hashrab0,
    hashinn0,
]
