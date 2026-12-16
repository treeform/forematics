"""Basic distance facts in metric spaces, from Mathlib."""
AUTHOR = "opus"
PDEFS = "Mathlib.Topology.MetricSpace.Pseudo.Defs"
MDEFS = "Mathlib.Topology.MetricSpace.Defs"
M = "D e. ( Met ` X )"
XM = "D e. ( *Met ` X )"
H4 = f"( {M} /\\ ( A e. X /\\ B e. X ) /\\ ( C e. X /\\ E e. X ) )"
H3 = f"( {M} /\\ ( A e. X /\\ B e. X /\\ C e. X ) )"
X2 = f"( {XM} /\\ A e. X /\\ B e. X )"
M2 = f"( {M} /\\ A e. X /\\ B e. X )"


def d(x, y):
    """Returns the distance between two points."""
    return f"( {x} D {y} )"


def thm(label, lean, text, module, ante, concl, steps, dv=None):
    """Packs one closed theorem without hypotheses."""
    t = dict(
        label=label, lean=lean, module=module, text=text, hyps=[],
        concl=f"|- ( {ante} -> {concl} )", steps=steps,
    )
    if dv:
        t["dvlines"] = dv
    return t


def cl(name, ph, x, y, fx, fy):
    """Returns steps proving that a distance is real."""
    return [
        (name + "i", "metcl", "", f"|- ( ( {M} /\\ {x} e. X /\\ {y} e. X )"
         f" -> {d(x, y)} e. RR )"),
        (name, "syl3anc", f"d {fx} {fy} {name}i"),
    ]


def cc(name, ph, x, y, fx, fy):
    """Returns steps proving that a distance is complex."""
    return cl(name + "r", ph, x, y, fx, fy) + [(name, "recnd", name + "r")]


def tri(name, x, y, z, fx, fy, fz):
    """Returns steps for ( x D y ) <_ ( x D z ) + ( z D y )."""
    return [
        (name + "i", "mettri", "", f"|- ( ( {M} /\\ ( {x} e. X /\\ "
         f"{y} e. X /\\ {z} e. X ) ) -> {d(x, y)} <_ "
         f"( {d(x, z)} + {d(z, y)} ) )"),
        (name, "syl13anc", f"d {fx} {fy} {fz} {name}i"),
    ]


def sym(name, x, y, fx, fy):
    """Returns steps for ( x D y ) = ( y D x )."""
    return [
        (name + "i", "metsym", "", f"|- ( ( {M} /\\ {x} e. X /\\ {y} e. X )"
         f" -> {d(x, y)} = {d(y, x)} )"),
        (name, "syl3anc", f"d {fx} {fy} {name}i"),
    ]


P4 = [
    ("d", "simp1", "", f"|- ( {H4} -> {M} )"),
    ("a", "simp2l", "", f"|- ( {H4} -> A e. X )"),
    ("b", "simp2r", "", f"|- ( {H4} -> B e. X )"),
    ("c", "simp3l", "", f"|- ( {H4} -> C e. X )"),
    ("e", "simp3r", "", f"|- ( {H4} -> E e. X )"),
]
P3 = [
    ("d", "simpl", "", f"|- ( {H3} -> {M} )"),
    ("a", "simpr1", "", f"|- ( {H3} -> A e. X )"),
    ("b", "simpr2", "", f"|- ( {H3} -> B e. X )"),
    ("c", "simpr3", "", f"|- ( {H3} -> C e. X )"),
]

mettri4 = thm(
    "mettri4", "dist__triangle4",
    "Triangle inequality for four points in a metric space.  Compare "
    "~ mettri .",
    PDEFS, H4,
    f"{d('A', 'E')} <_ ( ( {d('A', 'B')} + {d('B', 'C')} ) + "
    f"{d('C', 'E')} )",
    P4 + cl("ab", H4, "A", "B", "a", "b") + cl("bc", H4, "B", "C", "b", "c")
    + cl("ce", H4, "C", "E", "c", "e") + cl("ac", H4, "A", "C", "a", "c")
    + cl("ae", H4, "A", "E", "a", "e")
    + tri("t1", "A", "E", "C", "a", "e", "c")
    + tri("t2", "A", "C", "B", "a", "c", "b")
    + [
        ("s1", "readdcld", "ab bc"),
        ("s2", "readdcld", "ac ce"),
        ("s3", "readdcld", "s1 ce"),
        ("l", "leadd1d", "ac s1 ce"),
        ("lt", "mpbid", "t2 l"),
        ("qed", "letrd", "ae s2 s3 t1 lt"),
    ],
)


def tri4(name, w, x, y, z, fw, fx, fy, fz):
    """Returns steps applying mettri4 to four points."""
    return [
        (name + "i", "mettri4", "", f"|- ( ( {M} /\\ ( {w} e. X /\\ "
         f"{x} e. X ) /\\ ( {y} e. X /\\ {z} e. X ) ) -> {d(w, z)} <_ "
         f"( ( {d(w, x)} + {d(x, y)} ) + {d(y, z)} ) )"),
        (name, "syl122anc", f"d {fw} {fx} {fy} {fz} {name}i"),
    ]


mettri4l = thm(
    "mettri4l", "dist__triangle4__left",
    "Triangle inequality for four points in a metric space, bounding the "
    "distance between two points by the distance between two others and "
    "the distances between corresponding points.  Compare ~ mettri4 .",
    PDEFS, H4,
    f"{d('C', 'E')} <_ ( {d('A', 'B')} + ( {d('A', 'C')} + "
    f"{d('B', 'E')} ) )",
    P4 + tri4("t", "C", "A", "B", "E", "c", "a", "b", "e")
    + cc("ca", H4, "C", "A", "c", "a") + cc("ab", H4, "A", "B", "a", "b")
    + cc("be", H4, "B", "E", "b", "e")
    + sym("y", "C", "A", "c", "a")
    + [
        ("e1", "addassd", "ca ab be"),
        ("e2", "add12d", "ca ab be"),
        ("e3a", "oveq1d", "y",
         f"|- ( {H4} -> ( {d('C', 'A')} + {d('B', 'E')} ) = "
         f"( {d('A', 'C')} + {d('B', 'E')} ) )"),
        ("e3", "oveq2d", "e3a",
         f"|- ( {H4} -> ( {d('A', 'B')} + ( {d('C', 'A')} + "
         f"{d('B', 'E')} ) ) = ( {d('A', 'B')} + ( {d('A', 'C')} + "
         f"{d('B', 'E')} ) ) )"),
        ("e4", "eqtrd", "e1 e2"),
        ("e5", "eqtrd", "e4 e3"),
        ("qed", "breqtrd", "t e5"),
    ],
)

mettri4r = thm(
    "mettri4r", "dist__triangle4__right",
    "Triangle inequality for four points in a metric space, bounding the "
    "distance between two points by the distances to two other points and "
    "the distance between those.  Compare ~ mettri4 .",
    PDEFS, H4,
    f"{d('A', 'B')} <_ ( ( {d('A', 'C')} + {d('B', 'E')} ) + "
    f"{d('C', 'E')} )",
    P4 + tri4("t", "A", "C", "E", "B", "a", "c", "e", "b")
    + cc("ac", H4, "A", "C", "a", "c") + cc("ce", H4, "C", "E", "c", "e")
    + cc("eb", H4, "E", "B", "e", "b")
    + sym("y", "E", "B", "e", "b")
    + [
        ("e1", "add32d", "ac ce eb"),
        ("e2a", "oveq2d", "y",
         f"|- ( {H4} -> ( {d('A', 'C')} + {d('E', 'B')} ) = "
         f"( {d('A', 'C')} + {d('B', 'E')} ) )"),
        ("e2", "oveq1d", "e2a",
         f"|- ( {H4} -> ( ( {d('A', 'C')} + {d('E', 'B')} ) + "
         f"{d('C', 'E')} ) = ( ( {d('A', 'C')} + {d('B', 'E')} ) + "
         f"{d('C', 'E')} ) )"),
        ("e3", "eqtrd", "e1 e2"),
        ("qed", "breqtrd", "t e3"),
    ],
)

AB = d("A", "B")

xmetle0 = thm(
    "xmetle0", "dist__le__zero",
    "The distance between two points of an extended metric space is at "
    "most zero iff the points are equal.  Compare ~ xmeteq0 .",
    MDEFS, X2, f"( {AB} <_ 0 <-> A = B )",
    [
        ("c", "xmetcl", "", f"|- ( {X2} -> {AB} e. RR* )"),
        ("g", "xmetge0", "", f"|- ( {X2} -> 0 <_ {AB} )"),
        ("q", "xmeteq0", "", f"|- ( {X2} -> ( {AB} = 0 <-> A = B ) )"),
        ("z", "0xr", ""),
        ("za", "a1i", "z", f"|- ( {X2} -> 0 e. RR* )"),
        ("t", "xrletri3", "", f"|- ( ( {AB} e. RR* /\\ 0 e. RR* ) -> "
         f"( {AB} = 0 <-> ( {AB} <_ 0 /\\ 0 <_ {AB} ) ) )"),
        ("ta", "syl2anc", "c za t"),
        ("b", "biantrud", "g", f"|- ( {X2} -> ( {AB} <_ 0 <-> "
         f"( {AB} <_ 0 /\\ 0 <_ {AB} ) ) )"),
        ("r", "bitr4d", "b ta"),
        ("qed", "bitrd", "r q"),
    ],
)


def tomet(label, lean, module, text, concl, xlabel):
    """Derives the metric form of an extended metric theorem."""
    return thm(
        label, lean, text, module, M2, concl,
        [
            ("m", "metxmet", "", f"|- ( {M} -> {XM} )"),
            ("x", xlabel, "", f"|- ( {X2} -> {concl} )"),
            ("qed", "syl3an1", "m x"),
        ],
    )


metle0 = tomet(
    "metle0", "dist__le__zero", MDEFS,
    "The distance between two points of a metric space is at most zero iff "
    "the points are equal.  Compare ~ meteq0 .",
    f"( {AB} <_ 0 <-> A = B )", "xmetle0",
)

xmetne0 = thm(
    "xmetne0", "dist__ne__zero",
    "The distance between two points of an extended metric space is "
    "nonzero iff the points are different.  Compare ~ xmeteq0 .",
    MDEFS, X2, f"( {AB} =/= 0 <-> A =/= B )",
    [
        ("q", "xmeteq0", "", f"|- ( {X2} -> ( {AB} = 0 <-> A = B ) )"),
        ("qed", "necon3bid", "q"),
    ],
)

metne0 = tomet(
    "metne0", "dist__ne__zero", MDEFS,
    "The distance between two points of a metric space is nonzero iff the "
    "points are different.  Compare ~ meteq0 .",
    f"( {AB} =/= 0 <-> A =/= B )", "xmetne0",
)

ALLX = f"A. x e. RR+ {AB} <_ x"
DVX = ["$d x A $.", "$d x B $.", "$d x D $.", "$d x X $."]

xmetalrple = thm(
    "xmetalrple", "eq__of__forall__dist__le",
    "Two points of an extended metric space are equal if their distance is "
    "at most every positive real.  Compare ~ xmetle0 .",
    MDEFS, X2, f"( {ALLX} -> A = B )",
    [
        ("c", "xmetcl", "", f"|- ( {X2} -> {AB} e. RR* )"),
        ("z", "0re", ""),
        ("za", "a1i", "z", f"|- ( {X2} -> 0 e. RR )"),
        ("x", "xralrple", "", f"|- ( ( {AB} e. RR* /\\ 0 e. RR ) -> "
         f"( {AB} <_ 0 <-> A. x e. RR+ {AB} <_ ( 0 + x ) ) )"),
        ("xa", "syl2anc", "c za x"),
        ("p", "rpcn", "", "|- ( x e. RR+ -> x e. CC )"),
        ("l", "addlid", "", "|- ( x e. CC -> ( 0 + x ) = x )"),
        ("pl", "syl", "p l"),
        ("br", "breq2d", "pl", f"|- ( x e. RR+ -> ( {AB} <_ ( 0 + x ) "
         f"<-> {AB} <_ x ) )"),
        ("rb", "ralbiia", "br"),
        ("y", "bitrdi", "xa rb"),
        ("e", "xmetle0", "", f"|- ( {X2} -> ( {AB} <_ 0 <-> A = B ) )"),
        ("f", "bitr3d", "y e"),
        ("qed", "biimpd", "f"),
    ],
    DVX,
)

metalrple = tomet(
    "metalrple", "eq__of__forall__dist__le", MDEFS,
    "Two points of a metric space are equal if their distance is at most "
    "every positive real.  Compare ~ metle0 .",
    f"( {ALLX} -> A = B )", "xmetalrple",
)
metalrple["dvlines"] = DVX

metabs = thm(
    "metabs", "abs__dist",
    "The absolute value of a distance in a metric space is the distance "
    "itself.  Compare ~ metge0 .",
    PDEFS, M2, f"( abs ` {AB} ) = {AB}",
    [
        ("c", "metcl", "", f"|- ( {M2} -> {AB} e. RR )"),
        ("g", "metge0", "", f"|- ( {M2} -> 0 <_ {AB} )"),
        ("qed", "absidd", "c g"),
    ],
)


def rtri(name, x, y, z, fx, fy, fz, ph=H3, fd="d"):
    """Returns steps for abs ( ( x D z ) - ( y D z ) ) <_ ( x D y )."""
    return [
        (name + "i", "metrtri", "", f"|- ( ( {M} /\\ ( {x} e. X /\\ "
         f"{y} e. X /\\ {z} e. X ) ) -> ( abs ` ( {d(x, z)} - {d(y, z)} ) )"
         f" <_ {d(x, y)} )"),
        (name, "syl13anc", f"{fd} {fx} {fy} {fz} {name}i"),
    ]


metrtri2 = thm(
    "metrtri2", "dist__dist__dist__le__right",
    "Reverse triangle inequality for the distances from a common first "
    "point.  Compare ~ metrtri .",
    PDEFS, H3,
    f"( abs ` ( {d('A', 'B')} - {d('A', 'C')} ) ) <_ {d('B', 'C')}",
    P3 + rtri("t", "B", "C", "A", "b", "c", "a")
    + [
        ("y1i", "metsym", "", f"|- ( ( {M} /\\ A e. X /\\ B e. X ) -> "
         f"{d('A', 'B')} = {d('B', 'A')} )"),
        ("y1", "syl3anc", "d a b y1i"),
        ("y2i", "metsym", "", f"|- ( ( {M} /\\ A e. X /\\ C e. X ) -> "
         f"{d('A', 'C')} = {d('C', 'A')} )"),
        ("y2", "syl3anc", "d a c y2i"),
        ("s", "oveq12d", "y1 y2",
         f"|- ( {H3} -> ( {d('A', 'B')} - {d('A', 'C')} ) = "
         f"( {d('B', 'A')} - {d('C', 'A')} ) )"),
        ("f", "fveq2d", "s",
         f"|- ( {H3} -> ( abs ` ( {d('A', 'B')} - {d('A', 'C')} ) ) = "
         f"( abs ` ( {d('B', 'A')} - {d('C', 'A')} ) ) )"),
        ("qed", "eqbrtrd", "f t"),
    ],
)


def absd(name, x, y):
    """Returns steps proving that abs ( x - y ) is real."""
    return [
        (name + "s", "resubcld", f"{x} {y}"),
        (name + "c", "recnd", name + "s"),
        (name, "abscld", name + "c"),
    ]


metrtri4 = thm(
    "metrtri4", "dist__dist__dist__le",
    "The distances between two pairs of points differ by at most the sum "
    "of the distances between corresponding points.  Compare ~ metrtri .",
    PDEFS, H4,
    f"( abs ` ( {d('A', 'B')} - {d('C', 'E')} ) ) <_ "
    f"( {d('A', 'C')} + {d('B', 'E')} )",
    P4 + cl("ab", H4, "A", "B", "a", "b") + cl("ce", H4, "C", "E", "c", "e")
    + cl("cb", H4, "C", "B", "c", "b") + cl("ac", H4, "A", "C", "a", "c")
    + cl("be", H4, "B", "E", "b", "e")
    + [
        ("t3i", "abs3dif", "", f"|- ( ( {d('A', 'B')} e. CC /\\ "
         f"{d('C', 'E')} e. CC /\\ {d('C', 'B')} e. CC ) -> ( abs ` "
         f"( {d('A', 'B')} - {d('C', 'E')} ) ) <_ ( ( abs ` "
         f"( {d('A', 'B')} - {d('C', 'B')} ) ) + ( abs ` "
         f"( {d('C', 'B')} - {d('C', 'E')} ) ) ) )"),
        ("abc", "recnd", "ab"),
        ("cec", "recnd", "ce"),
        ("cbc", "recnd", "cb"),
        ("t3", "syl3anc", "abc cec cbc t3i"),
        ("r1i", "metrtri", "", f"|- ( ( {M} /\\ ( A e. X /\\ C e. X /\\ "
         f"B e. X ) ) -> ( abs ` ( {d('A', 'B')} - {d('C', 'B')} ) ) <_ "
         f"{d('A', 'C')} )"),
        ("r1", "syl13anc", "d a c b r1i"),
        ("r2i", "metrtri2", "", f"|- ( ( {M} /\\ ( C e. X /\\ B e. X /\\ "
         f"E e. X ) ) -> ( abs ` ( {d('C', 'B')} - {d('C', 'E')} ) ) <_ "
         f"{d('B', 'E')} )"),
        ("r2", "syl13anc", "d c b e r2i"),
    ]
    + absd("u", "ab", "ce") + absd("v", "ab", "cb") + absd("w", "cb", "ce")
    + [
        ("vw", "readdcld", "v w"),
        ("acbe", "readdcld", "ac be"),
        ("le", "le2addd", "v w ac be r1 r2"),
        ("qed", "letrd", "u vw acbe t3 le"),
    ],
)

ALL = [
    mettri4, mettri4l, mettri4r, xmetle0, metle0, xmetne0, metne0,
    xmetalrple, metalrple, metabs, metrtri2, metrtri4,
]
