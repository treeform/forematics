"""Four-point triangle inequalities for extended metrics, and eight points."""
AUTHOR = "opus"
PDEFS = "Mathlib.Topology.MetricSpace.Pseudo.Defs"
EDEFS = "Mathlib.Topology.EMetricSpace.Defs"
M = "D e. ( Met ` X )"
XM = "D e. ( *Met ` X )"
H4 = f"( {XM} /\\ ( A e. X /\\ B e. X ) /\\ ( C e. X /\\ E e. X ) )"
PT = {"A": "a", "B": "b", "C": "c", "E": "e"}


def d(x, y):
    """Returns the distance between two points."""
    return f"( {x} D {y} )"


def thm(label, lean, text, module, ante, concl, steps):
    """Packs one closed theorem without hypotheses."""
    return dict(
        label=label, lean=lean, module=module, text=text, hyps=[],
        concl=f"|- ( {ante} -> {concl} )", steps=steps,
    )


def xcl(name, x, y):
    """Returns steps proving that a distance is an extended real other
    than minus infinity, named name (the pair) and name + "r"."""
    fx, fy = PT[x], PT[y]
    return [
        (name + "r", "xmetcl", "", f"|- ( ( {XM} /\\ {x} e. X /\\ "
         f"{y} e. X ) -> {d(x, y)} e. RR* )"),
        (name + "c", "syl3anc", f"d {fx} {fy} {name}r"),
        (name + "g", "xmetge0", "", f"|- ( ( {XM} /\\ {x} e. X /\\ "
         f"{y} e. X ) -> 0 <_ {d(x, y)} )"),
        (name + "h", "syl3anc", f"d {fx} {fy} {name}g"),
        (name + "m", "ge0nemnf", "", f"|- ( ( {d(x, y)} e. RR* /\\ "
         f"0 <_ {d(x, y)} ) -> {d(x, y)} =/= -oo )"),
        (name + "n", "syl2anc", f"{name}c {name}h {name}m"),
        (name, "jca", f"{name}c {name}n"),
    ]


def xsym(name, x, y):
    """Returns steps for ( x D y ) = ( y D x )."""
    return [
        (name + "i", "xmetsym", "", f"|- ( ( {XM} /\\ {x} e. X /\\ "
         f"{y} e. X ) -> {d(x, y)} = {d(y, x)} )"),
        (name, "syl3anc", f"d {PT[x]} {PT[y]} {name}i"),
    ]


def xtri4(name, w, x, y, z):
    """Returns steps applying xmettri4 to four points."""
    return [
        (name + "i", "xmettri4", "", f"|- ( ( {XM} /\\ ( {w} e. X /\\ "
         f"{x} e. X ) /\\ ( {y} e. X /\\ {z} e. X ) ) -> {d(w, z)} <_ "
         f"( ( {d(w, x)} +e {d(x, y)} ) +e {d(y, z)} ) )"),
        (name, "syl122anc",
         f"d {PT[w]} {PT[x]} {PT[y]} {PT[z]} {name}i"),
    ]


P4 = [
    ("d", "simp1", "", f"|- ( {H4} -> {XM} )"),
    ("a", "simp2l", "", f"|- ( {H4} -> A e. X )"),
    ("b", "simp2r", "", f"|- ( {H4} -> B e. X )"),
    ("c", "simp3l", "", f"|- ( {H4} -> C e. X )"),
    ("e", "simp3r", "", f"|- ( {H4} -> E e. X )"),
]


def xtri(name, x, y, z):
    """Returns steps for ( x D y ) <_ ( ( x D z ) +e ( z D y ) )."""
    return [
        (name + "i", "xmettri", "", f"|- ( ( {XM} /\\ ( {x} e. X /\\ "
         f"{y} e. X /\\ {z} e. X ) ) -> {d(x, y)} <_ "
         f"( {d(x, z)} +e {d(z, y)} ) )"),
        (name, "syl13anc", f"d {PT[x]} {PT[y]} {PT[z]} {name}i"),
    ]


AB, BC, CE, AC, AE = d("A", "B"), d("B", "C"), d("C", "E"), d("A", "C"), \
    d("A", "E")
xmettri4 = thm(
    "xmettri4", "edist__triangle4",
    "Triangle inequality for four points in an extended metric space.  "
    "Compare ~ xmettri and ~ mettri4 .",
    EDEFS, H4, f"{AE} <_ ( ( {AB} +e {BC} ) +e {CE} )",
    P4 + xcl("ab", "A", "B") + xcl("bc", "B", "C") + xcl("ce", "C", "E")
    + xcl("ac", "A", "C") + xcl("ae", "A", "E")
    + xtri("t1", "A", "E", "C") + xtri("t2", "A", "C", "B")
    + [
        ("s1", "xaddcld", "abc bcc"),
        ("s2", "xaddcld", "acc cec"),
        ("s3", "xaddcld", "s1 cec"),
        ("li", "xleadd1a", "", f"|- ( ( ( {AC} e. RR* /\\ ( {AB} +e {BC} ) "
         f"e. RR* /\\ {CE} e. RR* ) /\\ {AC} <_ ( {AB} +e {BC} ) ) -> "
         f"( {AC} +e {CE} ) <_ ( ( {AB} +e {BC} ) +e {CE} ) )"),
        ("l", "syl31anc", "acc s1 cec t2 li"),
        ("qed", "xrletrd", "aec s2 s3 t1 l"),
    ],
)

CA, BE = d("C", "A"), d("B", "E")
xmettri4l = thm(
    "xmettri4l", None,
    "Triangle inequality for four points in an extended metric space, "
    "bounding the distance between two points by the distance between two "
    "others and the distances between corresponding points.  This is the "
    "extended metric form of ~ mettri4l , which corresponds to the theorem "
    "dist__triangle4__left in Lean's Mathlib "
    "(Mathlib.Topology.MetricSpace.Pseudo.Defs).",
    None, H4, f"{CE} <_ ( {AB} +e ( {AC} +e {BE} ) )",
    P4 + xtri4("t", "C", "A", "B", "E")
    + xcl("ca", "C", "A") + xcl("ab", "A", "B") + xcl("be", "B", "E")
    + xsym("y", "C", "A")
    + [
        ("e1i", "xaddcom", "", f"|- ( ( {CA} e. RR* /\\ {AB} e. RR* ) -> "
         f"( {CA} +e {AB} ) = ( {AB} +e {CA} ) )"),
        ("e1", "syl2anc", "cac abc e1i"),
        ("e2", "oveq1d", "e1", f"|- ( {H4} -> ( ( {CA} +e {AB} ) +e {BE} )"
         f" = ( ( {AB} +e {CA} ) +e {BE} ) )"),
        ("e3i", "xaddass", "", f"|- ( ( ( {AB} e. RR* /\\ {AB} =/= -oo ) "
         f"/\\ ( {CA} e. RR* /\\ {CA} =/= -oo ) /\\ ( {BE} e. RR* /\\ "
         f"{BE} =/= -oo ) ) -> ( ( {AB} +e {CA} ) +e {BE} ) = "
         f"( {AB} +e ( {CA} +e {BE} ) ) )"),
        ("e3", "syl3anc", "ab ca be e3i"),
        ("e4a", "oveq1d", "y", f"|- ( {H4} -> ( {CA} +e {BE} ) = "
         f"( {AC} +e {BE} ) )"),
        ("e4", "oveq2d", "e4a", f"|- ( {H4} -> ( {AB} +e ( {CA} +e {BE} ) )"
         f" = ( {AB} +e ( {AC} +e {BE} ) ) )"),
        ("e5", "eqtrd", "e2 e3"),
        ("e6", "eqtrd", "e5 e4"),
        ("qed", "breqtrd", "t e6"),
    ],
)

EB = d("E", "B")
xmettri4r = thm(
    "xmettri4r", None,
    "Triangle inequality for four points in an extended metric space, "
    "bounding the distance between two points by the distances to two "
    "other points and the distance between those.  This is the extended "
    "metric form of ~ mettri4r , which corresponds to the theorem "
    "dist__triangle4__right in Lean's Mathlib "
    "(Mathlib.Topology.MetricSpace.Pseudo.Defs).",
    None, H4, f"{AB} <_ ( ( {AC} +e {BE} ) +e {CE} )",
    P4 + xtri4("t", "A", "C", "E", "B")
    + xcl("ac", "A", "C") + xcl("ce", "C", "E") + xcl("eb", "E", "B")
    + xsym("y", "E", "B")
    + [
        ("e1i", "xaddass", "", f"|- ( ( ( {AC} e. RR* /\\ {AC} =/= -oo ) "
         f"/\\ ( {CE} e. RR* /\\ {CE} =/= -oo ) /\\ ( {EB} e. RR* /\\ "
         f"{EB} =/= -oo ) ) -> ( ( {AC} +e {CE} ) +e {EB} ) = "
         f"( {AC} +e ( {CE} +e {EB} ) ) )"),
        ("e1", "syl3anc", "ac ce eb e1i"),
        ("e2i", "xaddcom", "", f"|- ( ( {CE} e. RR* /\\ {EB} e. RR* ) -> "
         f"( {CE} +e {EB} ) = ( {EB} +e {CE} ) )"),
        ("e2a", "syl2anc", "cec ebc e2i"),
        ("e2", "oveq2d", "e2a", f"|- ( {H4} -> ( {AC} +e ( {CE} +e {EB} ) )"
         f" = ( {AC} +e ( {EB} +e {CE} ) ) )"),
        ("e3i", "xaddass", "", f"|- ( ( ( {AC} e. RR* /\\ {AC} =/= -oo ) "
         f"/\\ ( {EB} e. RR* /\\ {EB} =/= -oo ) /\\ ( {CE} e. RR* /\\ "
         f"{CE} =/= -oo ) ) -> ( ( {AC} +e {EB} ) +e {CE} ) = "
         f"( {AC} +e ( {EB} +e {CE} ) ) )"),
        ("e3", "syl3anc", "ac eb ce e3i"),
        ("e4a", "oveq2d", "y", f"|- ( {H4} -> ( {AC} +e {EB} ) = "
         f"( {AC} +e {BE} ) )"),
        ("e4", "oveq1d", "e4a", f"|- ( {H4} -> ( ( {AC} +e {EB} ) +e {CE} )"
         f" = ( ( {AC} +e {BE} ) +e {CE} ) )"),
        ("e5", "eqtrd", "e1 e2"),
        ("e6", "eqtr4d", "e5 e3"),
        ("e7", "eqtrd", "e6 e4"),
        ("qed", "breqtrd", "t e7"),
    ],
)

# Eight points a, ..., h of Mathlib are A, B, C, E, F, G, H, I here.
EIGHT = "ABCEFGHI"
HY8 = [("1", f"|- ( ph -> {M} )")] + [
    (str(i + 2), f"|- ( ph -> {p} e. X )") for i, p in enumerate(EIGHT)
]
HN = {p: str(i + 2) for i, p in enumerate(EIGHT)}


def rcl(x, y):
    """Returns steps proving that a distance is real."""
    n = f"r{x}{y}".lower()
    return [
        (n + "i", "metcl", "", f"|- ( ( {M} /\\ {x} e. X /\\ {y} e. X ) "
         f"-> {d(x, y)} e. RR )"),
        (n, "syl3anc", f"1 {HN[x]} {HN[y]} {n}i"),
    ]


def tri4d(name, w, x, y, z):
    """Returns steps applying mettri4 to four points in deduction form."""
    return [
        (name + "i", "mettri4", "", f"|- ( ( {M} /\\ ( {w} e. X /\\ "
         f"{x} e. X ) /\\ ( {y} e. X /\\ {z} e. X ) ) -> {d(w, z)} <_ "
         f"( ( {d(w, x)} + {d(x, y)} ) + {d(y, z)} ) )"),
        (name, "syl122anc", f"1 {HN[w]} {HN[x]} {HN[y]} {HN[z]} {name}i"),
    ]


def plus(*terms):
    """Returns the left associated sum of the terms."""
    s = terms[0]
    for t in terms[1:]:
        s = f"( {s} + {t} )"
    return s


DS = [d(EIGHT[i], EIGHT[i + 1]) for i in range(7)]
mettri8 = dict(
    label="mettri8", lean="dist__triangle8", module=PDEFS,
    text="Triangle inequality for eight points in a metric space.  Compare "
    "~ mettri4 .",
    hyps=HY8,
    concl=f"|- ( ph -> {d('A', 'I')} <_ {plus(*DS)} )",
    steps=[s for x, y in ("AB", "BC", "CE", "EF", "FG", "GH", "HI", "AE",
                          "AG", "AI") for s in rcl(x, y)]
    + tri4d("t1", "A", "G", "H", "I")
    + tri4d("t2", "A", "E", "F", "G")
    + tri4d("t3", "A", "B", "C", "E")
    + [
        ("s3", "readdcld", "rab rbc"),
        ("s4", "readdcld", "s3 rce"),
        ("s5", "readdcld", "s4 ref"),
        ("s6", "readdcld", "s5 rfg"),
        ("s7", "readdcld", "s6 rgh"),
        ("s8", "readdcld", "s7 rhi"),
        ("u1", "readdcld", "rae ref"),
        ("u2", "readdcld", "u1 rfg"),
        ("u3", "readdcld", "rag rgh"),
        ("u4", "readdcld", "u3 rhi"),
        ("l1", "leadd1dd", "rae s4 ref t3"),
        ("l2", "leadd1dd", "u1 s5 rfg l1"),
        ("l3", "letrd", "rag u2 s6 t2 l2"),
        ("l4", "leadd1dd", "rag s6 rgh l3"),
        ("l5", "leadd1dd", "u3 s7 rhi l4"),
        ("qed", "letrd", "rai u4 s8 t1 l5"),
    ],
)

ALL = [xmettri4, xmettri4l, xmettri4r, mettri8]
