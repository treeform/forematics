"""Open covers, closed sets determining a topology and closed implication
sets, from Mathlib's Topology.Basic."""
AUTHOR = "opus"
TBAS = "Mathlib.Topology.Basic"
HX = ("1", "|- X = U. J")

C1 = ("( ( J e. Top /\\ A. x e. A B e. J /\\ U_ x e. A B = X ) /\\ "
      "S C_ X )")
R1 = "A. x e. A ( B i^i S ) e. J"
F1 = f"( {C1} /\\ S e. J )"
D1 = f"( {C1} /\\ {R1} )"
U1 = "U_ x e. A ( B i^i S )"
iunopnb = dict(
    label="iunopnb", lean="isOpen__iff__of__cover", module=TBAS,
    text="Given a family of open sets covering the base set, a subset is "
    "open iff its intersection with each member of the family is open.  "
    "Compare ~ iunopn .",
    hyps=[],
    concl=f"|- ( {C1} -> ( S e. J <-> {R1} ) )",
    dvlines=["$d x A $.", "$d x J $.", "$d x S $.", "$d x X $."],
    steps=[
        ("f1", "inopn", "", "|- ( ( J e. Top /\\ B e. J /\\ S e. J ) -> "
         "( B i^i S ) e. J )"),
        ("f2", "3com23", "f1"),
        ("f3", "3expa", "f2"),
        ("f4", "ex", "f3"),
        ("f5", "adantr", "f4", "|- ( ( ( J e. Top /\\ S e. J ) /\\ "
         "x e. A ) -> ( B e. J -> ( B i^i S ) e. J ) )"),
        ("f6", "ralimdva", "f5"),
        ("g", "simpll1", "", f"|- ( {F1} -> J e. Top )"),
        ("s", "simpr", "", f"|- ( {F1} -> S e. J )"),
        ("ab", "simpll2", "", f"|- ( {F1} -> A. x e. A B e. J )"),
        ("f7", "syl2anc", "g s f6"),
        ("f8", "mpd", "ab f7"),
        ("fwd", "ex", "f8"),
        ("j", "simpll1", "", f"|- ( {D1} -> J e. Top )"),
        ("r", "simpr", "", f"|- ( {D1} -> {R1} )"),
        ("o0", "iunopn", "", f"|- ( ( J e. Top /\\ {R1} ) -> {U1} e. J )"),
        ("o", "syl2anc", "j r o0"),
        ("e1", "iunin1", "", f"|- {U1} = ( U_ x e. A B i^i S )"),
        ("e2", "simpl3", "", f"|- ( {C1} -> U_ x e. A B = X )"),
        ("e3", "ineq1d", "e2", f"|- ( {C1} -> ( U_ x e. A B i^i S ) = "
         "( X i^i S ) )"),
        ("e4", "simpr", "", f"|- ( {C1} -> S C_ X )"),
        ("e5", "sseqin2", "", "|- ( S C_ X <-> ( X i^i S ) = S )"),
        ("e6", "sylib", "e4 e5"),
        ("e7", "eqtrd", "e3 e6"),
        ("e8", "eqtrid", "e1 e7"),
        ("e9", "adantr", "e8", f"|- ( {D1} -> {U1} = S )"),
        ("b1", "eqeltrrd", "e9 o"),
        ("bwd", "ex", "b1"),
        ("qed", "impbid", "fwd bwd"),
    ],
)

T2 = "( J e. ( TopOn ` X ) /\\ K e. ( TopOn ` X ) )"
EQ = "( Clsd ` J ) = ( Clsd ` K )"
D2 = f"( {T2} /\\ {EQ} )"
E2 = f"( {D2} /\\ x C_ X )"


def side(z, s3, s2):
    """Returns the steps describing membership in the topology z."""
    c = f"( Clsd ` {z} )"
    u = f"U. {z}"
    return [
        (f"{z}t", s3, "", f"|- ( {E2} -> {z} e. ( TopOn ` X ) )"),
        (f"{z}p0", "topontop", "",
         f"|- ( {z} e. ( TopOn ` X ) -> {z} e. Top )"),
        (f"{z}p", "syl", f"{z}t {z}p0"),
        (f"{z}u0", "toponuni", "",
         f"|- ( {z} e. ( TopOn ` X ) -> X = {u} )"),
        (f"{z}u", "syl", f"{z}t {z}u0"),
        (f"{z}x", "simpr", "", f"|- ( {E2} -> x C_ X )"),
        (f"{z}xu", "sseqtrd", f"{z}x {z}u"),
        (f"{z}e", "eqid", "", f"|- {u} = {u}"),
        (f"{z}i0", "isopn2", f"{z}e", f"|- ( ( {z} e. Top /\\ x C_ {u} ) "
         f"-> ( x e. {z} <-> ( {u} \\ x ) e. {c} ) )"),
        (f"{z}i", "syl2anc", f"{z}p {z}xu {z}i0"),
        (f"{z}d", "difeq1d", f"{z}u",
         f"|- ( {E2} -> ( X \\ x ) = ( {u} \\ x ) )"),
        (f"{z}de", "eleq1d", f"{z}d", f"|- ( {E2} -> ( ( X \\ x ) e. {c} "
         f"<-> ( {u} \\ x ) e. {c} ) )"),
        (f"{z}b", "bitr4d", f"{z}i {z}de"),
        (f"{z}m", "pm5.32da", f"{z}b"),
        (f"{z}t2", s2, "", f"|- ( {D2} -> {z} e. ( TopOn ` X ) )"),
        (f"{z}s0", "toponss", "", f"|- ( ( {z} e. ( TopOn ` X ) /\\ "
         f"x e. {z} ) -> x C_ X )"),
        (f"{z}s1", "sylan", f"{z}t2 {z}s0"),
        (f"{z}s", "ex", f"{z}s1"),
        (f"{z}r", "pm4.71rd", f"{z}s"),
    ]


toponcldeq = dict(
    label="toponcldeq", lean="TopologicalSpace.ext__iff__isClosed",
    module=TBAS,
    text="Two topologies on the same base set are equal iff they have the "
    "same closed sets.",
    hyps=[],
    concl=f"|- ( {T2} -> ( J = K <-> {EQ} ) )",
    dvlines=["$d x J $.", "$d x K $.", "$d x X $."],
    steps=[
        ("f0", "fveq2", "", f"|- ( J = K -> {EQ} )"),
        ("fwd", "a1i", "f0", f"|- ( {T2} -> ( J = K -> {EQ} ) )"),
    ] + side("J", "simplll", "simpll") + side("K", "simpllr", "simplr") + [
        ("ce", "simpr", "", f"|- ( {D2} -> {EQ} )"),
        ("ce1", "eleq2d", "ce", f"|- ( {D2} -> ( ( X \\ x ) e. "
         "( Clsd ` J ) <-> ( X \\ x ) e. ( Clsd ` K ) ) )"),
        ("ce2", "anbi2d", "ce1", f"|- ( {D2} -> ( ( x C_ X /\\ ( X \\ x ) "
         "e. ( Clsd ` J ) ) <-> ( x C_ X /\\ ( X \\ x ) e. "
         "( Clsd ` K ) ) ) )"),
        ("t1", "bitrd", "Jr Jm"),
        ("t2", "bitrd", "t1 ce2"),
        ("t3", "bitr4d", "t2 Km"),
        ("t4", "bitr4d", "t3 Kr"),
        ("eq", "eqrdv", "t4"),
        ("bwd", "ex", "eq"),
        ("qed", "impbid", "fwd bwd"),
    ],
)

P3 = "{ x e. X | ph }"
Q3 = "{ x e. X | ps }"
CL = "( Clsd ` J )"
C3 = f"( {P3} e. J /\\ {Q3} e. {CL} )"
cldrabim = dict(
    label="cldrabim", lean="isClosed__imp", module=TBAS,
    text="If the points satisfying ` ph ` form an open set and those "
    "satisfying ` ps ` form a closed set, then the points satisfying "
    "` ( ph -> ps ) ` form a closed set.  Compare ~ uncld .",
    hyps=[HX],
    concl=f"|- ( {C3} -> {{ x e. X | ( ph -> ps ) }} e. {CL} )",
    dvlines=["$d x J $.", "$d x X $."],
    steps=[
        ("a", "simpl", "", f"|- ( {C3} -> {P3} e. J )"),
        ("b", "simpr", "", f"|- ( {C3} -> {Q3} e. {CL} )"),
        ("j0", "cldrcl", "", f"|- ( {Q3} e. {CL} -> J e. Top )"),
        ("j", "syl", "b j0"),
        ("c0", "opncld", "1", f"|- ( ( J e. Top /\\ {P3} e. J ) -> "
         f"( X \\ {P3} ) e. {CL} )"),
        ("c", "syl2anc", "j a c0"),
        ("u0", "uncld", "", f"|- ( ( ( X \\ {P3} ) e. {CL} /\\ {Q3} e. {CL} "
         f") -> ( ( X \\ {P3} ) u. {Q3} ) e. {CL} )"),
        ("u", "syl2anc", "c b u0"),
        ("n", "notrab", "", f"|- ( X \\ {P3} ) = {{ x e. X | -. ph }}"),
        ("n1", "uneq1i", "n", f"|- ( ( X \\ {P3} ) u. {Q3} ) = "
         f"( {{ x e. X | -. ph }} u. {Q3} )"),
        ("n2", "unrab", "", f"|- ( {{ x e. X | -. ph }} u. {Q3} ) = "
         "{ x e. X | ( -. ph \\/ ps ) }"),
        ("n3", "eqtri", "n1 n2"),
        ("m0", "imor", "", "|- ( ( ph -> ps ) <-> ( -. ph \\/ ps ) )"),
        ("m", "rabbii", "m0", "|- { x e. X | ( ph -> ps ) } = "
         "{ x e. X | ( -. ph \\/ ps ) }"),
        ("e", "eqtr4i", "n3 m"),
        ("qed", "eqeltrrid", "e u"),
    ],
)

ALL = [iunopnb, toponcldeq, cldrabim]
