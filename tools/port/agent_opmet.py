"""Closed sets, open singletons and closed balls of radius zero."""
AUTHOR = "opus"
PDEFS = "Mathlib.Topology.MetricSpace.Pseudo.Defs"
PLEM = "Mathlib.Topology.MetricSpace.Pseudo.Lemmas"
XM = "D e. ( *Met ` X )"
HJ = ("1", "|- J = ( MetOpen ` D )")
HS = ("2", "|- S = { z e. X | ( P D z ) <_ 0 }")


def thm(label, lean, module, text, hyps, ante, concl, steps, dv=None):
    """Packs one closed theorem."""
    t = dict(
        label=label, lean=lean, module=module, text=text, hyps=list(hyps),
        concl=f"|- ( {ante} -> {concl} )", steps=steps,
    )
    if dv:
        t["dvlines"] = dv
    return t


def dvs(bound, others):
    """Returns distinct variable lines for bound variables."""
    lines = [f"$d {' '.join(bound)} $."] if len(bound) > 1 else []
    return lines + [f"$d {' '.join(bound)} {v} $." for v in others]


CL = "( ( cls ` J ) ` S )"
A1 = f"( {XM} /\\ S e. ( Clsd ` J ) /\\ P e. X )"
ALLX = "A. x e. RR+ E. y e. S ( P D y ) < x"
metelcld = thm(
    "metelcld", "Metric.mem__of__closed'", PDEFS,
    "A point belongs to a closed subset of an extended metric space iff "
    "the subset has points arbitrarily close to it.  Compare "
    "~ metelcls2 .",
    [HJ], A1, f"( P e. S <-> {ALLX} )",
    [
        ("d", "simp1", "", f"|- ( {A1} -> {XM} )"),
        ("c", "simp2", "", f"|- ( {A1} -> S e. ( Clsd ` J ) )"),
        ("p", "simp3", "", f"|- ( {A1} -> P e. X )"),
        ("e", "eqid", "", "|- U. J = U. J"),
        ("s0", "cldss", "e", "|- ( S e. ( Clsd ` J ) -> S C_ U. J )"),
        ("s1", "syl", "c s0"),
        ("u0", "mopnuni", "1", f"|- ( {XM} -> X = U. J )"),
        ("u1", "syl", "d u0"),
        ("s", "sseqtrrd", "s1 u1"),
        ("m0", "metelcls2", "1", f"|- ( ( {XM} /\\ S C_ X /\\ P e. X ) -> "
         f"( P e. {CL} <-> {ALLX} ) )"),
        ("m", "syl3anc", "d s p m0"),
        ("k0", "cldcls", "", f"|- ( S e. ( Clsd ` J ) -> {CL} = S )"),
        ("k1", "syl", "c k0"),
        ("k", "eleq2d", "k1", f"|- ( {A1} -> ( P e. {CL} <-> P e. S ) )"),
        ("qed", "bitr3d", "k m"),
    ],
    dv=dvs(["x", "y"], ["D", "J", "P", "S", "X"]),
)

A2 = f"( {XM} /\\ P e. X )"
A2X = f"( {A2} /\\ x e. RR+ )"
A2Y = f"( {A2X} /\\ y e. X )"
BX = "( P ( ball ` D ) x )"
RAB = "{ y e. X | ( P D y ) < x }"
xmetsnopn = thm(
    "xmetsnopn", "Metric.isOpen__singleton__iff", PDEFS,
    "A singleton is open in an extended metric space iff some positive "
    "radius separates its point from every other point.  Compare "
    "~ elmopn2 .",
    [HJ], A2,
    "( { P } e. J <-> E. x e. RR+ A. y e. X ( ( y D P ) < x -> y = P ) )",
    [
        ("d", "simpl", "", f"|- ( {A2} -> {XM} )"),
        ("p", "simpr", "", f"|- ( {A2} -> P e. X )"),
        ("e0", "elmopn2", "1", f"|- ( {XM} -> ( {{ P }} e. J <-> "
         f"( {{ P }} C_ X /\\ A. w e. {{ P }} E. x e. RR+ "
         f"( w ( ball ` D ) x ) C_ {{ P }} ) ) )"),
        ("e1", "syl", "d e0"),
        ("sn", "snssd", "p", f"|- ( {A2} -> {{ P }} C_ X )"),
        ("e2", "biantrurd", "sn", f"|- ( {A2} -> ( A. w e. {{ P }} "
         f"E. x e. RR+ ( w ( ball ` D ) x ) C_ {{ P }} <-> ( {{ P }} C_ X "
         f"/\\ A. w e. {{ P }} E. x e. RR+ ( w ( ball ` D ) x ) C_ {{ P }} "
         f") ) )"),
        ("e3", "bitr4d", "e1 e2"),
        ("r0", "oveq1", "", f"|- ( w = P -> ( w ( ball ` D ) x ) = {BX} )"),
        ("r1", "sseq1d", "r0", f"|- ( w = P -> ( ( w ( ball ` D ) x ) "
         f"C_ {{ P }} <-> {BX} C_ {{ P }} ) )"),
        ("r2", "rexbidv", "r1", f"|- ( w = P -> ( E. x e. RR+ "
         f"( w ( ball ` D ) x ) C_ {{ P }} <-> E. x e. RR+ {BX} "
         f"C_ {{ P }} ) )"),
        ("r3", "ralsng", "r2", f"|- ( P e. X -> ( A. w e. {{ P }} "
         f"E. x e. RR+ ( w ( ball ` D ) x ) C_ {{ P }} <-> E. x e. RR+ "
         f"{BX} C_ {{ P }} ) )"),
        ("r4", "syl", "p r3"),
        ("xd", "simpll", "", f"|- ( {A2X} -> {XM} )"),
        ("xp", "simplr", "", f"|- ( {A2X} -> P e. X )"),
        ("xx", "simpr", "", f"|- ( {A2X} -> x e. RR+ )"),
        ("xr", "rpxrd", "xx"),
        ("b0", "blval", "", f"|- ( ( {XM} /\\ P e. X /\\ x e. RR* ) -> "
         f"{BX} = {RAB} )"),
        ("b1", "syl3anc", "xd xp xr b0"),
        ("b2", "sseq1d", "b1", f"|- ( {A2X} -> ( {BX} C_ {{ P }} <-> "
         f"{RAB} C_ {{ P }} ) )"),
        ("b3", "rabss", "", f"|- ( {RAB} C_ {{ P }} <-> A. y e. X "
         f"( ( P D y ) < x -> y e. {{ P }} ) )"),
        ("b3a", "a1i", "b3", f"|- ( {A2X} -> ( {RAB} C_ {{ P }} <-> "
         f"A. y e. X ( ( P D y ) < x -> y e. {{ P }} ) ) )"),
        ("yd", "simplll", "", f"|- ( {A2Y} -> {XM} )"),
        ("yp", "simpllr", "", f"|- ( {A2Y} -> P e. X )"),
        ("yy", "simpr", "", f"|- ( {A2Y} -> y e. X )"),
        ("m0", "xmetsym", "", f"|- ( ( {XM} /\\ P e. X /\\ y e. X ) -> "
         "( P D y ) = ( y D P ) )"),
        ("m1", "syl3anc", "yd yp yy m0"),
        ("m2", "breq1d", "m1", f"|- ( {A2Y} -> ( ( P D y ) < x <-> "
         "( y D P ) < x ) )"),
        ("v0", "velsn", "", "|- ( y e. { P } <-> y = P )"),
        ("v1", "a1i", "v0", f"|- ( {A2Y} -> ( y e. {{ P }} <-> y = P ) )"),
        ("m3", "imbi12d", "m2 v1"),
        ("m4", "ralbidva", "m3"),
        ("b4", "3bitrd", "b2 b3a m4", f"|- ( {A2X} -> ( {BX} C_ {{ P }} <-> "
         "A. y e. X ( ( y D P ) < x -> y = P ) ) )"),
        ("b5", "rexbidva", "b4"),
        ("qed", "3bitrd", "e3 r4 b5"),
    ],
    dv=dvs(["w", "x", "y"], ["D", "J", "P", "X"]),
)

cbl0cls = thm(
    "cbl0cls", "Metric.closedBall__zero'", PLEM,
    "The closed ball of radius zero is the closure of the singleton of its "
    "center.  In an extended metric space both are the singleton; compare "
    "~ cbl0 .",
    [HJ, HS], A2, "S = ( ( cls ` J ) ` { P } )",
    [
        ("a", "cbl0", "2", f"|- ( {A2} -> S = {{ P }} )"),
        ("d", "simpl", "", f"|- ( {A2} -> {XM} )"),
        ("p", "simpr", "", f"|- ( {A2} -> P e. X )"),
        ("z0", "0xr", "", "|- 0 e. RR*"),
        ("z", "a1i", "z0", f"|- ( {A2} -> 0 e. RR* )"),
        ("c0", "cblcls", "1 2", f"|- ( ( {XM} /\\ P e. X /\\ 0 e. RR* ) -> "
         f"{CL} = S )"),
        ("c", "syl3anc", "d p z c0"),
        ("f", "fveq2d", "a", f"|- ( {A2} -> {CL} = "
         "( ( cls ` J ) ` { P } ) )"),
        ("qed", "eqtr3d", "c f"),
    ],
    dv=dvs(["z"], ["D", "P", "X"]),
)

ALL = [metelcld, xmetsnopn, cbl0cls]
