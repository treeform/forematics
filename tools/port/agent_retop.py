"""Intervals in the standard topology on the reals.

From Mathlib.Topology.Order.IntermediateValue, OrderClosed and
DenselyOrdered: connectedness of half-open and open intervals through
~ reconn , interiors of half-open intervals through ~ iccntr , and intervals
as neighborhoods of their inner points.  Unbounded rays are the cases with
` +oo ` or ` -oo ` as an endpoint.
"""
AUTHOR = "opus"
BAS = "Mathlib.Order.Interval.Set.Basic"
IVT = "Mathlib.Topology.Order.IntermediateValue"
OCL = "Mathlib.Topology.Order.OrderClosed"
DEN = "Mathlib.Topology.Order.DenselyOrdered"
R = "( topGen ` ran (,) )"
INT = f"( int ` {R} )"
DV = ["$d x y A $.", "$d x y B $."]
DIOC = ("|- (,] = ( x e. RR* , y e. RR* |-> { z e. RR* | ( x < z /\\ "
        "z <_ y ) } )")
DICC = ("|- [,] = ( x e. RR* , y e. RR* |-> { z e. RR* | ( x <_ z /\\ "
        "z <_ y ) } )")
DIOO = ("|- (,) = ( x e. RR* , y e. RR* |-> { z e. RR* | ( x < z /\\ "
        "z < y ) } )")
DVW = ["$d w x y z A $.", "$d w x y z B $.", "$d w x y z C $.",
       "$d w x y z D $."]


def nei(x):
    """The neighborhoods of the point ` x ` in the reals."""
    return f"( ( nei ` {R} ) ` {{ {x} }} )"


def conn(s):
    """The statement that the subspace ` s ` is connected."""
    return f"( {R} |`t {s} ) e. Conn"


def rc(s):
    """The instance of ~ reconn for the set ` s `."""
    return (f"|- ( {s} C_ RR -> ( {conn(s)} <-> A. x e. {s} A. y e. {s} "
            f"( x [,] y ) C_ {s} ) )")


iccssioc = dict(
    label="iccssioc", lean="Icc__subset__Ioc", module=BAS,
    text="Condition for a closed interval to be a subset of an open-below, "
         "closed-above interval.  Compare ~ iccssico .",
    hyps=[],
    concl="|- ( ( ( A e. RR* /\\ B e. RR* ) /\\ ( A < C /\\ D <_ B ) ) -> "
          "( C [,] D ) C_ ( A (,] B ) )",
    steps=[
        ("d1", "df-ioc", "", DIOC),
        ("d2", "df-icc", "", DICC),
        ("h3", "xrltletr", "", "|- ( ( A e. RR* /\\ C e. RR* /\\ w e. RR* ) "
         "-> ( ( A < C /\\ C <_ w ) -> A < w ) )"),
        ("h4", "xrletr", "", "|- ( ( w e. RR* /\\ D e. RR* /\\ B e. RR* ) "
         "-> ( ( w <_ D /\\ D <_ B ) -> w <_ B ) )"),
        ("qed", "ixxss12", "d1 d2 h3 h4"),
    ],
    dvlines=DVW,
)

IOO = "( A (,) B )"
iooconn = dict(
    label="iooconn", lean="isPreconnected__Ioo", module=IVT,
    text="An open interval is connected.  With ` +oo ` or ` -oo ` as an "
         "endpoint this covers open rays.  Compare ~ iccconn .",
    hyps=[],
    concl=f"|- {conn(IOO)}",
    steps=[
        ("s", "iccssioo2", "", f"|- ( ( x e. {IOO} /\\ y e. {IOO} ) -> "
         f"( x [,] y ) C_ {IOO} )"),
        ("r", "rgen2", "s"),
        ("ss", "ioossre", "", f"|- {IOO} C_ RR"),
        ("rc", "reconn", "", rc(IOO)),
        ("b", "ax-mp", "ss rc"),
        ("qed", "mpbir", "r b"),
    ],
    dvlines=DV,
)

ICO = "( A [,) B )"
PICO = "( A e. RR /\\ B e. RR* )"
icoconn = dict(
    label="icoconn", lean="isPreconnected__Ico", module=IVT,
    text="A closed-below, open-above interval is connected.  With "
         "` B = +oo ` this covers closed rays.  Compare ~ iccconn .",
    hyps=[],
    concl=f"|- ( {PICO} -> {conn(ICO)} )",
    steps=[
        ("s", "iccssico2", "", f"|- ( ( x e. {ICO} /\\ y e. {ICO} ) -> "
         f"( x [,] y ) C_ {ICO} )"),
        ("sa", "adantl", "s", f"|- ( ( {PICO} /\\ ( x e. {ICO} /\\ y e. "
         f"{ICO} ) ) -> ( x [,] y ) C_ {ICO} )"),
        ("r", "ralrimivva", "sa"),
        ("ss", "icossre", "", f"|- ( {PICO} -> {ICO} C_ RR )"),
        ("rc", "reconn", "", rc(ICO)),
        ("b", "syl", "ss rc"),
        ("qed", "mpbird", "r b"),
    ],
    dvlines=DV,
)

IOC = "( A (,] B )"
PIOC = "( A e. RR* /\\ B e. RR )"
CX = f"( {PIOC} /\\ ( x e. {IOC} /\\ y e. {IOC} ) )"
iocconn = dict(
    label="iocconn", lean="isPreconnected__Ioc", module=IVT,
    text="An open-below, closed-above interval is connected.  With "
         "` A = -oo ` this covers closed rays.  Compare ~ iccconn .",
    hyps=[],
    concl=f"|- ( {PIOC} -> {conn(IOC)} )",
    steps=[
        ("e", "elioc2", "", f"|- ( {PIOC} -> ( x e. {IOC} <-> "
         "( x e. RR /\\ A < x /\\ x <_ B ) ) )"),
        ("e1", "biimpa", "e"),
        ("ax", "simp2d", "e1"),
        ("axr", "adantrr", "ax", f"|- ( {CX} -> A < x )"),
        ("f", "elioc2", "", f"|- ( {PIOC} -> ( y e. {IOC} <-> "
         "( y e. RR /\\ A < y /\\ y <_ B ) ) )"),
        ("f1", "biimpa", "f"),
        ("by", "simp3d", "f1"),
        ("byr", "adantrl", "by", f"|- ( {CX} -> y <_ B )"),
        ("a0", "simpl", "", f"|- ( {PIOC} -> A e. RR* )"),
        ("aa", "adantr", "a0", f"|- ( {CX} -> A e. RR* )"),
        ("b0", "simpr", "", f"|- ( {PIOC} -> B e. RR )"),
        ("b1", "rexrd", "b0"),
        ("bb", "adantr", "b1", f"|- ( {CX} -> B e. RR* )"),
        ("i", "iccssioc", "", "|- ( ( ( A e. RR* /\\ B e. RR* ) /\\ "
         f"( A < x /\\ y <_ B ) ) -> ( x [,] y ) C_ {IOC} )"),
        ("c", "syl22anc", "aa bb axr byr i"),
        ("r", "ralrimivva", "c"),
        ("ss", "iocssre", "", f"|- ( {PIOC} -> {IOC} C_ RR )"),
        ("rc", "reconn", "", rc(IOC)),
        ("b", "syl", "ss rc"),
        ("qed", "mpbird", "r b"),
    ],
    dvlines=DV,
)

PRR = "( A e. RR /\\ B e. RR )"
ICC = "( A [,] B )"


def ntr(label, lean, text, s, sub, opn):
    """Interior of a half-open interval with real endpoints.

    `sub` proves ` s C_ ( A [,] B ) ` and `opn` proves
    ` ( A (,) B ) C_ s `.
    """
    return dict(
        label=label, lean=lean, module=DEN, text=text, hyps=[],
        concl=f"|- ( {PRR} -> ( {INT} ` {s} ) = {IOO} )",
        steps=[
            ("t0", "retop", ""),
            ("t", "a1i", "t0", f"|- ( {PRR} -> {R} e. Top )"),
            ("ic", "iccssre", "", f"|- ( {PRR} -> {ICC} C_ RR )"),
            ("s0", sub, "", f"|- {s} C_ {ICC}"),
            ("s", "a1i", "s0", f"|- ( {PRR} -> {s} C_ {ICC} )"),
            ("u", "uniretop", ""),
            ("n0", "ntrss", "u", f"|- ( ( {R} e. Top /\\ {ICC} C_ RR /\\ "
             f"{s} C_ {ICC} ) -> ( {INT} ` {s} ) C_ ( {INT} ` {ICC} ) )"),
            ("n1", "syl3anc", "t ic s n0"),
            ("n2", "iccntr", "", f"|- ( {PRR} -> ( {INT} ` {ICC} ) = {IOO} )"),
            ("le", "sseqtrd", "n1 n2"),
            ("sr", "sstrid", "s0 ic"),
            ("o0", "iooretop", "", f"|- {IOO} e. {R}"),
            ("o", "a1i", "o0", f"|- ( {PRR} -> {IOO} e. {R} )"),
            ("p0", opn, "", f"|- {IOO} C_ {s}"),
            ("p", "a1i", "p0", f"|- ( {PRR} -> {IOO} C_ {s} )"),
            ("m0", "ssntr", "u", f"|- ( ( ( {R} e. Top /\\ {s} C_ RR ) /\\ "
             f"( {IOO} e. {R} /\\ {IOO} C_ {s} ) ) -> {IOO} C_ "
             f"( {INT} ` {s} ) )"),
            ("ge", "syl22anc", "t sr o p m0"),
            ("qed", "eqssd", "le ge"),
        ],
    )


icontr = ntr(
    "icontr", "interior__Ico",
    "The interior of a closed-below, open-above interval in the standard "
    "topology on ` RR ` is the corresponding open interval.  Compare "
    "~ iccntr .", ICO, "icossicc", "ioossico")
iocntr = ntr(
    "iocntr", "interior__Ioc",
    "The interior of an open-below, closed-above interval in the standard "
    "topology on ` RR ` is the corresponding open interval.  Compare "
    "~ iccntr .", IOC, "iocssicc", "ioossioc")
# ` ioossioc ` is only in a mathbox, so it is derived here.
iocntr["steps"][13:14] = [
    ("dio", "df-ioo", "", DIOO),
    ("dic", "df-ioc", "", DIOC),
    ("hl", "idd", "", "|- ( ( A e. RR* /\\ w e. RR* ) -> ( A < w -> "
     "A < w ) )"),
    ("hr", "xrltle", "", "|- ( ( w e. RR* /\\ B e. RR* ) -> ( w < B -> "
     "w <_ B ) )"),
    ("p0", "ixxssixx", "dio dic hl hr", f"|- {IOO} C_ {IOC}"),
]
iocntr["dvlines"] = DVW[:2]

ioonei = dict(
    label="ioonei", lean="Ioo__mem__nhds", module=OCL,
    text="An open interval is a neighborhood of each of its points.  With "
         "` +oo ` or ` -oo ` as an endpoint this covers open rays.",
    hyps=[],
    concl=f"|- ( X e. {IOO} -> {IOO} e. {nei('X')} )",
    steps=[
        ("t", "retop", ""),
        ("o", "iooretop", "", f"|- {IOO} e. {R}"),
        ("n", "opnneip", "", f"|- ( ( {R} e. Top /\\ {IOO} e. {R} /\\ "
         f"X e. {IOO} ) -> {IOO} e. {nei('X')} )"),
        ("qed", "mp3an12", "t o n"),
    ],
)


def neis(label, lean, text, pa, pb, s, sub, inre):
    """A bounded interval ` s ` around ` X ` is a neighborhood of ` X `."""
    ph = f"( {pa} /\\ {pb} /\\ X e. {IOO} )"
    return dict(
        label=label, lean=lean, module=OCL, text=text, hyps=[],
        concl=f"|- ( {ph} -> {s} e. {nei('X')} )",
        steps=[
            ("t0", "retop", ""),
            ("t", "a1i", "t0", f"|- ( {ph} -> {R} e. Top )"),
            ("x", "simp3", "", f"|- ( {ph} -> X e. {IOO} )"),
            ("io", "ioonei", "", f"|- ( X e. {IOO} -> {IOO} e. "
             f"{nei('X')} )"),
            ("n", "syl", "x io"),
            ("s0", sub, "", f"|- {IOO} C_ {s}"),
            ("s", "a1i", "s0", f"|- ( {ph} -> {IOO} C_ {s} )"),
            ("r0", inre, "", f"|- ( ( {pa} /\\ {pb} ) -> {s} C_ RR )"),
            ("r", "3adant3", "r0", f"|- ( {ph} -> {s} C_ RR )"),
            ("u", "uniretop", ""),
            ("q", "ssnei2", "u", f"|- ( ( ( {R} e. Top /\\ {IOO} e. "
             f"{nei('X')} ) /\\ ( {IOO} C_ {s} /\\ {s} C_ RR ) ) -> "
             f"{s} e. {nei('X')} )"),
            ("qed", "syl22anc", "t n s r q"),
        ],
    )


iccnei = neis(
    "iccnei", "Icc__mem__nhds",
    "A closed interval is a neighborhood of each point of the open "
    "interval with the same endpoints.",
    "A e. RR", "B e. RR", ICC, "ioossicc", "iccssre")
iconei = neis(
    "iconei", "Ico__mem__nhds",
    "A closed-below, open-above interval is a neighborhood of each point of "
    "the open interval with the same endpoints.  With ` B = +oo ` this is "
    "the statement for closed rays.",
    "A e. RR", "B e. RR*", ICO, "ioossico", "icossre")
iocnei = neis(
    "iocnei", "Ioc__mem__nhds",
    "An open-below, closed-above interval is a neighborhood of each point "
    "of the open interval with the same endpoints.  With ` A = -oo ` this "
    "is the statement for closed rays.",
    "A e. RR*", "B e. RR", IOC, "ioossioc", "iocssre")
iocnei["steps"][5:6] = [
    ("dio", "df-ioo", "", DIOO),
    ("dic", "df-ioc", "", DIOC),
    ("hl", "idd", "", "|- ( ( A e. RR* /\\ w e. RR* ) -> ( A < w -> "
     "A < w ) )"),
    ("hr", "xrltle", "", "|- ( ( w e. RR* /\\ B e. RR* ) -> ( w < B -> "
     "w <_ B ) )"),
    ("s0", "ixxssixx", "dio dic hl hr", f"|- {IOO} C_ {IOC}"),
]
iocnei["dvlines"] = DVW[:2]


def neib(label, lean, text, s, inre, ntrl):
    """A bounded interval ` s ` is a neighborhood of ` X ` iff ` X ` is an
    inner point."""
    ph = "( A e. RR /\\ B e. RR /\\ X e. RR )"
    return dict(
        label=label, lean=lean, module=DEN, text=text, hyps=[],
        concl=f"|- ( {ph} -> ( {s} e. {nei('X')} <-> X e. {IOO} ) )",
        steps=[
            ("t0", "retop", ""),
            ("t", "a1i", "t0", f"|- ( {ph} -> {R} e. Top )"),
            ("x", "simp3", "", f"|- ( {ph} -> X e. RR )"),
            ("xs", "snssd", "x"),
        ] + inre + [
            ("r", "3adant3", "r0", f"|- ( {ph} -> {s} C_ RR )"),
            ("u", "uniretop", ""),
            ("n0", "neiint", "u", f"|- ( ( {R} e. Top /\\ {{ X }} C_ RR /\\ "
             f"{s} C_ RR ) -> ( {s} e. {nei('X')} <-> {{ X }} C_ "
             f"( {INT} ` {s} ) ) )"),
            ("n1", "syl3anc", "t xs r n0"),
            ("i0", ntrl, "", f"|- ( {PRR} -> ( {INT} ` {s} ) = {IOO} )"),
            ("i", "3adant3", "i0", f"|- ( {ph} -> ( {INT} ` {s} ) = "
             f"{IOO} )"),
            ("i2", "sseq2d", "i", f"|- ( {ph} -> ( {{ X }} C_ ( {INT} ` "
             f"{s} ) <-> {{ X }} C_ {IOO} ) )"),
            ("b", "bitrd", "n1 i2"),
            ("g0", "snssg", "", f"|- ( X e. RR -> ( X e. {IOO} <-> "
             f"{{ X }} C_ {IOO} ) )"),
            ("g", "syl", "x g0"),
            ("qed", "bitr4d", "b g"),
        ],
    )


iccneib = neib(
    "iccneib", "Icc__mem__nhds__iff",
    "A closed interval is a neighborhood of a real number iff the number "
    "lies in the open interval with the same endpoints.",
    ICC, [("r0", "iccssre", "", f"|- ( {PRR} -> {ICC} C_ RR )")], "iccntr")
iconeib = neib(
    "iconeib", "Ico__mem__nhds__iff",
    "A closed-below, open-above interval with real endpoints is a "
    "neighborhood of a real number iff the number lies in the open "
    "interval with the same endpoints.",
    ICO, [("ic", "iccssre", "", f"|- ( {PRR} -> {ICC} C_ RR )"),
          ("r0", "sstrid", "s1 ic", f"|- ( {PRR} -> {ICO} C_ RR )"),
          ], "icontr")
iconeib["steps"].insert(4, ("s1", "icossicc", "", f"|- {ICO} C_ {ICC}"))

ALL = [iccssioc, iooconn, icoconn, iocconn, icontr, iocntr, ioonei, iccnei,
       iconei, iocnei, iccneib, iconeib]
