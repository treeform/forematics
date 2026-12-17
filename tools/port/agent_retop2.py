"""Closures of intervals in the standard topology on the reals.

From Mathlib.Topology.Order.DenselyOrdered.  The endpoints lie in the
closure because they are limit points ( ~ lptioo1 , ~ lptioo2 ), so this
module sits in Glauco Siliprandi's mathbox right after those theorems.
"""
AUTHOR = "opus"
DEN = "Mathlib.Topology.Order.DenselyOrdered"
R = "( topGen ` ran (,) )"
H1 = ("1", f"|- J = {R}")
CLS = "( cls ` J )"


def cl(s):
    """The closure of ` s ` in ` J `."""
    return f"( {CLS} ` {s} )"


def base(s):
    """Steps on ` J ` and on the open set ` s C_ RR `."""
    return [
        ("t0", "retop", ""),
        ("t", "eqeltri", "1 t0"),
        ("ta", "a1i", "t", "|- ( ph -> J e. Top )"),
        ("u0", "uniretop", ""),
        ("u1", "unieqi", "1"),
        ("u", "eqtr4i", "u0 u1"),
        ("k", "fveq2i", "1", f"|- ( Clsd ` J ) = ( Clsd ` {R} )"),
        ("ir0", "ioossre", "", f"|- {s} C_ RR"),
        ("ir", "a1i", "ir0", f"|- ( ph -> {s} C_ RR )"),
        ("sc0", "sscls", "u", f"|- ( ( J e. Top /\\ {s} C_ RR ) -> "
         f"{s} C_ {cl(s)} )"),
        ("sc", "syl2anc", "ta ir sc0"),
        ("lp0", "lpsscls", "u", f"|- ( ( J e. Top /\\ {s} C_ RR ) -> "
         f"( ( limPt ` J ) ` {s} ) C_ {cl(s)} )"),
        ("lp", "syl2anc", "ta ir lp0"),
    ]


def upper(s, c, cld, sub):
    """Steps proving ` ( cls ` J ) ` s C_ c ` from a closed ` c `.

    `cld` is a list of steps ending in `c1`, ` ( ph -> c e. ( Clsd ` R ) ) `.
    """
    return cld + [
        ("c", "eleqtrrdi", "c1 k"),
        ("s0", sub, "", f"|- {s} C_ {c}"),
        ("s", "a1i", "s0", f"|- ( ph -> {s} C_ {c} )"),
        ("l0", "clsss2", "u", f"|- ( ( {c} e. ( Clsd ` J ) /\\ {s} C_ {c} ) "
         f"-> {cl(s)} C_ {c} )"),
        ("le", "syl2anc", "c s l0"),
    ]


HA = ("2", "|- ( ph -> A e. RR )")
HB = ("3", "|- ( ph -> B e. RR )")
HL = ("4", "|- ( ph -> A < B )")
IOO = "( A (,) B )"
ICC = "( A [,] B )"
CICC = [
    ("c0", "icccld", "", f"|- ( ( A e. RR /\\ B e. RR ) -> {ICC} e. "
     f"( Clsd ` {R} ) )"),
    ("c1", "syl2anc", "2 3 c0"),
]

ioocls = dict(
    label="ioocls", lean="closure__Ioo", module=DEN,
    text="The closure of a nonempty open interval of reals is the closed "
         "interval with the same endpoints.  Compare ~ iccntr .",
    hyps=[H1, HA, HB, HL],
    concl=f"|- ( ph -> {cl(IOO)} = {ICC} )",
    steps=base(IOO) + upper(IOO, ICC, CICC, "ioossicc") + [
        ("ax", "rexrd", "2"),
        ("bx", "rexrd", "3"),
        ("ab", "ltled", "2 3 4"),
        ("p0", "prunioo", "", "|- ( ( A e. RR* /\\ B e. RR* /\\ A <_ B ) -> "
         f"( {IOO} u. {{ A , B }} ) = {ICC} )"),
        ("p", "syl3anc", "ax bx ab p0"),
        ("la", "lptioo1", "1 2 bx 4"),
        ("ac", "sseldd", "lp la"),
        ("lb", "lptioo2", "1 ax 3 4"),
        ("bc", "sseldd", "lp lb"),
        ("pr", "prssd", "ac bc"),
        ("un", "unssd", "sc pr"),
        ("ge", "eqsstrrd", "p un"),
        ("qed", "eqssd", "le ge"),
    ],
)


def half(label, lean, text, s, sub, opn):
    """Closure of a half-open interval, from ~ ioocls ."""
    steps = [
        ("t0", "retop", ""),
        ("t", "eqeltri", "1 t0"),
        ("ta", "a1i", "t", "|- ( ph -> J e. Top )"),
        ("u0", "uniretop", ""),
        ("u1", "unieqi", "1"),
        ("u", "eqtr4i", "u0 u1"),
        ("k", "fveq2i", "1", f"|- ( Clsd ` J ) = ( Clsd ` {R} )"),
    ] + upper(s, ICC, CICC, sub) + [
        ("io", "ioocls", "1 2 3 4"),
        ("ic0", "iccssre", "", f"|- ( ( A e. RR /\\ B e. RR ) -> {ICC} "
         "C_ RR )"),
        ("ic", "syl2anc", "2 3 ic0"),
        ("ir", "sstrid", "s0 ic"),
        ("o0", opn, "", f"|- {IOO} C_ {s}"),
        ("o", "a1i", "o0", f"|- ( ph -> {IOO} C_ {s} )"),
        ("cs0", "clsss", "u", f"|- ( ( J e. Top /\\ {s} C_ RR /\\ {IOO} C_ "
         f"{s} ) -> {cl(IOO)} C_ {cl(s)} )"),
        ("cs", "syl3anc", "ta ir o cs0"),
        ("ge", "eqsstrrd", "io cs"),
        ("qed", "eqssd", "le ge"),
    ]
    return dict(
        label=label, lean=lean, module=DEN, text=text,
        hyps=[H1, HA, HB, HL], concl=f"|- ( ph -> {cl(s)} = {ICC} )",
        steps=steps,
    )


icocls = half(
    "icocls", "closure__Ico",
    "The closure of a nonempty closed-below, open-above interval of reals "
    "is the closed interval with the same endpoints.",
    "( A [,) B )", "icossicc", "ioossico")
ioccls = half(
    "ioccls", "closure__Ioc",
    "The closure of a nonempty open-below, closed-above interval of reals "
    "is the closed interval with the same endpoints.",
    "( A (,] B )", "iocssicc", "ioossioc")

IOI = "( A (,) +oo )"
ICI = "( A [,) +oo )"
ioopnfcls = dict(
    label="ioopnfcls", lean="closure__Ioi", module=DEN,
    text="The closure of an open upper ray of reals is the closed upper "
         "ray.  Compare ~ icopnfcld .",
    hyps=[H1, HA],
    concl=f"|- ( ph -> {cl(IOI)} = {ICI} )",
    steps=base(IOI) + upper(IOI, ICI, [
        ("c0", "icopnfcld", "", f"|- ( A e. RR -> {ICI} e. "
         f"( Clsd ` {R} ) )"),
        ("c1", "syl", "2 c0"),
    ], "ioossico") + [
        ("ax", "rexrd", "2"),
        ("px0", "pnfxr", ""),
        ("px", "a1i", "px0", "|- ( ph -> +oo e. RR* )"),
        ("lt", "ltpnfd", "2"),
        ("p0", "snunioo", "", "|- ( ( A e. RR* /\\ +oo e. RR* /\\ A < +oo ) "
         f"-> ( {{ A }} u. {IOI} ) = {ICI} )"),
        ("p", "syl3anc", "ax px lt p0"),
        ("la", "lptioo1", "1 2 px lt"),
        ("ac", "sseldd", "lp la"),
        ("sn", "snssd", "ac"),
        ("un", "unssd", "sn sc"),
        ("ge", "eqsstrrd", "p un"),
        ("qed", "eqssd", "le ge"),
    ],
)

IIO = "( -oo (,) A )"
IIC = "( -oo (,] A )"
mnfioocls = dict(
    label="mnfioocls", lean="closure__Iio", module=DEN,
    text="The closure of an open lower ray of reals is the closed lower "
         "ray.  Compare ~ iocmnfcld .",
    hyps=[H1, HA],
    concl=f"|- ( ph -> {cl(IIO)} = {IIC} )",
    steps=base(IIO) + upper(IIO, IIC, [
        ("c0", "iocmnfcld", "", f"|- ( A e. RR -> {IIC} e. "
         f"( Clsd ` {R} ) )"),
        ("c1", "syl", "2 c0"),
    ], "ioossioc") + [
        ("ax", "rexrd", "2"),
        ("mx0", "mnfxr", ""),
        ("mx", "a1i", "mx0", "|- ( ph -> -oo e. RR* )"),
        ("lt", "mnfltd", "2"),
        ("p0", "ioounsn", "", "|- ( ( -oo e. RR* /\\ A e. RR* /\\ -oo < A ) "
         f"-> ( {IIO} u. {{ A }} ) = {IIC} )"),
        ("p", "syl3anc", "mx ax lt p0"),
        ("la", "lptioo2", "1 mx 2 lt"),
        ("ac", "sseldd", "lp la"),
        ("sn", "snssd", "ac"),
        ("un", "unssd", "sc sn"),
        ("ge", "eqsstrrd", "p un"),
        ("qed", "eqssd", "le ge"),
    ],
)

ALL = [ioocls, icocls, ioccls, ioopnfcls, mnfioocls]
