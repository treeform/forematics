"""Infinite series, a third pass: multiplication on the right and division
by a constant, the geometric series with ratio one half, and strict
comparison of sums, in the hypothesis style of cvgmulc2b and isumlt."""
AUTHOR = "opus"
RING = "Mathlib.Topology.Algebra.InfiniteSum.Ring"
REAL = "Mathlib.Topology.Algebra.InfiniteSum.Real"
SBASIC = "Mathlib.Analysis.SpecificLimits.Basic"

P = "( ph /\\ k e. Z )"
FK = "( F ` k )"
GK = "( G ` k )"
SF = "seq M ( + , F )"
SG = "seq M ( + , G )"
HZ = ("1", "|- Z = ( ZZ>= ` M )")
HM = ("2", "|- ( ph -> M e. ZZ )")
HALF = "( 1 / 2 )"
HN = "( n e. NN0 |-> ( ( 1 / 2 ) ^ n ) )"


def dv(a, names):
    """Returns distinct variable lines between a and the given names."""
    return [f"$d {a} {v} $." for v in names.split()]


cvgmulc1 = dict(
    label="cvgmulc1", lean="Summable.mul__right", module=RING,
    text="Multiplying the terms of a convergent series by a constant on "
    "the right gives a convergent series.  Compare ~ cvgmulc2 .",
    hyps=[HZ, HM, ("3", "|- ( ph -> C e. CC )"),
          ("4", f"|- ( {P} -> {FK} e. CC )"),
          ("5", f"|- ( {P} -> {GK} = ( {FK} x. C ) )"),
          ("6", f"|- ( ph -> {SF} e. dom ~~> )")],
    concl=f"|- ( ph -> {SG} e. dom ~~> )",
    steps=[
        ("c", "adantr", "3", f"|- ( {P} -> C e. CC )"),
        ("m", "mulcomd", "4 c"),
        ("e", "eqtrd", "5 m"),
        ("qed", "cvgmulc2", "1 2 3 4 e 6"),
    ],
    dvlines=dv("k", "C F G M Z ph"),
)

cvgmulc1b = dict(
    label="cvgmulc1b", lean="summable__mul__right__iff", module=RING,
    text="Multiplying the terms of a series on the right by a nonzero "
    "constant does not change whether it converges.  Compare ~ cvgmulc2b .",
    hyps=[HZ, HM, ("3", "|- ( ph -> C e. CC )"),
          ("4", "|- ( ph -> C =/= 0 )"),
          ("5", f"|- ( {P} -> {FK} e. CC )"),
          ("6", f"|- ( {P} -> {GK} = ( {FK} x. C ) )")],
    concl=f"|- ( ph -> ( {SG} e. dom ~~> <-> {SF} e. dom ~~> ) )",
    steps=[
        ("c", "adantr", "3", f"|- ( {P} -> C e. CC )"),
        ("m", "mulcomd", "5 c"),
        ("e", "eqtrd", "6 m"),
        ("qed", "cvgmulc2b", "1 2 3 4 5 e"),
    ],
    dvlines=dv("k", "C F G M Z ph"),
)

cvgdivcb = dict(
    label="cvgdivcb", lean="summable__div__const__iff", module=RING,
    text="Dividing the terms of a series by a nonzero constant does not "
    "change whether it converges.  Compare ~ cvgdivc .",
    hyps=[HZ, HM, ("3", "|- ( ph -> C e. CC )"),
          ("4", "|- ( ph -> C =/= 0 )"),
          ("5", f"|- ( {P} -> {FK} e. CC )"),
          ("6", f"|- ( {P} -> {GK} = ( {FK} / C ) )")],
    concl=f"|- ( ph -> ( {SG} e. dom ~~> <-> {SF} e. dom ~~> ) )",
    steps=[
        ("r", "reccld", "3 4"),
        ("rn", "recne0d", "3 4"),
        ("c", "adantr", "3", f"|- ( {P} -> C e. CC )"),
        ("n", "adantr", "4", f"|- ( {P} -> C =/= 0 )"),
        ("d", "divrec2d", "5 c n"),
        ("e", "eqtrd", "6 d"),
        ("qed", "cvgmulc2b", "1 2 r rn 5 e"),
    ],
    dvlines=dv("k", "C F G M Z ph"),
)

# The value ( ( n e. NN0 |-> ( ( 1 / 2 ) ^ n ) ) ` k ) under a context ctx
# that proves k e. NN0 by the step tag + "k".
def hval(tag, ctx):
    """Steps for ( ctx -> ( HN ` k ) = ( ( 1 / 2 ) ^ k ) )."""
    return [
        (tag + "h", "a1i", "hc", f"|- ( {ctx} -> {HALF} e. CC )"),
        (tag + "c", "expcld", f"{tag}h {tag}k"),
        (tag + "q", "eqid", "", f"|- {HN} = {HN}"),
        (tag + "s", "oveq2", "",
         f"|- ( n = k -> ( {HALF} ^ n ) = ( {HALF} ^ k ) )"),
        (tag, "fvmptd3", f"{tag}q {tag}s {tag}k {tag}c"),
    ]


T = "( T. /\\ k e. NN0 )"

cvggeohalf = dict(
    label="cvggeohalf", lean="summable__geometric__two", module=SBASIC,
    text="The geometric series 1 + 1/2 + 1/4 + ... converges.  "
    "Compare ~ isumgeohalf .",
    hyps=[],
    concl=f"|- seq 0 ( + , {HN} ) e. dom ~~>",
    steps=[
        ("hc", "halfcn", ""),
        ("h", "a1i", "hc", f"|- ( T. -> {HALF} e. CC )"),
        ("h0", "halfge0", ""),
        ("hr", "halfre", ""),
        ("ai", "absidi", "hr",
         f"|- ( 0 <_ {HALF} -> ( abs ` {HALF} ) = {HALF} )"),
        ("a", "ax-mp", "h0 ai"),
        ("h1", "halflt1", ""),
        ("lti", "eqbrtri", "a h1"),
        ("lt", "a1i", "lti", f"|- ( T. -> ( abs ` {HALF} ) < 1 )"),
        ("vk", "simpr", "", f"|- ( {T} -> k e. NN0 )"),
    ] + hval("v", T) + [
        ("g", "cvggeo", "h lt v"),
        ("qed", "mptru", "g"),
    ],
    dvlines=["$d k n $."],
)

Q = "( ph /\\ k e. NN0 )"
A2 = "( A / 2 )"
TK = "( 2 ^ k )"

isumgeohalf2 = dict(
    label="isumgeohalf2", lean="tsum__geometric__two'", module=SBASIC,
    text="The series A/2 + A/4 + A/8 + ... sums to ` A ` .  Mathlib "
    "states it for real numbers.  Compare ~ geo2lim and ~ isumgeohalf .",
    hyps=[("1", "|- ( ph -> A e. CC )")],
    concl=f"|- ( ph -> sum_ k e. NN0 ( {A2} / {TK} ) = A )",
    steps=[
        ("hc", "halfcn", ""),
        ("vk", "simpr", "", f"|- ( {Q} -> k e. NN0 )"),
    ] + hval("v", Q) + [
        ("nz", "nn0uz", ""),
        ("z0", "0zd", "", "|- ( ph -> 0 e. ZZ )"),
        ("cgi", "cvggeohalf", "", f"|- seq 0 ( + , {HN} ) e. dom ~~>"),
        ("cg", "a1i", "cgi", f"|- ( ph -> seq 0 ( + , {HN} ) e. dom ~~> )"),
        ("2c", "2cnd", "", "|- ( ph -> 2 e. CC )"),
        ("2ni", "2ne0", ""),
        ("2n", "a1i", "2ni", "|- ( ph -> 2 =/= 0 )"),
        ("ac", "divcld", "1 2c 2n"),
        ("mi", "isummulc2", "nz z0 v vc cg ac"),
        # Termwise ( A / 2 ) x. ( ( 1 / 2 ) ^ k ) = ( A / 2 ) / ( 2 ^ k ) .
        ("q2c", "2cnd", "", f"|- ( {Q} -> 2 e. CC )"),
        ("q2n", "a1i", "2ni", f"|- ( {Q} -> 2 =/= 0 )"),
        ("qkz", "nn0zd", "vk"),
        ("er", "exprecd", "q2c q2n qkz"),
        ("e1", "oveq2d", "er",
         f"|- ( {Q} -> ( {A2} x. ( {HALF} ^ k ) ) = "
         f"( {A2} x. ( 1 / {TK} ) ) )"),
        ("qa", "adantr", "ac", f"|- ( {Q} -> {A2} e. CC )"),
        ("tc", "expcld", "q2c vk"),
        ("tn", "expne0d", "q2c q2n qkz"),
        ("e2", "divrecd", "qa tc tn"),
        ("e3", "eqtr4d", "e1 e2"),
        ("se", "sumeq2dv", "e3",
         f"|- ( ph -> sum_ k e. NN0 ( {A2} x. ( {HALF} ^ k ) ) = "
         f"sum_ k e. NN0 ( {A2} / {TK} ) )"),
        ("l1", "eqtrd", "mi se"),
        ("gh", "isumgeohalf", "", f"|- sum_ k e. NN0 ( {HALF} ^ k ) = 2"),
        ("l2", "oveq2i", "gh",
         f"|- ( {A2} x. sum_ k e. NN0 ( {HALF} ^ k ) ) = ( {A2} x. 2 )"),
        ("dc", "divcan1d", "1 2c 2n"),
        ("l3", "eqtrid", "l2 dc"),
        ("qed", "eqtr3d", "l1 l3"),
    ],
    dvlines=["$d k n $.", "$d k A $.", "$d k ph $."],
)

PU = "( ph /\\ k e. ( ZZ>= ` M ) )"

isumlt2 = dict(
    label="isumlt2", lean="Summable.tsum__lt__tsum__of__nonneg", module=REAL,
    text="Strict comparison of infinite sums of nonnegative real numbers: "
    "only the larger series needs to converge.  Compare ~ isumlt .",
    hyps=[HZ, HM, ("3", f"|- ( {P} -> {FK} = A )"),
          ("4", f"|- ( {P} -> A e. RR )"),
          ("5", f"|- ( {P} -> {GK} = B )"),
          ("6", f"|- ( {P} -> B e. RR )"),
          ("7", f"|- ( {P} -> A <_ B )"),
          ("8", f"|- ( {P} -> 0 <_ A )"),
          ("9", f"|- ( ph -> {SG} e. dom ~~> )"),
          ("10", "|- ( k = N -> A = C )"),
          ("11", "|- ( k = N -> B = D )"),
          ("12", "|- ( ph -> N e. Z )"),
          ("13", "|- ( ph -> C < D )")],
    concl=f"|- ( ph -> sum_ k e. Z A < sum_ k e. Z B )",
    steps=[
        ("mu", "uzid", "", "|- ( M e. ZZ -> M e. ( ZZ>= ` M ) )"),
        ("m1", "syl", "2 mu"),
        ("mz", "eleqtrrdi", "m1 1", "|- ( ph -> M e. Z )"),
        ("fr", "eqeltrd", "3 4"),
        ("gr", "eqeltrd", "5 6"),
        ("uk", "simpr", "", f"|- ( {PU} -> k e. ( ZZ>= ` M ) )"),
        ("uz", "eleqtrrdi", "uk 1", f"|- ( {PU} -> k e. Z )"),
        ("up", "simpl", "", f"|- ( {PU} -> ph )"),
        ("f0", "breqtrrd", "8 3"),
        ("u0", "syl2anc", "up uz f0"),
        ("le", "breq12d", "3 5",
         f"|- ( {P} -> ( {FK} <_ {GK} <-> A <_ B ) )"),
        ("fg", "mpbird", "7 le"),
        ("ul", "syl2anc", "up uz fg"),
        ("fd", "cvgcmp", "1 mz gr fr 9 u0 ul"),
        ("qed", "isumlt", "1 2 3 4 5 6 7 fd 9 10 11 12 13"),
    ],
    dvlines=dv("k", "C D F G M N Z ph"),
)

ALL = [cvgmulc1, cvgmulc1b, cvgdivcb, cvggeohalf, isumgeohalf2, isumlt2]
