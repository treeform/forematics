"""Sizes of finite sets, third pass: counting by fibers and double
counting (Mathlib.Algebra.BigOperators.Group.Finset.Basic,
Algebra.Order.BigOperators.Group.Finset, Combinatorics.Enumerative.
DoubleCounting)."""
AUTHOR = "opus"
BOB = "Mathlib.Algebra.BigOperators.Group.Finset.Basic"
OBO = "Mathlib.Algebra.Order.BigOperators.Group.Finset"
DC = "Mathlib.Combinatorics.Enumerative.DoubleCounting"


def H(x):
    """Returns the size of a class."""
    return f"( # ` {x} )"


def rabre(tag, ctx, base, var, cond, fin):
    """Steps from ` ( ph -> base e. Fin ) ` (step fin) to the size of
    ` { var e. base | cond } ` being real in context ctx, ending in step
    tag."""
    r = f"{{ {var} e. {base} | {cond} }}"
    return [
        (tag + "f0", "rabfi", "", f"|- ( {base} e. Fin -> {r} e. Fin )"),
        (tag + "f1", "syl", f"{fin} {tag}f0", f"|- ( ph -> {r} e. Fin )"),
        (tag + "f", "adantr", tag + "f1", f"|- ( {ctx} -> {r} e. Fin )"),
        (tag + "h0", "hashcl", "", f"|- ( {r} e. Fin -> {H(r)} e. NN0 )"),
        (tag + "h", "syl", f"{tag}f {tag}h0", f"|- ( {ctx} -> {H(r)} e. NN0 )"),
        (tag, "nn0red", tag + "h", f"|- ( {ctx} -> {H(r)} e. RR )"),
    ]


FIB = "{ x e. A | ( F ` x ) = y }"
HF = H(FIB)
SF = f"sum_ y e. B {HF}"
HA, HB = H("A"), H("B")
HYF = [
    ("hf", "|- ( ph -> F : A --> B )"),
    ("ha", "|- ( ph -> A e. Fin )"),
    ("hb", "|- ( ph -> B e. Fin )"),
]
DVF = ["$d x y A $.", "$d x y B $.", "$d x y F $.", "$d x y ph $."]
PY = "( ph /\\ y e. B )"

hashfiber = dict(
    label="hashfiber", lean="Finset.card__eq__sum__card__fiberwise", module=BOB,
    text="The size of a finite set is the sum of the sizes of the fibers of "
    "a function from it to a finite set.  Compare ~ hashrabrex .",
    hyps=HYF, concl=f"|- ( ph -> {HA} = {SF} )",
    steps=[
        ("s1", "rabfi", "", f"|- ( A e. Fin -> {FIB} e. Fin )"),
        ("s2", "syl", "ha s1"),
        ("s3", "adantr", "s2", f"|- ( {PY} -> {FIB} e. Fin )"),
        ("s4", "invdisjrab", "", f"|- Disj_ y e. B {FIB}"),
        ("s5", "a1i", "s4", f"|- ( ph -> Disj_ y e. B {FIB} )"),
        ("s6", "hashrabrex", "hb s3 s5", "|- ( ph -> ( # ` { x e. A | "
         f"E. y e. B ( F ` x ) = y }} ) = {SF} )"),
        ("t1", "ffvelcdmda", "hf",
         "|- ( ( ph /\\ x e. A ) -> ( F ` x ) e. B )"),
        ("t2", "clel5", "",
         "|- ( ( F ` x ) e. B <-> E. y e. B ( F ` x ) = y )"),
        ("t3", "sylib", "t1 t2"),
        ("t4", "ralrimiva", "t3",
         "|- ( ph -> A. x e. A E. y e. B ( F ` x ) = y )"),
        ("t5", "rabid2", "", "|- ( A = { x e. A | E. y e. B ( F ` x ) = y }"
         " <-> A. x e. A E. y e. B ( F ` x ) = y )"),
        ("t6", "sylibr", "t4 t5"),
        ("t7", "fveq2d", "t6", f"|- ( ph -> {HA} = ( # ` {{ x e. A | "
         "E. y e. B ( F ` x ) = y } ) )"),
        ("qed", "eqtrd", "t7 s6"),
    ],
    dvlines=DVF,
)

BN = "( ( # ` B ) x. N )"
hashfiberle = dict(
    label="hashfiberle", lean="Finset.card__le__mul__card__image__of__maps__to",
    module=OBO,
    text="If every fiber of a function from a finite set to a finite set "
    "has at most ` N ` elements, the domain has at most ` N ` times as many "
    "elements as the codomain.  Compare ~ hashfiber .",
    hyps=HYF + [
        ("hn", "|- ( ph -> N e. RR )"),
        ("hl", f"|- ( {PY} -> {HF} <_ N )"),
    ],
    concl=f"|- ( ph -> {HA} <_ {BN} )",
    steps=[
        ("e", "hashfiber", "hf ha hb", f"|- ( ph -> {HA} = {SF} )"),
        *rabre("r", PY, "A", "x", "( F ` x ) = y", "ha"),
        ("l", "fsumleconst", "hb r hn hl", f"|- ( ph -> {SF} <_ {BN} )"),
        ("qed", "eqbrtrd", "e l"),
    ],
    dvlines=DVF + ["$d x y N $."],
)

hashfiberge = dict(
    label="hashfiberge", lean="Finset.mul__card__image__le__card__of__maps__to",
    module=OBO,
    text="If every fiber of a function from a finite set to a finite set "
    "has at least ` N ` elements, the domain has at least ` N ` times as "
    "many elements as the codomain.  Compare ~ hashfiberle .",
    hyps=HYF + [
        ("hn", "|- ( ph -> N e. RR )"),
        ("hl", f"|- ( {PY} -> N <_ {HF} )"),
    ],
    concl=f"|- ( ph -> {BN} <_ {HA} )",
    steps=[
        ("e", "hashfiber", "hf ha hb", f"|- ( ph -> {HA} = {SF} )"),
        *rabre("r", PY, "A", "x", "( F ` x ) = y", "ha"),
        ("l", "fsumgeconst", "hb r hn hl", f"|- ( ph -> {BN} <_ {SF} )"),
        ("qed", "breqtrrd", "l e"),
    ],
    dvlines=DVF + ["$d x y N $."],
)

RA = "{ y e. B | x R y }"
RB = "{ x e. A | x R y }"
BX = "{ z e. B | x R z }"
DY = "{ w e. A | w R y }"
SA = f"sum_ x e. A {H(RA)}"
SB = f"sum_ y e. B {H(RB)}"
PX = "( ph /\\ x e. A )"
HYB = [
    ("ha", "|- ( ph -> A e. Fin )"),
    ("hb", "|- ( ph -> B e. Fin )"),
]
DVB = ["$d w x y z A $.", "$d w x y z B $.", "$d w x y z R $.",
       "$d w x y z ph $."]

hashbipart = dict(
    label="hashbipart",
    lean="Finset.sum__card__bipartiteAbove__eq__sum__card__bipartiteBelow",
    module=DC,
    text="Double counting: summing over ` A ` the number of elements of "
    "` B ` related to each element equals summing over ` B ` the number of "
    "elements of ` A ` related to each element.  Compare ~ fsumcom2 .",
    hyps=HYB, concl=f"|- ( ph -> {SA} = {SB} )",
    steps=[
        # Left side as a double sum of ones.
        ("c1b", "breq2", "", "|- ( y = z -> ( x R y <-> x R z ) )"),
        ("c1", "cbvrabv", "c1b", f"|- {RA} = {BX}"),
        ("c1h", "fveq2i", "c1", f"|- {H(RA)} = {H(BX)}"),
        ("bxf0", "rabfi", "", f"|- ( B e. Fin -> {BX} e. Fin )"),
        ("bxf1", "syl", "hb bxf0"),
        ("bxf", "adantr", "bxf1", f"|- ( {PX} -> {BX} e. Fin )"),
        ("o1", "1cnd", "", f"|- ( {PX} -> 1 e. CC )"),
        ("la0", "fsumconst", "", f"|- ( ( {BX} e. Fin /\\ 1 e. CC ) -> "
         f"sum_ y e. {BX} 1 = ( {H(BX)} x. 1 ) )"),
        ("la1", "syl2anc", "bxf o1 la0"),
        ("lah0", "hashcl", "", f"|- ( {BX} e. Fin -> {H(BX)} e. NN0 )"),
        ("lah1", "syl", "bxf lah0"),
        ("lah", "nn0cnd", "lah1", f"|- ( {PX} -> {H(BX)} e. CC )"),
        ("la2", "mulridd", "lah", f"|- ( {PX} -> ( {H(BX)} x. 1 ) = "
         f"{H(BX)} )"),
        ("la3", "eqtrd", "la1 la2"),
        ("la4", "eqtr4id", "c1h la3", f"|- ( {PX} -> {H(RA)} = "
         f"sum_ y e. {BX} 1 )"),
        ("la", "sumeq2dv", "la4", f"|- ( ph -> {SA} = "
         f"sum_ x e. A sum_ y e. {BX} 1 )"),
        # Swap the order of summation.
        ("m1a", "breq2", "", "|- ( z = y -> ( x R z <-> x R y ) )"),
        ("m1", "elrab", "m1a", f"|- ( y e. {BX} <-> ( y e. B /\\ x R y ) )"),
        ("m2a", "breq1", "", "|- ( w = x -> ( w R y <-> x R y ) )"),
        ("m2", "elrab", "m2a", f"|- ( x e. {DY} <-> ( x e. A /\\ x R y ) )"),
        ("m3", "anbi2i", "m1", f"|- ( ( x e. A /\\ y e. {BX} ) <-> "
         "( x e. A /\\ ( y e. B /\\ x R y ) ) )"),
        ("m4", "anbi2i", "m2", f"|- ( ( y e. B /\\ x e. {DY} ) <-> "
         "( y e. B /\\ ( x e. A /\\ x R y ) ) )"),
        ("m5", "an12", "", "|- ( ( x e. A /\\ ( y e. B /\\ x R y ) ) <-> "
         "( y e. B /\\ ( x e. A /\\ x R y ) ) )"),
        ("m6", "bitri", "m3 m5"),
        ("m7", "bitr4i", "m6 m4"),
        ("m8", "a1i", "m7", f"|- ( ph -> ( ( x e. A /\\ y e. {BX} ) <-> "
         f"( y e. B /\\ x e. {DY} ) ) )"),
        ("m9", "1cnd", "", f"|- ( ( ph /\\ ( x e. A /\\ y e. {BX} ) ) -> "
         "1 e. CC )"),
        ("m", "fsumcom2", "ha hb bxf m8 m9", f"|- ( ph -> "
         f"sum_ x e. A sum_ y e. {BX} 1 = sum_ y e. B sum_ x e. {DY} 1 )"),
        # Right side as a double sum of ones.
        ("c2b", "breq1", "", "|- ( x = w -> ( x R y <-> w R y ) )"),
        ("c2", "cbvrabv", "c2b", f"|- {RB} = {DY}"),
        ("c2h", "fveq2i", "c2", f"|- {H(RB)} = {H(DY)}"),
        ("dyf0", "rabfi", "", f"|- ( A e. Fin -> {DY} e. Fin )"),
        ("dyf1", "syl", "ha dyf0"),
        ("dyf", "adantr", "dyf1", f"|- ( {PY} -> {DY} e. Fin )"),
        ("o2", "1cnd", "", f"|- ( {PY} -> 1 e. CC )"),
        ("ra0", "fsumconst", "", f"|- ( ( {DY} e. Fin /\\ 1 e. CC ) -> "
         f"sum_ x e. {DY} 1 = ( {H(DY)} x. 1 ) )"),
        ("ra1", "syl2anc", "dyf o2 ra0"),
        ("rah0", "hashcl", "", f"|- ( {DY} e. Fin -> {H(DY)} e. NN0 )"),
        ("rah1", "syl", "dyf rah0"),
        ("rah", "nn0cnd", "rah1", f"|- ( {PY} -> {H(DY)} e. CC )"),
        ("ra2", "mulridd", "rah", f"|- ( {PY} -> ( {H(DY)} x. 1 ) = "
         f"{H(DY)} )"),
        ("ra3", "eqtrd", "ra1 ra2"),
        ("ra4", "eqtr4id", "c2h ra3", f"|- ( {PY} -> {H(RB)} = "
         f"sum_ x e. {DY} 1 )"),
        ("ra", "sumeq2dv", "ra4", f"|- ( ph -> {SB} = "
         f"sum_ y e. B sum_ x e. {DY} 1 )"),
        ("t", "eqtrd", "la m"),
        ("qed", "eqtr4d", "t ra"),
    ],
    dvlines=DVB,
)

AM = "( ( # ` A ) x. M )"
hashbipartle = dict(
    label="hashbipartle", lean="Finset.card__nsmul__le__card__nsmul", module=DC,
    text="Double counting bound: if each element of ` A ` is related to at "
    "least ` M ` elements of ` B ` and each element of ` B ` to at most "
    "` N ` elements of ` A ` , then ` A ` times ` M ` is at most ` B ` "
    "times ` N ` in size.  Compare ~ hashbipart .",
    hyps=HYB + [
        ("hm", "|- ( ph -> M e. RR )"),
        ("hn", "|- ( ph -> N e. RR )"),
        ("hl", f"|- ( {PX} -> M <_ {H(RA)} )"),
        ("hr", f"|- ( {PY} -> {H(RB)} <_ N )"),
    ],
    concl=f"|- ( ph -> {AM} <_ {BN} )",
    steps=[
        *rabre("r1", PX, "B", "y", "x R y", "hb"),
        *rabre("r2", PY, "A", "x", "x R y", "ha"),
        ("g", "fsumgeconst", "ha r1 hm hl", f"|- ( ph -> {AM} <_ {SA} )"),
        ("e", "hashbipart", "ha hb", f"|- ( ph -> {SA} = {SB} )"),
        ("g2", "breqtrd", "g e"),
        ("l", "fsumleconst", "hb r2 hn hr", f"|- ( ph -> {SB} <_ {BN} )"),
        ("xa0", "hashcl", "", f"|- ( A e. Fin -> {HA} e. NN0 )"),
        ("xa1", "syl", "ha xa0"),
        ("xa", "nn0red", "xa1"),
        ("x1", "remulcld", "xa hm", f"|- ( ph -> {AM} e. RR )"),
        ("x2", "fsumrecl", "hb r2", f"|- ( ph -> {SB} e. RR )"),
        ("xb0", "hashcl", "", f"|- ( B e. Fin -> {HB} e. NN0 )"),
        ("xb1", "syl", "hb xb0"),
        ("xb", "nn0red", "xb1"),
        ("x3", "remulcld", "xb hn", f"|- ( ph -> {BN} e. RR )"),
        ("qed", "letrd", "x1 x2 x3 g2 l"),
    ],
    dvlines=DVB + ["$d w x y z M $.", "$d w x y z N $."],
)


FZ = "{ w e. A | ( F ` w ) = z }"
DVP = ["$d w x y z A $.", "$d w x y z B $.", "$d w x y z F $.",
       "$d w x y z N $.", "$d w x y z ph $."]


def substeps():
    """Steps proving that the size of a fiber is at most ` N ` for ` z `
    iff it is for ` y ` when ` z = y ` (step s8)."""
    a, b = f"{H(FZ)} <_ N", f"{HF} <_ N"
    return [
        ("s1", "fveq2", "", "|- ( w = x -> ( F ` w ) = ( F ` x ) )"),
        ("s2", "eqeq1d", "s1", "|- ( w = x -> ( ( F ` w ) = z <-> "
         "( F ` x ) = z ) )"),
        ("s3", "cbvrabv", "s2", f"|- {FZ} = {{ x e. A | ( F ` x ) = z }}"),
        ("s4", "eqeq2", "", "|- ( z = y -> ( ( F ` x ) = z <-> "
         "( F ` x ) = y ) )"),
        ("s5", "rabbidv", "s4", "|- ( z = y -> { x e. A | ( F ` x ) = z } "
         f"= {FIB} )"),
        ("s6", "eqtrid", "s3 s5", f"|- ( z = y -> {FZ} = {FIB} )"),
        ("s7", "fveq2d", "s6", f"|- ( z = y -> {H(FZ)} = {HF} )"),
        ("s8", "breq1d", "s7", f"|- ( z = y -> ( {a} <-> {b} ) )"),
    ]


CHG = f"A. z e. B {H(FZ)} <_ N"
P2G = f"( ph /\\ {CHG} )"
hashfibexgt = dict(
    label="hashfibexgt",
    lean="Finset.exists__lt__card__fiber__of__mul__lt__card__of__maps__to",
    module="Mathlib.Combinatorics.Pigeonhole",
    text="Pigeonhole principle counted by fibers: if a finite set has more "
    "than ` N ` times as many elements as the finite codomain of a function "
    "on it, some fiber has more than ` N ` elements.  Compare "
    "~ hashfiberle .",
    hyps=HYF + [
        ("hn", "|- ( ph -> N e. RR )"),
        ("hl", f"|- ( ph -> {BN} < {HA} )"),
    ],
    concl=f"|- ( ph -> E. y e. B N < {HF} )",
    steps=[
        *substeps(),
        ("h1", "rspccva", "s8", f"|- ( ( {CHG} /\\ y e. B ) -> {HF} <_ N )"),
        ("h2", "adantll", "h1", f"|- ( ( {P2G} /\\ y e. B ) -> {HF} <_ N )"),
        ("a1", "adantr", "hf", f"|- ( {P2G} -> F : A --> B )"),
        ("a2", "adantr", "ha", f"|- ( {P2G} -> A e. Fin )"),
        ("a3", "adantr", "hb", f"|- ( {P2G} -> B e. Fin )"),
        ("a4", "adantr", "hn", f"|- ( {P2G} -> N e. RR )"),
        ("g", "hashfiberle", "a1 a2 a3 a4 h2",
         f"|- ( {P2G} -> {HA} <_ {BN} )"),
        ("g1", "ex", "g"),
        ("xa0", "hashcl", "", f"|- ( A e. Fin -> {HA} e. NN0 )"),
        ("xa1", "syl", "ha xa0"),
        ("xa", "nn0red", "xa1"),
        ("xb0", "hashcl", "", f"|- ( B e. Fin -> {HB} e. NN0 )"),
        ("xb1", "syl", "hb xb0"),
        ("xb", "nn0red", "xb1"),
        ("xbn", "remulcld", "xb hn", f"|- ( ph -> {BN} e. RR )"),
        ("n0", "ltnled", "xbn xa", f"|- ( ph -> ( {BN} < {HA} <-> "
         f"-. {HA} <_ {BN} ) )"),
        ("n", "mpbid", "hl n0"),
        ("c", "mtod", "n g1"),
        ("r0", "rexnal", "", f"|- ( E. z e. B -. {H(FZ)} <_ N <-> "
         f"-. {CHG} )"),
        ("r", "sylibr", "c r0"),
        ("v0", "notbid", "s8"),
        ("v1", "cbvrexv", "v0", f"|- ( E. z e. B -. {H(FZ)} <_ N <-> "
         f"E. y e. B -. {HF} <_ N )"),
        ("v", "sylib", "r v1"),
        *rabre("rf", PY, "A", "x", "( F ` x ) = y", "ha"),
        ("rn", "adantr", "hn", f"|- ( {PY} -> N e. RR )"),
        ("w0", "ltnled", "rn rf", f"|- ( {PY} -> ( N < {HF} <-> "
         f"-. {HF} <_ N ) )"),
        ("w", "rexbidva", "w0"),
        ("qed", "mpbird", "v w"),
    ],
    dvlines=DVP,
)

ALL = [
    hashfiber, hashfiberle, hashfiberge, hashbipart, hashbipartle,
    hashfibexgt,
]
