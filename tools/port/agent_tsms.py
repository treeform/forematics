"""Unordered infinite sums: finite sums, single terms, constant factors."""
AUTHOR = "opus"
DEFS = "Mathlib.Topology.Algebra.InfiniteSum.Defs"
BASIC = "Mathlib.Topology.Algebra.InfiniteSum.Basic"
GROUP = "Mathlib.Topology.Algebra.InfiniteSum.Group"
RING = "Mathlib.Topology.Algebra.InfiniteSum.Ring"
MODULE = "Mathlib.Topology.Algebra.InfiniteSum.Module"

HB = ("b", "|- B = ( Base ` G )")
HZ = ("z", "|- .0. = ( 0g ` G )")
H1 = ("1", "|- ( ph -> G e. CMnd )")
H2 = ("2", "|- ( ph -> G e. TopSp )")
HA = ("a", "|- ( ph -> A e. V )")
HF = ("f", "|- ( ph -> F : A --> B )")
Z0 = "( 0g ` G )"
ZE = ("ze", "eqid", "", f"|- {Z0} = {Z0}")


def thm(label, lean, module, text, hyps, concl, steps, dv=None):
    """Packs one theorem."""
    d = dict(label=label, lean=lean, module=module, text=text,
             hyps=list(hyps), concl=concl, steps=steps)
    if dv:
        d["dvlines"] = dv
    return d


tsmsfi = thm(
    "tsmsfi", "hasSum__fintype", DEFS,
    "A function on a finite index set sums to its finite group sum.  "
    "Compare ~ tsmsid .",
    [HB, H1, H2, ("a", "|- ( ph -> A e. Fin )"), HF],
    "|- ( ph -> ( G gsum F ) e. ( G tsums F ) )",
    [
        ZE,
        ("zv", "fvexd", "", f"|- ( ph -> {Z0} e. _V )"),
        ("fs", "fdmfifsupp", "f a zv", f"|- ( ph -> F finSupp {Z0} )"),
        ("qed", "tsmsid", "b ze 1 2 a f fs"),
    ],
)

tsmspt = thm(
    "tsmspt", "hasSum__single", BASIC,
    "A function whose support is contained in the singleton ` { X } ` sums "
    "to its value at ` X ` .  Compare ~ gsumpt .",
    [HB, HZ, H1, H2, HA, ("x", "|- ( ph -> X e. A )"), HF,
     ("s", "|- ( ph -> ( F supp .0. ) C_ { X } )")],
    "|- ( ph -> ( F ` X ) e. ( G tsums F ) )",
    [
        ("gm0", "cmnmnd", "", "|- ( G e. CMnd -> G e. Mnd )"),
        ("gm", "syl", "1 gm0"),
        ("gs", "gsumpt", "b z gm a x f s"),
        ("sn0", "snfi", "", "|- { X } e. Fin"),
        ("sn", "a1i", "sn0", "|- ( ph -> { X } e. Fin )"),
        ("fin", "ssfid", "sn s"),
        ("zv0", "fvexi", "z", "|- .0. e. _V"),
        ("zv", "a1i", "zv0", "|- ( ph -> .0. e. _V )"),
        ("fv", "fexd", "f a"),
        ("fun", "ffund", "f"),
        ("fs", "isfsuppd", "fv zv fun fin"),
        ("id", "tsmsid", "b z 1 2 a f fs"),
        ("qed", "eqeltrrd", "gs id"),
    ],
)

tsmssn = thm(
    "tsmssn", "hasProd__unique", BASIC,
    "A function on a singleton sums to its only value.  Compare "
    "~ tsmspt .",
    [HB, H1, H2, ("x", "|- ( ph -> X e. V )"),
     ("f", "|- ( ph -> F : { X } --> B )")],
    "|- ( ph -> ( F ` X ) e. ( G tsums F ) )",
    [
        ZE,
        ("sn0", "snex", "", "|- { X } e. _V"),
        ("sn", "a1i", "sn0", "|- ( ph -> { X } e. _V )"),
        ("xs0", "snidg", "", "|- ( X e. V -> X e. { X } )"),
        ("xs", "syl", "x xs0"),
        ("dm", "fdm", "", "|- ( F : { X } --> B -> dom F = { X } )"),
        ("dm1", "syl", "f dm"),
        ("ss0", "suppssdm", "", f"|- ( F supp {Z0} ) C_ dom F"),
        ("ss1", "a1i", "ss0", f"|- ( ph -> ( F supp {Z0} ) C_ dom F )"),
        ("ss", "sseqtrd", "ss1 dm1"),
        ("qed", "tsmspt", "b ze 1 2 sn xs f ss"),
    ],
)

IF = "if ( x = X , C , .0. )"
tsmsite = thm(
    "tsmsite", "hasSum__ite__eq", BASIC,
    "The function which is ` C ` at ` X ` and zero elsewhere sums to "
    "` C ` .  Compare ~ gsummptif1n0 .",
    [HB, HZ, H1, H2, HA, ("x", "|- ( ph -> X e. A )"),
     ("c", "|- ( ph -> C e. B )"),
     ("f", f"|- F = ( x e. A |-> {IF} )")],
    "|- ( ph -> C e. ( G tsums F ) )",
    [
        ("gm0", "cmnmnd", "", "|- ( G e. CMnd -> G e. Mnd )"),
        ("gm", "syl", "1 gm0"),
        ("cb", "eleqtrdi", "c b"),
        ("gs", "gsummptif1n0", "z gm a x f cb"),
        ("zv0", "fvexi", "z", "|- .0. e. _V"),
        ("zv", "a1i", "zv0", "|- ( ph -> .0. e. _V )"),
        ("fs", "sniffsupp", "a zv f"),
        ("zb0", "mndidcl", "b z", "|- ( G e. Mnd -> .0. e. B )"),
        ("zb", "syl", "gm zb0"),
        ("ic", "ifcld", "c zb", f"|- ( ph -> {IF} e. B )"),
        ("ic2", "adantr", "ic", f"|- ( ( ph /\\ x e. A ) -> {IF} e. B )"),
        ("ff", "fmptd", "ic2 f"),
        ("id", "tsmsid", "b z 1 2 a ff fs"),
        ("qed", "eqeltrrd", "gs id"),
    ],
    ["$d x A $.", "$d x B $.", "$d x C $.", "$d x G $.", "$d x X $.",
     "$d x ph $.", "$d x .0. $."],
)

tsmsemp = thm(
    "tsmsemp", "hasProd__empty", BASIC,
    "The empty function sums to zero.  Compare ~ tsms0 .",
    [HZ, H1, H2],
    "|- ( ph -> .0. e. ( G tsums (/) ) )",
    [
        ("e0", "0ex", "", "|- (/) e. _V"),
        ("e", "a1i", "e0", "|- ( ph -> (/) e. _V )"),
        ("t", "tsms0", "z 1 2 e",
         "|- ( ph -> .0. e. ( G tsums ( x e. (/) |-> .0. ) ) )"),
        ("m", "mpt0", "", "|- ( x e. (/) |-> .0. ) = (/)"),
        ("o", "oveq2i", "m", "|- ( G tsums ( x e. (/) |-> .0. ) ) = "
         "( G tsums (/) )"),
        ("qed", "eleqtrdi", "t o"),
    ],
    ["$d x G $.", "$d x ph $.", "$d x .0. $."],
)

tsmsdif = thm(
    "tsmsdif", "HasProd.mul__compl", BASIC,
    "If the restrictions of ` F ` to ` C ` and to its complement sum to "
    "` X ` and ` Y ` , then ` F ` sums to ` ( X .+ Y ) ` .  Compare "
    "~ tsmssplit .",
    [HB, ("p", "|- .+ = ( +g ` G )"), H1, ("2", "|- ( ph -> G e. TopMnd )"),
     HA, HF, ("c", "|- ( ph -> C C_ A )"),
     ("x", "|- ( ph -> X e. ( G tsums ( F |` C ) ) )"),
     ("y", "|- ( ph -> Y e. ( G tsums ( F |` ( A \\ C ) ) ) )")],
    "|- ( ph -> ( X .+ Y ) e. ( G tsums F ) )",
    [
        ("d0", "disjdif", "", "|- ( C i^i ( A \\ C ) ) = (/)"),
        ("d", "a1i", "d0", "|- ( ph -> ( C i^i ( A \\ C ) ) = (/) )"),
        ("u0", "undif", "",
         "|- ( C C_ A <-> ( C u. ( A \\ C ) ) = A )"),
        ("u1", "sylib", "c u0"),
        ("u", "eqcomd", "u1"),
        ("qed", "tsmssplit", "b p 1 2 a f x y d u"),
    ],
)



def cmul(label, lean, module, text, hyps, g, b, ex, pre, bh="b",
         cmn="cm", extra=()):
    """Sums under a continuous additive map ` y |-> ex(y) ` of ` g ` ,
    from ~ tsmsmhm .  ` pre ` must provide steps cm, tp, mh, cn."""
    m = f"( y e. {b} |-> {ex('y')} )"
    fm = "( x e. A |-> C )"
    j = f"( TopOpen ` {g} )"
    concl = (f"|- ( ph -> {ex('X')} e. ( {g} tsums "
             f"( x e. A |-> {ex('C')} ) ) )")
    steps = pre + [
        ("je", "eqid", "", f"|- {j} = {j}"),
        ("fe", "eqid", "", f"|- {fm} = {fm}"),
        ("ff", "fmptd", "c fe", f"|- ( ph -> {fm} : A --> {b} )"),
        ("tm", "tsmsmhm", f"{bh} je je {cmn} tp {cmn} tp mh cn a ff x",
         f"|- ( ph -> ( {m} ` X ) e. ( {g} tsums ( {m} o. {fm} ) ) )"),
        ("cl", "tsmscl", f"{bh} {cmn} tp a ff"),
        ("xb", "sseldd", "cl x"),
        ("me", "eqid", "", f"|- {m} = {m}"),
        ("sbx", "oveq2" if ex('y').startswith("( Q") else "oveq1", "",
         f"|- ( y = X -> {ex('y')} = {ex('X')} )"),
        ("ov", "ovex", "", f"|- {ex('X')} e. _V"),
        ("fv0", "fvmpt", "sbx me ov",
         f"|- ( X e. {b} -> ( {m} ` X ) = {ex('X')} )"),
        ("fv", "syl", "xb fv0"),
        ("fd", "eqidd", "", f"|- ( ph -> {fm} = {fm} )"),
        ("md", "eqidd", "", f"|- ( ph -> {m} = {m} )"),
        ("sbc", "oveq2" if ex('y').startswith("( Q") else "oveq1", "",
         f"|- ( y = C -> {ex('y')} = {ex('C')} )"),
        ("co", "fmptco", "c fd md sbc"),
        ("co2", "oveq2d", "co",
         f"|- ( ph -> ( {g} tsums ( {m} o. {fm} ) ) = ( {g} tsums "
         f"( x e. A |-> {ex('C')} ) ) )"),
        ("e1", "eleqtrd", "tm co2"),
        ("qed", "eqeltrrd", "fv e1"),
    ]
    dv = ["$d x y A $.", f"$d x y {b} $.", f"$d x y {g} $.", "$d x y ph $.",
          "$d x y X $.", "$d x y Q $.", "$d y C $.", "$d x y .x. $."]
    dv += list(extra)
    return thm(label, lean, module, text, hyps, concl, steps, dv)


def ring_pre(ghm, left):
    j = "( TopOpen ` R )"
    m = ("( y e. B |-> ( Q .x. y ) )" if left
         else "( y e. B |-> ( y .x. Q ) )")
    return [
        ("rg0", "trgring", "", "|- ( R e. TopRing -> R e. Ring )"),
        ("rg", "syl", "r rg0"),
        ("cm0", "ringcmn", "", "|- ( R e. Ring -> R e. CMnd )"),
        ("cm", "syl", "rg cm0"),
        ("tp0", "trgtps", "", "|- ( R e. TopRing -> R e. TopSp )"),
        ("tp", "syl", "r tp0"),
        ("gh0", ghm, "b t", f"|- ( ( R e. Ring /\\ Q e. B ) -> {m} e. "
         "( R GrpHom R ) )"),
        ("gh", "syl2anc", "rg y gh0"),
        ("mh0", "ghmmhm", "", f"|- ( {m} e. ( R GrpHom R ) -> {m} e. "
         "( R MndHom R ) )"),
        ("mh", "syl", "gh mh0"),
        ("jj", "eqid", "", f"|- {j} = {j}"),
        ("tmd0", "trgtmd2", "", "|- ( R e. TopRing -> R e. TopMnd )"),
        ("tmd", "syl", "r tmd0"),
        ("ton0", "tmdtopon", "jj b",
         f"|- ( R e. TopMnd -> {j} e. ( TopOn ` B ) )"),
        ("ton", "syl", "tmd ton0"),
        ("cc", "cnmptc", "ton ton y",
         f"|- ( ph -> ( y e. B |-> Q ) e. ( {j} Cn {j} ) )"),
        ("ci", "cnmptid", "ton",
         f"|- ( ph -> ( y e. B |-> y ) e. ( {j} Cn {j} ) )"),
        ("cn", "cnmpt1mulr", "jj t r ton cc ci" if left
         else "jj t r ton ci cc", f"|- ( ph -> {m} e. ( {j} Cn {j} ) )"),
    ]


RH = [("b", "|- B = ( Base ` R )"), ("t", "|- .x. = ( .r ` R )"),
      ("r", "|- ( ph -> R e. TopRing )"), HA,
      ("c", "|- ( ( ph /\\ x e. A ) -> C e. B )"),
      ("x", "|- ( ph -> X e. ( R tsums ( x e. A |-> C ) ) )"),
      ("y", "|- ( ph -> Q e. B )")]

tsmsmulc2 = cmul(
    "tsmsmulc2", "HasSum.mul__left", RING,
    "Multiplying every term of an infinite sum on the left by a constant "
    "multiplies the sum, in a topological ring.  Compare ~ isummulc2 .",
    RH, "R", "B", lambda v: f"( Q .x. {v} )", ring_pre("ringlghm", True))
tsmsmulc1 = cmul(
    "tsmsmulc1", "HasSum.mul__right", RING,
    "Multiplying every term of an infinite sum on the right by a constant "
    "multiplies the sum, in a topological ring.  Compare ~ isummulc1 .",
    RH, "R", "B", lambda v: f"( {v} .x. Q )", ring_pre("ringrghm", False))

JW = "( TopOpen ` W )"
KF = "( TopOpen ` F )"
MV = "( y e. V |-> ( Q .x. y ) )"
tsmsvsca = cmul(
    "tsmsvsca", "HasSum.const__smul", MODULE,
    "Multiplying every term of an infinite sum by a fixed scalar "
    "multiplies the sum, in a topological module.  Compare ~ tsmsmulc2 .",
    [("v", "|- V = ( Base ` W )"), ("f", "|- F = ( Scalar ` W )"),
     ("s", "|- .x. = ( .s ` W )"), ("k", "|- K = ( Base ` F )"),
     ("w", "|- ( ph -> W e. TopMod )"), ("a", "|- ( ph -> A e. U )"),
     ("c", "|- ( ( ph /\\ x e. A ) -> C e. V )"),
     ("x", "|- ( ph -> X e. ( W tsums ( x e. A |-> C ) ) )"),
     ("y", "|- ( ph -> Q e. K )")],
    "W", "V", lambda v: f"( Q .x. {v} )",
    [
        ("lm0", "tlmlmod", "", "|- ( W e. TopMod -> W e. LMod )"),
        ("lm", "syl", "w lm0"),
        ("ab0", "lmodabl", "", "|- ( W e. LMod -> W e. Abel )"),
        ("ab", "syl", "lm ab0"),
        ("cm0", "ablcmn", "", "|- ( W e. Abel -> W e. CMnd )"),
        ("cm", "syl", "ab cm0"),
        ("tp0", "tlmtps", "", "|- ( W e. TopMod -> W e. TopSp )"),
        ("tp", "syl", "w tp0"),
        ("gh0", "lmodvsghm", "v f s k", f"|- ( ( W e. LMod /\\ Q e. K ) -> "
         f"{MV} e. ( W GrpHom W ) )"),
        ("gh", "syl2anc", "lm y gh0"),
        ("mh0", "ghmmhm", "", f"|- ( {MV} e. ( W GrpHom W ) -> {MV} e. "
         "( W MndHom W ) )"),
        ("mh", "syl", "gh mh0"),
        ("jj", "eqid", "", f"|- {JW} = {JW}"),
        ("tmd0", "tlmtmd", "", "|- ( W e. TopMod -> W e. TopMnd )"),
        ("tmd", "syl", "w tmd0"),
        ("ton0", "tmdtopon", "jj v",
         f"|- ( W e. TopMnd -> {JW} e. ( TopOn ` V ) )"),
        ("ton", "syl", "tmd ton0"),
        ("kj", "eqid", "", f"|- {KF} = {KF}"),
        ("kt0", "tlmscatps", "f", "|- ( W e. TopMod -> F e. TopSp )"),
        ("kt1", "syl", "w kt0"),
        ("kt2", "istps", "k kj",
         f"|- ( F e. TopSp <-> {KF} e. ( TopOn ` K ) )"),
        ("kt", "sylib", "kt1 kt2"),
        ("cc", "cnmptc", "ton kt y",
         f"|- ( ph -> ( y e. V |-> Q ) e. ( {JW} Cn {KF} ) )"),
        ("ci", "cnmptid", "ton",
         f"|- ( ph -> ( y e. V |-> y ) e. ( {JW} Cn {JW} ) )"),
        ("cn", "cnmpt1vsca", "f s jj kj w ton cc ci",
         f"|- ( ph -> {MV} e. ( {JW} Cn {JW} ) )"),
    ], bh="v", extra=["$d x y F $.", "$d x y K $."])

MG = "( y e. B |-> ( Q .x. y ) )"
JG = "( TopOpen ` G )"
tsmsmulg = cmul(
    "tsmsmulg", "HasProd.pow", BASIC,
    "Multiplying every term of an infinite sum by a fixed nonnegative "
    "integer multiplies the sum, in a commutative topological monoid.  "
    "Compare ~ tsmsadd .",
    [HB, ("t", "|- .x. = ( .g ` G )"), H1,
     ("2", "|- ( ph -> G e. TopMnd )"), HA,
     ("c", "|- ( ( ph /\\ x e. A ) -> C e. B )"),
     ("x", "|- ( ph -> X e. ( G tsums ( x e. A |-> C ) ) )"),
     ("y", "|- ( ph -> Q e. NN0 )")],
    "G", "B", lambda v: f"( Q .x. {v} )",
    [
        ("tp0", "tmdtps", "", "|- ( G e. TopMnd -> G e. TopSp )"),
        ("tp", "syl", "2 tp0"),
        ("mh0", "mulgmhm", "b t", f"|- ( ( G e. CMnd /\\ Q e. NN0 ) -> "
         f"{MG} e. ( G MndHom G ) )"),
        ("mh", "syl2anc", "1 y mh0"),
        ("jj", "eqid", "", f"|- {JG} = {JG}"),
        ("cn0", "tmdmulg", "jj t b", f"|- ( ( G e. TopMnd /\\ Q e. NN0 ) -> "
         f"{MG} e. ( {JG} Cn {JG} ) )"),
        ("cn", "syl2anc", "2 y cn0"),
    ], cmn="1")

IQ = "( ( invr ` R ) ` Q )"
TR = "( .r ` R )"
tsmsdivc = thm(
    "tsmsdivc", "HasSum.div__const", RING,
    "Dividing every term of an infinite sum by a unit divides the sum, in "
    "a topological ring.  Compare ~ isumdivc .",
    [("b", "|- B = ( Base ` R )"), ("d", "|- ./ = ( /r ` R )"),
     ("u", "|- U = ( Unit ` R )"), ("r", "|- ( ph -> R e. TopRing )"), HA,
     ("c", "|- ( ( ph /\\ x e. A ) -> C e. B )"),
     ("x", "|- ( ph -> X e. ( R tsums ( x e. A |-> C ) ) )"),
     ("y", "|- ( ph -> Q e. U )")],
    "|- ( ph -> ( X ./ Q ) e. ( R tsums ( x e. A |-> ( C ./ Q ) ) ) )",
    [
        ("te", "eqid", "", f"|- {TR} = {TR}"),
        ("ie", "eqid", "", "|- ( invr ` R ) = ( invr ` R )"),
        ("rg0", "trgring", "", "|- ( R e. TopRing -> R e. Ring )"),
        ("rg", "syl", "r rg0"),
        ("iu0", "unitinvcl", "u ie", f"|- ( ( R e. Ring /\\ Q e. U ) -> "
         f"{IQ} e. U )"),
        ("iu", "syl2anc", "rg y iu0"),
        ("us", "unitss", "b u"),
        ("ib", "sselid", "us iu"),
        ("m", "tsmsmulc1", "b te r a c x ib"),
        ("dv0", "dvrval", "b te u ie d", f"|- ( ( C e. B /\\ Q e. U ) -> "
         f"( C ./ Q ) = ( C {TR} {IQ} ) )"),
        ("ya", "adantr", "y", "|- ( ( ph /\\ x e. A ) -> Q e. U )"),
        ("dvx", "syl2anc", "c ya dv0"),
        ("mp", "mpteq2dva", "dvx"),
        ("o", "oveq2d", "mp", "|- ( ph -> ( R tsums ( x e. A |-> "
         "( C ./ Q ) ) ) = ( R tsums ( x e. A |-> "
         f"( C {TR} {IQ} ) ) ) )"),
        ("e1", "eleqtrrd", "m o"),
        ("cm0", "ringcmn", "", "|- ( R e. Ring -> R e. CMnd )"),
        ("cm", "syl", "rg cm0"),
        ("tp0", "trgtps", "", "|- ( R e. TopRing -> R e. TopSp )"),
        ("tp", "syl", "r tp0"),
        ("fe", "eqid", "", "|- ( x e. A |-> C ) = ( x e. A |-> C )"),
        ("ff", "fmptd", "c fe", "|- ( ph -> ( x e. A |-> C ) : A --> B )"),
        ("cl", "tsmscl", "b cm tp a ff"),
        ("xb", "sseldd", "cl x"),
        ("dv1", "dvrval", "b te u ie d", f"|- ( ( X e. B /\\ Q e. U ) -> "
         f"( X ./ Q ) = ( X {TR} {IQ} ) )"),
        ("dx", "syl2anc", "xb y dv1"),
        ("qed", "eqeltrd", "dx e1"),
    ],
    ["$d x A $.", "$d x B $.", "$d x R $.", "$d x ph $.", "$d x X $.",
     "$d x Q $.", "$d x U $.", "$d x ./ $."],
)

ALL = [tsmsfi, tsmspt, tsmssn, tsmsite, tsmsemp, tsmsdif, tsmsmulc2,
       tsmsmulc1, tsmsvsca, tsmsmulg, tsmsdivc]
