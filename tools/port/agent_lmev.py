"""Sequences that agree eventually, and eventually constant sequences."""
AUTHOR = "opus"
TENDSTO = "Mathlib.Order.Filter.Tendsto"
NHDS = "Mathlib.Topology.Neighborhoods"

HZ = ("z", "|- Z = ( ZZ>= ` M )")
HJ = ("j", "|- ( ph -> J e. ( TopOn ` X ) )")
HN = ("n", "|- ( ph -> N e. Z )")
UN = "( ZZ>= ` N )"
UM = "( ZZ>= ` M )"
LM = "( ~~>t ` J )"
PH = f"( ph /\\ k e. {UN} )"


def dvs(bound, others):
    """Returns distinct variable lines for one bound variable."""
    return [f"$d {bound} {v} $." for v in others]


def pm(name, f):
    """Returns steps proving ` f e. ( X ^pm CC ) ` from hypothesis name."""
    return [
        (name + "x0", "toponmax", "", "|- ( J e. ( TopOn ` X ) -> X e. J )"),
        (name + "x", "syl", "j " + name + "x0"),
        (name + "c0", "cnex", ""),
        (name + "c", "a1i", name + "c0", "|- ( ph -> CC e. _V )"),
        (name + "u", "uzssz", "", f"|- {UM} C_ ZZ"),
        (name + "w", "zsscn", ""),
        (name + "s0", "sstri", f"{name}u {name}w"),
        (name + "s1", "eqsstri", f"z {name}s0", "|- Z C_ CC"),
        (name + "s", "a1i", name + "s1", "|- ( ph -> Z C_ CC )"),
        (name + "p0", "elpm2r", "", f"|- ( ( ( X e. J /\\ CC e. _V ) /\\ "
         f"( {f} : Z --> X /\\ Z C_ CC ) ) -> {f} e. ( X ^pm CC ) )"),
        (name, "syl22anc", f"{name}x {name}c {name[0]} {name}s {name}p0"),
    ]


lmeq = dict(
    label="lmeq", lean="Filter.tendsto__congr'", module=TENDSTO,
    text="Two sequences that agree from some index ` N ` on have the same "
    "limits.  Compare ~ climeq and ~ lmres .",
    hyps=[
        HZ, HJ,
        ("f", "|- ( ph -> F : Z --> X )"),
        ("g", "|- ( ph -> G : Z --> X )"),
        HN,
        ("e", f"|- ( {PH} -> ( F ` k ) = ( G ` k ) )"),
    ],
    concl=f"|- ( ph -> ( F {LM} P <-> G {LM} P ) )",
    steps=pm("fp", "F") + [
        ("gpx0", "toponmax", "", "|- ( J e. ( TopOn ` X ) -> X e. J )"),
        ("gpx", "syl", "j gpx0"),
        ("gpp0", "elpm2r", "", "|- ( ( ( X e. J /\\ CC e. _V ) /\\ "
         "( G : Z --> X /\\ Z C_ CC ) ) -> G e. ( X ^pm CC ) )"),
        ("gp", "syl22anc", "gpx fpc g fps gpp0"),
        ("nm", "eleqtrdi", "n z", f"|- ( ph -> N e. {UM} )"),
        ("nz0", "eluzelz", "", f"|- ( N e. {UM} -> N e. ZZ )"),
        ("nz", "syl", "nm nz0"),
        ("r1", "lmres", "j fp nz",
         f"|- ( ph -> ( F {LM} P <-> ( F |` {UN} ) {LM} P ) )"),
        ("r2", "lmres", "j gp nz",
         f"|- ( ph -> ( G {LM} P <-> ( G |` {UN} ) {LM} P ) )"),
        ("ff", "ffnd", "f"),
        ("gf", "ffnd", "g"),
        ("ss0", "uzss", "", f"|- ( N e. {UM} -> {UN} C_ {UM} )"),
        ("ss1", "syl", "nm ss0"),
        ("ss", "sseqtrrdi", "ss1 z", f"|- ( ph -> {UN} C_ Z )"),
        ("rv0", "fvreseq", "", f"|- ( ( ( F Fn Z /\\ G Fn Z ) /\\ {UN} C_ Z )"
         f" -> ( ( F |` {UN} ) = ( G |` {UN} ) <-> A. k e. {UN} "
         f"( F ` k ) = ( G ` k ) ) )"),
        ("rv", "syl21anc", "ff gf ss rv0"),
        ("al", "ralrimiva", "e",
         f"|- ( ph -> A. k e. {UN} ( F ` k ) = ( G ` k ) )"),
        ("eq", "mpbird", "al rv"),
        ("br", "breq1d", "eq", f"|- ( ph -> ( ( F |` {UN} ) {LM} P <-> "
         f"( G |` {UN} ) {LM} P ) )"),
        ("b1", "bitrd", "r1 br"),
        ("qed", "bitr4d", "b1 r2"),
    ],
    dvlines=dvs("k", ["F", "G", "N", "ph"]),
)

CP = "( Z X. { P } )"
lmconstev = dict(
    label="lmconstev", lean="tendsto__atTop__of__eventually__const",
    module=NHDS,
    text="A sequence that is constant from some index ` N ` on converges to "
    "that constant value.  Compare ~ lmconst .",
    hyps=[
        HZ, HJ, HN,
        ("p", "|- ( ph -> P e. X )"),
        ("f", "|- ( ph -> F : Z --> X )"),
        ("e", f"|- ( {PH} -> ( F ` k ) = P )"),
    ],
    concl=f"|- ( ph -> F {LM} P )",
    steps=[
        ("nm", "eleqtrdi", "n z", f"|- ( ph -> N e. {UM} )"),
        ("mz0", "eluzel2", "", f"|- ( N e. {UM} -> M e. ZZ )"),
        ("mz", "syl", "nm mz0"),
        ("c0", "lmconst", "z", f"|- ( ( J e. ( TopOn ` X ) /\\ P e. X /\\ "
         f"M e. ZZ ) -> {CP} {LM} P )"),
        ("c", "syl3anc", "j p mz c0"),
        ("gf0", "fconst6g", "", f"|- ( P e. X -> {CP} : Z --> X )"),
        ("gf", "syl", "p gf0"),
        ("na", "adantr", "n", f"|- ( {PH} -> N e. Z )"),
        ("kn", "simpr", "", f"|- ( {PH} -> k e. {UN} )"),
        ("kz0", "uztrn2", "z",
         f"|- ( ( N e. Z /\\ k e. {UN} ) -> k e. Z )"),
        ("kz", "syl2anc", "na kn kz0"),
        ("pa", "adantr", "p", f"|- ( {PH} -> P e. X )"),
        ("cv0", "fvconst2g", "",
         f"|- ( ( P e. X /\\ k e. Z ) -> ( {CP} ` k ) = P )"),
        ("cv", "syl2anc", "pa kz cv0"),
        ("ee", "eqtr4d", "e cv"),
        ("lq", "lmeq", "z j f gf n ee",
         f"|- ( ph -> ( F {LM} P <-> {CP} {LM} P ) )"),
        ("qed", "mpbird", "c lq"),
    ],
    dvlines=dvs("k", ["F", "N", "P", "Z", "ph"]),
)

ALL = [lmeq, lmconstev]
