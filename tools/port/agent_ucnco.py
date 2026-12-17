"""Composition of uniformly continuous maps."""
AUTHOR = "opus"
UDEFS = "Mathlib.Topology.UniformSpace.Defs"

GO = "( G o. F )"
AF = "A. c e. X A. d e. X ( c r d -> ( F ` c ) s ( F ` d ) )"
AG = "A. a e. Y A. b e. Y ( a s b -> ( G ` a ) t ( G ` b ) )"
AC = f"A. x e. X A. y e. X ( x r y -> ( {GO} ` x ) t ( {GO} ` y ) )"
PF = f"A. s e. V E. r e. U {AF}"
PG = f"A. t e. W E. s e. V {AG}"
PC = f"A. t e. W E. r e. U {AC}"
C1 = "( ph /\\ t e. W )"
C2 = f"( ( {C1} /\\ s e. V ) /\\ {AG} )"
C3 = f"( ( {C2} /\\ r e. U ) /\\ {AF} )"
C4 = f"( {C3} /\\ ( x e. X /\\ y e. X ) )"
FX = "( F ` x )"
FY = "( F ` y )"
GX = f"( G ` {FX} )"
GY = f"( G ` {FY} )"

ucnco = dict(
    label="ucnco", lean="UniformContinuous.comp", module=UDEFS,
    text="The composition of two uniformly continuous maps is uniformly "
    "continuous.  Compare ~ cnco and ~ isucn .",
    hyps=[
        ("u", "|- ( ph -> U e. ( UnifOn ` X ) )"),
        ("v", "|- ( ph -> V e. ( UnifOn ` Y ) )"),
        ("w", "|- ( ph -> W e. ( UnifOn ` Z ) )"),
        ("f", "|- ( ph -> F e. ( U uCn V ) )"),
        ("g", "|- ( ph -> G e. ( V uCn W ) )"),
    ],
    concl=f"|- ( ph -> {GO} e. ( U uCn W ) )",
    steps=[
        ("if0", "isucn", "", "|- ( ( U e. ( UnifOn ` X ) /\\ V e. ( UnifOn "
         "` Y ) ) -> ( F e. ( U uCn V ) <-> ( F : X --> Y /\\ "
         f"{PF} ) ) )"),
        ("if1", "syl2anc", "u v if0"),
        ("if", "mpbid", "f if1"),
        ("ff", "simpld", "if"),
        ("pf", "simprd", "if"),
        ("ig0", "isucn", "", "|- ( ( V e. ( UnifOn ` Y ) /\\ W e. ( UnifOn "
         "` Z ) ) -> ( G e. ( V uCn W ) <-> ( G : Y --> Z /\\ "
         f"{PG} ) ) )"),
        ("ig1", "syl2anc", "v w ig0"),
        ("ig", "mpbid", "g ig1"),
        ("gf", "simpld", "ig"),
        ("pg", "simprd", "ig"),
        # Context C1: a target entourage t is fixed.
        ("c1t", "simpr", "", f"|- ( {C1} -> t e. W )"),
        ("c1g", "adantr", "pg", f"|- ( {C1} -> {PG} )"),
        ("c1r", "rsp", "", f"|- ( {PG} -> ( t e. W -> E. s e. V {AG} ) )"),
        ("c1e", "syl", "c1g c1r"),
        ("c1s", "mpd", "c1t c1e"),
        # Context C2: an entourage s for G is fixed.
        ("c2s", "simplr", "", f"|- ( {C2} -> s e. V )"),
        ("c2p", "ad3antrrr", "pf", f"|- ( {C2} -> {PF} )"),
        ("c2r", "rsp", "", f"|- ( {PF} -> ( s e. V -> E. r e. U {AF} ) )"),
        ("c2e", "syl", "c2p c2r"),
        ("c2f", "mpd", "c2s c2e"),
        # Context C4: an entourage r for F and two points are fixed.
        ("q4", "simpr", "", f"|- ( {C4} -> ( x e. X /\\ y e. X ) )"),
        ("qx", "simprl", "", f"|- ( {C4} -> x e. X )"),
        ("qy", "simprr", "", f"|- ( {C4} -> y e. X )"),
        ("qaf", "simplr", "", f"|- ( {C4} -> {AF} )"),
        ("qag", "simp-4r", "", f"|- ( {C4} -> {AG} )"),
        ("qph", "simp-6l", "", f"|- ( {C4} -> ph )"),
        ("qff", "syl", "qph ff"),
        ("qfx", "ffvelcdmd", "qff qx"),
        ("qfy", "ffvelcdmd", "qff qy"),
        ("h1", "breq1", "", "|- ( c = x -> ( c r d <-> x r d ) )"),
        ("h2", "fveq2", "", f"|- ( c = x -> ( F ` c ) = {FX} )"),
        ("h3", "breq1d", "h2", f"|- ( c = x -> ( ( F ` c ) s ( F ` d ) "
         f"<-> {FX} s ( F ` d ) ) )"),
        ("h4", "imbi12d", "h1 h3"),
        ("k1", "breq2", "", "|- ( d = y -> ( x r d <-> x r y ) )"),
        ("k2", "fveq2", "", f"|- ( d = y -> ( F ` d ) = {FY} )"),
        ("k3", "breq2d", "k2", f"|- ( d = y -> ( {FX} s ( F ` d ) "
         f"<-> {FX} s {FY} ) )"),
        ("k4", "imbi12d", "k1 k3"),
        ("qr1", "rspc2v", "h4 k4", f"|- ( ( x e. X /\\ y e. X ) -> "
         f"( {AF} -> ( x r y -> {FX} s {FY} ) ) )"),
        ("qr2", "sylc", "q4 qaf qr1"),
        ("e1", "breq1", "", f"|- ( a = {FX} -> ( a s b <-> {FX} s b ) )"),
        ("e2", "fveq2", "", f"|- ( a = {FX} -> ( G ` a ) = {GX} )"),
        ("e3", "breq1d", "e2", f"|- ( a = {FX} -> ( ( G ` a ) t ( G ` b ) "
         f"<-> {GX} t ( G ` b ) ) )"),
        ("e4", "imbi12d", "e1 e3"),
        ("f1", "breq2", "", f"|- ( b = {FY} -> ( {FX} s b <-> "
         f"{FX} s {FY} ) )"),
        ("f2", "fveq2", "", f"|- ( b = {FY} -> ( G ` b ) = {GY} )"),
        ("f3", "breq2d", "f2", f"|- ( b = {FY} -> ( {GX} t ( G ` b ) "
         f"<-> {GX} t {GY} ) )"),
        ("f4", "imbi12d", "f1 f3"),
        ("rc", "rspc2v", "e4 f4", f"|- ( ( {FX} e. Y /\\ {FY} e. Y ) -> "
         f"( {AG} -> ( {FX} s {FY} -> {GX} t {GY} ) ) )"),
        ("qg", "syl2anc", "qfx qfy rc"),
        ("qg2", "mpd", "qag qg"),
        ("qs", "syld", "qr2 qg2"),
        ("fvx", "fvco3", "", f"|- ( ( F : X --> Y /\\ x e. X ) -> "
         f"( {GO} ` x ) = {GX} )"),
        ("qcx", "syl2anc", "qff qx fvx"),
        ("fvy", "fvco3", "", f"|- ( ( F : X --> Y /\\ y e. X ) -> "
         f"( {GO} ` y ) = {GY} )"),
        ("qcy", "syl2anc", "qff qy fvy"),
        ("qb", "breq12d", "qcx qcy", f"|- ( {C4} -> ( ( {GO} ` x ) t "
         f"( {GO} ` y ) <-> {GX} t {GY} ) )"),
        ("qq", "sylibrd", "qs qb"),
        # Back out of the contexts.
        ("r3", "ralrimivva", "qq", f"|- ( {C3} -> {AC} )"),
        ("r4", "ex", "r3"),
        ("r5", "reximdva", "r4", f"|- ( {C2} -> ( E. r e. U {AF} -> "
         f"E. r e. U {AC} ) )"),
        ("r6", "mpd", "c2f r5"),
        ("r7", "ex", "r6"),
        ("r8", "rexlimdva", "r7", f"|- ( {C1} -> ( E. s e. V {AG} -> "
         f"E. r e. U {AC} ) )"),
        ("r9", "mpd", "c1s r8"),
        ("r10", "ralrimiva", "r9", f"|- ( ph -> {PC} )"),
        ("co0", "fco", "", f"|- ( ( G : Y --> Z /\\ F : X --> Y ) -> "
         f"{GO} : X --> Z )"),
        ("co", "syl2anc", "gf ff co0"),
        ("cj", "jca", "co r10"),
        ("is0", "isucn", "", "|- ( ( U e. ( UnifOn ` X ) /\\ W e. ( UnifOn "
         f"` Z ) ) -> ( {GO} e. ( U uCn W ) <-> ( {GO} : X --> Z /\\ "
         f"{PC} ) ) )"),
        ("is", "syl2anc", "u w is0"),
        ("qed", "mpbird", "cj is"),
    ],
    dvlines=["$d a b c d r s t x y $."] + [
        f"$d a b c d r s t x y {v} $."
        for v in ["F", "G", "U", "V", "W", "X", "Y", "Z", "ph"]
    ],
)

ALL = [ucnco]
