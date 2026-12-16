"""Limits of sequences: when the powers of a number tend to zero."""
AUTHOR = "opus"
SLB = "Mathlib.Analysis.SpecificLimits.Basic"

F = "( n e. NN0 |-> ( A ^ n ) )"
C = f"( ph /\\ {F} ~~> 0 )"
Q = f"( {C} /\\ k e. NN0 )"
R = "A. k e. ( ZZ>= ` j ) ( abs ` ( A ^ k ) ) < 1"
D = f"( ( {C} /\\ j e. NN0 ) /\\ {R} )"
AJ = "( abs ` ( A ^ j ) )"
AA = "( abs ` A )"

expcnvb = dict(
    label="expcnvb", lean="tendsto__pow__atTop__nhds__zero__iff", module=SLB,
    text="The powers of a complex number tend to zero exactly when its "
    "absolute value is less than one.  Mathlib states it for real numbers.  "
    "The converse is ~ expcnv .",
    hyps=[("1", "|- ( ph -> A e. CC )")],
    concl=f"|- ( ph -> ( {F} ~~> 0 <-> {AA} < 1 ) )",
    steps=[
        ("z", "nn0uz", ""),
        ("c0", "0zd", "", f"|- ( {C} -> 0 e. ZZ )"),
        ("r1", "1rp", ""),
        ("c1", "a1i", "r1", f"|- ( {C} -> 1 e. RR+ )"),
        ("q", "eqid", "", f"|- {F} = {F}"),
        ("e", "oveq2", "", "|- ( n = k -> ( A ^ n ) = ( A ^ k ) )"),
        ("kn", "simpr", "", f"|- ( {Q} -> k e. NN0 )"),
        ("ca", "adantr", "1", f"|- ( {C} -> A e. CC )"),
        ("qa", "adantr", "ca", f"|- ( {Q} -> A e. CC )"),
        ("ec", "expcld", "qa kn"),
        ("fv", "fvmptd3", "q e kn ec"),
        ("cl", "simpr", "", f"|- ( {C} -> {F} ~~> 0 )"),
        ("ev", "climi0", "z c0 c1 fv cl",
         f"|- ( {C} -> E. j e. NN0 {R} )"),
        ("dj", "simplr", "", f"|- ( {D} -> j e. NN0 )"),
        ("dz", "nn0zd", "dj"),
        ("du", "uzidd", "dz"),
        ("dr", "simpr", "", f"|- ( {D} -> {R} )"),
        ("ke", "oveq2", "", "|- ( k = j -> ( A ^ k ) = ( A ^ j ) )"),
        ("kf", "fveq2d", "ke",
         f"|- ( k = j -> ( abs ` ( A ^ k ) ) = {AJ} )"),
        ("kb", "breq1d", "kf",
         f"|- ( k = j -> ( ( abs ` ( A ^ k ) ) < 1 <-> {AJ} < 1 ) )"),
        ("dl", "rspcdva", "kb dr du"),
        ("da", "simplll", "", f"|- ( {D} -> ph )"),
        ("dac", "syl", "da 1"),
        ("ajc", "expcld", "dac dj"),
        ("ajr", "abscld", "ajc"),
        ("one", "1red", "", f"|- ( {D} -> 1 e. RR )"),
        ("ln", "ltnled", "ajr one"),
        ("nl", "mpbid", "dl ln"),
        ("ar", "abscld", "dac"),
        ("gi", "expge1", "",
         "|- ( ( ( abs ` A ) e. RR /\\ j e. NN0 /\\ 1 <_ ( abs ` A ) ) -> "
         "1 <_ ( ( abs ` A ) ^ j ) )"),
        ("gx", "3expia", "gi"),
        ("g", "syl2anc", "ar dj gx"),
        ("aei", "absexp", "",
         f"|- ( ( A e. CC /\\ j e. NN0 ) -> {AJ} = ( {AA} ^ j ) )"),
        ("ae", "syl2anc", "dac dj aei"),
        ("ab", "breq2d", "ae",
         f"|- ( {D} -> ( 1 <_ {AJ} <-> 1 <_ ( {AA} ^ j ) ) )"),
        ("gj", "sylibrd", "g ab"),
        ("nn", "mtod", "nl gj"),
        ("lt", "ltnled", "ar one"),
        ("dq", "mpbird", "nn lt"),
        ("rl", "rexlimdva2", "dq"),
        ("fw", "mpd", "ev rl"),
        ("fwd", "ex", "fw"),
        ("pa", "adantr", "1", f"|- ( ( ph /\\ {AA} < 1 ) -> A e. CC )"),
        ("pl", "simpr", "", f"|- ( ( ph /\\ {AA} < 1 ) -> {AA} < 1 )"),
        ("pc", "expcnv", "pa pl",
         f"|- ( ( ph /\\ {AA} < 1 ) -> {F} ~~> 0 )"),
        ("bwd", "ex", "pc"),
        ("qed", "impbid", "fwd bwd"),
    ],
    dvlines=["$d j k n A $.", "$d j k n ph $."],
)

ALL = [expcnvb]
