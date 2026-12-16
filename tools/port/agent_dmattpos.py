"""Transposes of diagonal and scalar matrices, from Mathlib."""
AUTHOR = "opus"
DIAG = "Mathlib.Data.Matrix.Diagonal"
HA = ("a", "|- A = ( N Mat R )")
HB = ("b", "|- B = ( Base ` A )")
ZR = "( 0g ` R )"
PH = "( N e. Fin /\\ R e. Ring /\\ X e. D )"
PS = f"( {PH} /\\ ( i e. N /\\ j e. N ) )"
EQ = "( j X i ) = ( i X j )"
DV = [f"$d i j {v} $." for v in ("A", "B", "D", "N", "R", "X")]

dmattpos = dict(
    label="dmattpos", lean="Matrix.diagonal__transpose", module=DIAG,
    text="A diagonal matrix is its own transpose.  Mathlib states this for "
    "the diagonal matrix built from a vector, here it is stated for the "
    "members of ` ( N DMat R ) ` .",
    hyps=[HA, HB, ("d", "|- D = ( N DMat R )")],
    concl=f"|- ( {PH} -> tpos X = X )",
    dvlines=DV,
    steps=[
        ("ze", "eqid", "", f"|- {ZR} = {ZR}"),
        ("n", "simp1", "", f"|- ( {PH} -> N e. Fin )"),
        ("r", "simp2", "", f"|- ( {PH} -> R e. Ring )"),
        ("x", "simp3", "", f"|- ( {PH} -> X e. D )"),
        ("mi", "dmatmat", "a b ze d",
         "|- ( ( N e. Fin /\\ R e. Ring ) -> ( X e. D -> X e. B ) )"),
        ("m", "syl2anc", "n r mi"),
        ("xb", "mpd", "x m"),
        ("tbi", "mattposcl", "a b", "|- ( X e. B -> tpos X e. B )"),
        ("tb", "syl", "xb tbi"),
        ("ei", "eqmat", "a b",
         "|- ( ( tpos X e. B /\\ X e. B ) -> ( tpos X = X <-> "
         "A. i e. N A. j e. N ( i tpos X j ) = ( i X j ) ) )"),
        ("e", "syl2anc", "tb xb ei"),
        # Case i = j.
        ("q1", "oveq2", "", "|- ( i = j -> ( j X i ) = ( j X j ) )"),
        ("q2", "oveq1", "", "|- ( i = j -> ( i X j ) = ( j X j ) )"),
        ("q3", "eqtr4d", "q1 q2", f"|- ( i = j -> {EQ} )"),
        ("q", "adantl", "q3", f"|- ( ( {PS} /\\ i = j ) -> {EQ} )"),
        # Case i =/= j.
        ("p", "simpll", "", f"|- ( ( {PS} /\\ i =/= j ) -> {PH} )"),
        ("i", "simplrl", "", f"|- ( ( {PS} /\\ i =/= j ) -> i e. N )"),
        ("j", "simplrr", "", f"|- ( ( {PS} /\\ i =/= j ) -> j e. N )"),
        ("ne", "simpr", "", f"|- ( ( {PS} /\\ i =/= j ) -> i =/= j )"),
        ("en", "necomd", "ne", f"|- ( ( {PS} /\\ i =/= j ) -> j =/= i )"),
        ("c1", "3jca", "i j ne",
         f"|- ( ( {PS} /\\ i =/= j ) -> ( i e. N /\\ j e. N /\\ i =/= j ) )"),
        ("c2", "3jca", "j i en",
         f"|- ( ( {PS} /\\ i =/= j ) -> ( j e. N /\\ i e. N /\\ j =/= i ) )"),
        ("z1i", "dmatelnd", "a b ze d",
         f"|- ( ( {PH} /\\ ( i e. N /\\ j e. N /\\ i =/= j ) ) -> "
         f"( i X j ) = {ZR} )"),
        ("z1", "syl2anc", "p c1 z1i"),
        ("z2i", "dmatelnd", "a b ze d",
         f"|- ( ( {PH} /\\ ( j e. N /\\ i e. N /\\ j =/= i ) ) -> "
         f"( j X i ) = {ZR} )"),
        ("z2", "syl2anc", "p c2 z2i"),
        ("w", "eqtr4d", "z2 z1", f"|- ( ( {PS} /\\ i =/= j ) -> {EQ} )"),
        ("k", "pm2.61dane", "q w", f"|- ( {PS} -> {EQ} )"),
        ("ov", "ovtpos", "", "|- ( i tpos X j ) = ( j X i )"),
        ("k2", "eqtrid", "ov k", f"|- ( {PS} -> ( i tpos X j ) = ( i X j ) )"),
        ("al", "ralrimivva", "k2",
         f"|- ( {PH} -> A. i e. N A. j e. N ( i tpos X j ) = ( i X j ) )"),
        ("qed", "mpbird", "al e"),
    ],
)

PM = "( N e. Fin /\\ R e. Ring /\\ M e. S )"
DD = "( N DMat R )"
scmattpos = dict(
    label="scmattpos", lean=None, module=DIAG,
    text="A scalar matrix is its own transpose, a consequence of "
    "~ dmattpos and ~ scmatdmat .",
    hyps=[HA, HB, ("s", "|- S = ( N ScMat R )")],
    concl=f"|- ( {PM} -> tpos M = M )",
    steps=[
        ("ee", "eqid", "", "|- ( Base ` R ) = ( Base ` R )"),
        ("ze", "eqid", "", f"|- {ZR} = {ZR}"),
        ("de", "eqid", "", f"|- {DD} = {DD}"),
        ("n", "simp1", "", f"|- ( {PM} -> N e. Fin )"),
        ("r", "simp2", "", f"|- ( {PM} -> R e. Ring )"),
        ("m", "simp3", "", f"|- ( {PM} -> M e. S )"),
        ("di", "scmatdmat", "a b ee ze s de",
         f"|- ( ( N e. Fin /\\ R e. Ring ) -> ( M e. S -> M e. {DD} ) )"),
        ("d1", "syl2anc", "n r di"),
        ("d", "mpd", "m d1"),
        ("ti", "dmattpos", "a b de",
         f"|- ( ( N e. Fin /\\ R e. Ring /\\ M e. {DD} ) -> tpos M = M )"),
        ("qed", "syl3anc", "n r d ti"),
    ],
)

ALL = [dmattpos, scmattpos]
