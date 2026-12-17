"""Strict growth of the central binomial coefficients
` ( ( 2 x. N ) _C N ) ` ."""
AUTHOR = "opus"
CC = "Mathlib.Data.Nat.Choose.Central"

TN = "( 2 x. N )"
CT = f"( {TN} _C N )"
N1 = "( N + 1 )"
X = f"( {TN} + 1 )"
XQ = f"( {X} / {N1} )"
Y = f"( 2 x. {XQ} )"
CP = f"( ( 2 x. {N1} ) _C {N1} )"
P = "|- ( N e. NN0 -> "

bcctrlt = dict(
    label="bcctrlt", lean="centralBinom__strictMono", module=CC,
    text="The central binomial coefficients are strictly increasing, "
    "stated for consecutive terms.  Compare ~ bcp1ctr .",
    hyps=[],
    concl=f"|- ( N e. NN0 -> {CT} < {CP} )",
    steps=[
        ("i", "id", "", "|- ( N e. NN0 -> N e. NN0 )"),
        ("nr", "nn0red", "i"),
        ("fz", "fzctr", "", f"{P}N e. ( 0 ... {TN} ) )"),
        ("ci", "bccl2", "", f"|- ( N e. ( 0 ... {TN} ) -> {CT} e. NN )"),
        ("c", "syl", "fz ci"),
        ("crp", "nnrpd", "c"),
        ("n1", "nn0p1nn", "", f"{P}{N1} e. NN )"),
        ("n1rp", "nnrpd", "n1"),
        ("n1r", "nnred", "n1"),
        ("tr", "2re", ""),
        ("tra", "a1i", "tr", f"{P}2 e. RR )"),
        ("tnr", "remulcld", "tra nr"),
        ("or", "1red", "", f"{P}1 e. RR )"),
        ("xr", "readdcld", "tnr or"),
        ("le2", "nn0le2x", "", f"{P}N <_ {TN} )"),
        ("le3", "leadd1d", "nr tnr or", f"{P}( N <_ {TN} <-> "
         f"{N1} <_ {X} ) )"),
        ("le4", "mpbid", "le2 le3"),
        ("dg", "divge1", "", f"|- ( ( {N1} e. RR+ /\\ {X} e. RR /\\ "
         f"{N1} <_ {X} ) -> 1 <_ {XQ} )"),
        ("q1", "syl3anc", "n1rp xr le4 dg"),
        ("n1ne", "nnne0d", "n1"),
        ("xqr", "redivcld", "xr n1r n1ne"),
        ("t0", "0le2", ""),
        ("t0a", "a1i", "t0", f"{P}0 <_ 2 )"),
        ("ty", "lemulge11d", "tra xqr t0a q1"),
        ("ol", "1lt2", ""),
        ("ola", "a1i", "ol", f"{P}1 < 2 )"),
        ("yr", "remulcld", "tra xqr"),
        ("y1", "ltletrd", "or tra yr ola ty"),
        ("lt", "ltmulgt11d", "yr crp", f"{P}( 1 < {Y} <-> "
         f"{CT} < ( {CT} x. {Y} ) ) )"),
        ("lt2", "mpbid", "y1 lt"),
        ("p", "bcp1ctr", "", f"{P}{CP} = ( {CT} x. {Y} ) )"),
        ("qed", "breqtrrd", "lt2 p"),
    ],
)

ALL = [bcctrlt]
