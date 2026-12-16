"""Bounds and divisibility of binomial coefficients, mostly central ones
` ( ( 2 x. N ) _C N ) ` , in closed form."""
AUTHOR = "opus"
CC = "Mathlib.Data.Nat.Choose.Central"
BD = "Mathlib.Data.Nat.Choose.Bounds"


def thm(label, lean, module, text, ante, concl, steps, dv=None):
    """Packs one closed theorem."""
    out = dict(
        label=label, lean=lean, module=module, text=text, hyps=[],
        concl=f"|- ( {ante} -> {concl} )", steps=steps,
    )
    if dv:
        out["dvlines"] = dv
    return out


def ad(name, src, ctx, body):
    """Weakens ` ( A -> body ) ` to ` ( ctx -> body ) ` with ` adantr ` ."""
    return (name, "adantr", src, f"|- ( {ctx} -> {body} )")


A = "( N e. NN0 /\\ K e. ZZ )"
C = "( N _C K )"
IN = f"( {A} /\\ K e. ( 0 ... N ) )"
OUT = f"( {A} /\\ -. K e. ( 0 ... N ) )"
KIN = f"( {IN} /\\ k e. ( 0 ... N ) )"
SUM = "sum_ k e. ( 0 ... N ) ( N _C k )"

bcle2pow = thm(
    "bcle2pow", "choose__le__two__pow", BD,
    "A binomial coefficient is at most the sum of its row.  Compare "
    "~ binom11 .",
    A, f"{C} <_ ( 2 ^ N )",
    [
        ("n", "simpl", "", f"|- ( {A} -> N e. NN0 )"),
        ("k", "simpr", "", f"|- ( {A} -> K e. ZZ )"),
        ("fz", "fzfid", "", f"|- ( {IN} -> ( 0 ... N ) e. Fin )"),
        ad("in", "n", IN, "N e. NN0"),
        ad("kn", "in", KIN, "N e. NN0"),
        ("kz", "elfzelz", "", "|- ( k e. ( 0 ... N ) -> k e. ZZ )"),
        ("kz2", "adantl", "kz", f"|- ( {KIN} -> k e. ZZ )"),
        ("cki", "bccl", "", "|- ( ( N e. NN0 /\\ k e. ZZ ) -> "
         "( N _C k ) e. NN0 )"),
        ("ck", "syl2anc", "kn kz2 cki"),
        ("ckr", "nn0red", "ck"),
        ("ck0", "nn0ge0d", "ck"),
        ("e", "oveq2", "", f"|- ( k = K -> ( N _C k ) = {C} )"),
        ("m", "simpr", "", f"|- ( {IN} -> K e. ( 0 ... N ) )"),
        ("g", "fsumge1", "fz ckr ck0 e m"),
        ("bi", "binom11", "", f"|- ( N e. NN0 -> ( 2 ^ N ) = {SUM} )"),
        ("b", "syl", "in bi"),
        ("g2", "breqtrrd", "g b"),
        ("cin", "ex", "g2"),
        ad("on", "n", OUT, "N e. NN0"),
        ad("ok", "k", OUT, "K e. ZZ"),
        ("om", "simpr", "", f"|- ( {OUT} -> -. K e. ( 0 ... N ) )"),
        ("b3", "bcval3", "", "|- ( ( N e. NN0 /\\ K e. ZZ /\\ -. K e. "
         f"( 0 ... N ) ) -> {C} = 0 )"),
        ("c0", "syl3anc", "on ok om b3"),
        ("t", "2re", ""),
        ("ta", "a1i", "t", f"|- ( {OUT} -> 2 e. RR )"),
        ("t0", "0le2", ""),
        ("t0a", "a1i", "t0", f"|- ( {OUT} -> 0 <_ 2 )"),
        ("pi", "expge0", "", "|- ( ( 2 e. RR /\\ N e. NN0 /\\ 0 <_ 2 ) -> "
         "0 <_ ( 2 ^ N ) )"),
        ("p", "syl3anc", "ta on t0a pi"),
        ("c1", "eqbrtrd", "c0 p"),
        ("cout", "ex", "c1"),
        ("qed", "pm2.61d", "cin cout"),
    ],
    ["$d k K $.", "$d k N $."],
)

TN = "( 2 x. N )"
CT = f"( {TN} _C N )"

bcctrle4pow = thm(
    "bcctrle4pow", "centralBinom__le__four__pow", CC,
    "A central binomial coefficient is at most a power of 4.  Compare "
    "~ bclbnd .",
    "N e. NN0", f"{CT} <_ ( 4 ^ N )",
    [
        ("i", "id", "", "|- ( N e. NN0 -> N e. NN0 )"),
        ("t2", "2nn0", ""),
        ("t2a", "a1i", "t2", "|- ( N e. NN0 -> 2 e. NN0 )"),
        ("tn", "nn0mulcld", "t2a i"),
        ("nz", "nn0zd", "i"),
        ("bi", "bcle2pow", "", f"|- ( ( {TN} e. NN0 /\\ N e. ZZ ) -> {CT} "
         f"<_ ( 2 ^ {TN} ) )"),
        ("b", "syl2anc", "tn nz bi"),
        ("tc", "2cnd", "", "|- ( N e. NN0 -> 2 e. CC )"),
        ("ei", "expmul", "", "|- ( ( 2 e. CC /\\ 2 e. NN0 /\\ N e. NN0 ) -> "
         f"( 2 ^ {TN} ) = ( ( 2 ^ 2 ) ^ N ) )"),
        ("e", "syl3anc", "tc t2a i ei"),
        ("s", "sq2", ""),
        ("s2", "oveq1i", "s", "|- ( ( 2 ^ 2 ) ^ N ) = ( 4 ^ N )"),
        ("e2", "eqtrdi", "e s2"),
        ("qed", "breqtrd", "b e2"),
    ],
)

bcctrge2 = thm(
    "bcctrge2", "two__le__centralBinom", CC,
    "A central binomial coefficient of a positive integer is at least 2.  "
    "Compare ~ bcmax .",
    "N e. NN", f"2 <_ {CT}",
    [
        ("i", "id", "", "|- ( N e. NN -> N e. NN )"),
        ("n0", "nnnn0d", "i"),
        ("nr", "nnred", "i"),
        ("o", "1red", "", "|- ( N e. NN -> 1 e. RR )"),
        ("t", "2re", ""),
        ("ta", "a1i", "t", "|- ( N e. NN -> 2 e. RR )"),
        ("t0", "0le2", ""),
        ("t0a", "a1i", "t0", "|- ( N e. NN -> 0 <_ 2 )"),
        ("ng", "nnge1d", "i"),
        ("l", "lemul2ad", "o nr ta t0a ng"),
        ("t1", "2t1e2", ""),
        ("l2", "eqbrtrrid", "t1 l"),
        ("t2", "2nn0", ""),
        ("t2a", "a1i", "t2", "|- ( N e. NN -> 2 e. NN0 )"),
        ("tn", "nn0mulcld", "t2a n0"),
        ("b1i", "bcn1", "", f"|- ( {TN} e. NN0 -> ( {TN} _C 1 ) = {TN} )"),
        ("b1", "syl", "tn b1i"),
        ("z1", "1z", ""),
        ("z1a", "a1i", "z1", "|- ( N e. NN -> 1 e. ZZ )"),
        ("b2i", "bcmax", "", f"|- ( ( N e. NN0 /\\ 1 e. ZZ ) -> ( {TN} _C 1 ) "
         f"<_ {CT} )"),
        ("b2", "syl2anc", "n0 z1a b2i"),
        ("b3", "eqbrtrrd", "b1 b2"),
        ("tnr", "nn0red", "tn"),
        ("nz", "nnzd", "i"),
        ("ci", "bccl", "", f"|- ( ( {TN} e. NN0 /\\ N e. ZZ ) -> {CT} e. NN0 )"),
        ("c", "syl2anc", "tn nz ci"),
        ("cr", "nn0red", "c"),
        ("qed", "letrd", "ta tnr cr l2 b3"),
    ],
)

N1 = "( N + 1 )"
X = f"( {TN} + 1 )"
XQ = f"( {X} / {N1} )"
Y = f"( 2 x. {XQ} )"
CP = f"( ( 2 x. {N1} ) _C {N1} )"

bcctrp1mul = thm(
    "bcctrp1mul", "succ__mul__centralBinom__succ", CC,
    "Recurrence of the central binomial coefficients without division.  "
    "Compare ~ bcp1ctr .",
    "N e. NN0", f"( {N1} x. {CP} ) = ( ( 2 x. {X} ) x. {CT} )",
    [
        ("i", "id", "", "|- ( N e. NN0 -> N e. NN0 )"),
        ("nc", "nn0cnd", "i"),
        ("oc", "1cnd", "", "|- ( N e. NN0 -> 1 e. CC )"),
        ("n1c", "addcld", "nc oc"),
        ("n1i", "nn0p1nn", "", f"|- ( N e. NN0 -> {N1} e. NN )"),
        ("n1ne", "nnne0d", "n1i"),
        ("tc", "2cnd", "", "|- ( N e. NN0 -> 2 e. CC )"),
        ("tnc", "mulcld", "tc nc"),
        ("x", "addcld", "tnc oc"),
        ("t2", "2nn0", ""),
        ("t2a", "a1i", "t2", "|- ( N e. NN0 -> 2 e. NN0 )"),
        ("tn", "nn0mulcld", "t2a i"),
        ("nz", "nn0zd", "i"),
        ("ci", "bccl", "", f"|- ( ( {TN} e. NN0 /\\ N e. ZZ ) -> {CT} e. NN0 )"),
        ("c", "syl2anc", "tn nz ci"),
        ("cc", "nn0cnd", "c"),
        ("xq", "divcld", "x n1c n1ne"),
        ("y", "mulcld", "tc xq"),
        ("p", "bcp1ctr", "", f"|- ( N e. NN0 -> {CP} = ( {CT} x. {Y} ) )"),
        ("e", "oveq2d", "p", f"|- ( N e. NN0 -> ( {N1} x. {CP} ) = "
         f"( {N1} x. ( {CT} x. {Y} ) ) )"),
        ("m1", "mul12d", "n1c cc y"),
        ("m2", "mul12d", "n1c tc xq"),
        ("m3", "divcan2d", "x n1c n1ne"),
        ("m4", "oveq2d", "m3", f"|- ( N e. NN0 -> ( 2 x. ( {N1} x. {XQ} ) ) "
         f"= ( 2 x. {X} ) )"),
        ("m5", "eqtrd", "m2 m4"),
        ("m6", "oveq2d", "m5", f"|- ( N e. NN0 -> ( {CT} x. ( {N1} x. {Y} ) "
         f") = ( {CT} x. ( 2 x. {X} ) ) )"),
        ("tx", "mulcld", "tc x"),
        ("m7", "mulcomd", "cc tx"),
        ("q1", "eqtrd", "e m1"),
        ("q2", "eqtrd", "q1 m6"),
        ("qed", "eqtrd", "q2 m7"),
    ],
)

W = X
CW = f"( {W} _C N )"

dvdsbcctrp1 = thm(
    "2dvdsbcctrp1", "two__dvd__centralBinom__succ", CC,
    "The central binomial coefficient of a positive integer is even, "
    "stated for ` N + 1 ` .  Compare ~ bcpasc and ~ bccmpl .",
    "N e. NN0", f"2 || {CP}",
    [
        ("i", "id", "", "|- ( N e. NN0 -> N e. NN0 )"),
        ("nc", "nn0cnd", "i"),
        ("oc", "1cnd", "", "|- ( N e. NN0 -> 1 e. CC )"),
        ("tc", "2cnd", "", "|- ( N e. NN0 -> 2 e. CC )"),
        ("tnc", "mulcld", "tc nc"),
        ("t2", "2nn0", ""),
        ("t2a", "a1i", "t2", "|- ( N e. NN0 -> 2 e. NN0 )"),
        ("tn", "nn0mulcld", "t2a i"),
        ("wi", "peano2nn0", "", f"|- ( {TN} e. NN0 -> {W} e. NN0 )"),
        ("w", "syl", "tn wi"),
        ("n1i", "nn0p1nn", "", f"|- ( N e. NN0 -> {N1} e. NN )"),
        ("n1z", "nnzd", "n1i"),
        ("nz", "nn0zd", "i"),
        ("pi", "bcpasc", "", f"|- ( ( {W} e. NN0 /\\ {N1} e. ZZ ) -> ( ( {W} "
         f"_C {N1} ) + ( {W} _C ( {N1} - 1 ) ) ) = ( ( {W} + 1 ) _C {N1} ) )"),
        ("p", "syl2anc", "w n1z pi"),
        ("r1", "pncand", "nc oc"),
        ("r2", "oveq2d", "r1", f"|- ( N e. NN0 -> ( {W} _C ( {N1} - 1 ) ) = "
         f"{CW} )"),
        ("si", "bccmpl", "", f"|- ( ( {W} e. NN0 /\\ {N1} e. ZZ ) -> ( {W} _C "
         f"{N1} ) = ( {W} _C ( {W} - {N1} ) ) )"),
        ("s", "syl2anc", "w n1z si"),
        ("s1", "pnpcan2d", "tnc nc oc"),
        ("s2", "2timesd", "nc"),
        ("s3", "oveq1d", "s2", f"|- ( N e. NN0 -> ( {TN} - N ) = "
         "( ( N + N ) - N ) )"),
        ("s4", "pncand", "nc nc"),
        ("s5", "eqtrd", "s1 s3"),
        ("s6", "eqtrd", "s5 s4"),
        ("s7", "oveq2d", "s6", f"|- ( N e. NN0 -> ( {W} _C ( {W} - {N1} ) ) "
         f"= {CW} )"),
        ("s8", "eqtrd", "s s7"),
        ("u", "oveq12d", "s8 r2", f"|- ( N e. NN0 -> ( ( {W} _C {N1} ) + "
         f"( {W} _C ( {N1} - 1 ) ) ) = ( {CW} + {CW} ) )"),
        ("cwi", "bccl", "", f"|- ( ( {W} e. NN0 /\\ N e. ZZ ) -> {CW} e. NN0 )"),
        ("cw", "syl2anc", "w nz cwi"),
        ("cwc", "nn0cnd", "cw"),
        ("u2", "2timesd", "cwc"),
        ("u3", "eqtr3d", "p u"),
        ("u4", "eqtr4d", "u3 u2"),
        ("v1", "addassd", "tnc oc oc"),
        ("p2", "1p1e2", ""),
        ("v2", "oveq2i", "p2", f"|- ( {TN} + ( 1 + 1 ) ) = ( {TN} + 2 )"),
        ("v3", "eqtrdi", "v1 v2"),
        ("v4", "adddid", "tc nc oc"),
        ("t1", "2t1e2", ""),
        ("v5", "oveq2i", "t1", f"|- ( {TN} + ( 2 x. 1 ) ) = ( {TN} + 2 )"),
        ("v6", "eqtrdi", "v4 v5"),
        ("v7", "eqtr4d", "v3 v6"),
        ("v8", "oveq1d", "v7", f"|- ( N e. NN0 -> ( ( {W} + 1 ) _C {N1} ) = "
         f"{CP} )"),
        ("x", "eqtr3d", "v8 u4"),
        ("z2", "2z", ""),
        ("z2a", "a1i", "z2", "|- ( N e. NN0 -> 2 e. ZZ )"),
        ("cwz", "nn0zd", "cw"),
        ("di", "dvdsmul1", "", f"|- ( ( 2 e. ZZ /\\ {CW} e. ZZ ) -> "
         f"2 || ( 2 x. {CW} ) )"),
        ("d", "syl2anc", "z2a cwz di"),
        ("qed", "breqtrrd", "d x"),
    ],
)

M1 = "( ( N - 1 ) + 1 )"

dvdsbcctr = thm(
    "2dvdsbcctr", "two__dvd__centralBinom__of__one__le", CC,
    "The central binomial coefficient of a positive integer is even.  "
    "Compare ~ 2dvdsbcctrp1 .",
    "N e. NN", f"2 || {CT}",
    [
        ("i", "id", "", "|- ( N e. NN -> N e. NN )"),
        ("mi", "nnm1nn0", "", "|- ( N e. NN -> ( N - 1 ) e. NN0 )"),
        ("ai", "2dvdsbcctrp1", "", "|- ( ( N - 1 ) e. NN0 -> "
         f"2 || ( ( 2 x. {M1} ) _C {M1} ) )"),
        ("a", "syl", "mi ai"),
        ("nc", "nncnd", "i"),
        ("oc", "1cnd", "", "|- ( N e. NN -> 1 e. CC )"),
        ("e", "npcand", "nc oc"),
        ("e2", "oveq2d", "e", f"|- ( N e. NN -> ( 2 x. {M1} ) = {TN} )"),
        ("e3", "oveq12d", "e2 e", f"|- ( N e. NN -> ( ( 2 x. {M1} ) _C {M1} ) "
         f"= {CT} )"),
        ("qed", "breqtrd", "a e3"),
    ],
)

D = f"( {TN} _C {N1} )"
Q = f"( N / {N1} )"
NM = f"( {N1} - 1 )"
FZ = f"( 1 ... {TN} )"

bcctrdvds = thm(
    "bcctrdvds", "succ__dvd__centralBinom", CC,
    "The central binomial coefficient of ` N ` is divisible by ` N + 1 ` , "
    "so the Catalan numbers are integers.  Compare ~ bcm1k .",
    "N e. NN0", f"{N1} || {CT}",
    [
        ("i", "id", "", "|- ( N e. NN -> N e. NN )"),
        ("n0", "nnnn0d", "i"),
        ("nc", "nncnd", "i"),
        ("nr", "nnred", "i"),
        ("nz", "nnzd", "i"),
        ("oc", "1cnd", "", "|- ( N e. NN -> 1 e. CC )"),
        ("o", "1red", "", "|- ( N e. NN -> 1 e. RR )"),
        ("n1c", "addcld", "nc oc"),
        ("n1i", "peano2nn", "", f"|- ( N e. NN -> {N1} e. NN )"),
        ("n1z", "nnzd", "n1i"),
        ("n1ne", "nnne0d", "n1i"),
        ("t2", "2nn0", ""),
        ("t2a", "a1i", "t2", "|- ( N e. NN -> 2 e. NN0 )"),
        ("tn", "nn0mulcld", "t2a n0"),
        ("tnz", "nn0zd", "tn"),
        ("z1", "1z", ""),
        ("z1a", "a1i", "z1", "|- ( N e. NN -> 1 e. ZZ )"),
        ("fi", "elfz1", "", f"|- ( ( 1 e. ZZ /\\ {TN} e. ZZ ) -> ( {N1} e. "
         f"{FZ} <-> ( {N1} e. ZZ /\\ 1 <_ {N1} /\\ {N1} <_ {TN} ) ) )"),
        ("f1", "syl2anc", "z1a tnz fi"),
        ("g1", "nnge1d", "n1i"),
        ("ng", "nnge1d", "i"),
        ("g2", "leadd2d", "o nr nr"),
        ("g3", "mpbid", "ng g2"),
        ("g4", "2timesd", "nc"),
        ("g5", "breqtrrd", "g3 g4"),
        ("g6", "3jca", "n1z g1 g5"),
        ("f", "mpbird", "g6 f1"),
        ("bi", "bcm1k", "", f"|- ( {N1} e. {FZ} -> {D} = ( ( {TN} _C {NM} ) "
         f"x. ( ( {TN} - {NM} ) / {N1} ) ) )"),
        ("b", "syl", "f bi"),
        ("r1", "pncand", "nc oc"),
        ("r2", "oveq2d", "r1", f"|- ( N e. NN -> ( {TN} _C {NM} ) = {CT} )"),
        ("r3", "oveq2d", "r1", f"|- ( N e. NN -> ( {TN} - {NM} ) = "
         f"( {TN} - N ) )"),
        ("r4", "oveq1d", "g4", f"|- ( N e. NN -> ( {TN} - N ) = "
         "( ( N + N ) - N ) )"),
        ("r5", "pncand", "nc nc"),
        ("r6", "eqtrd", "r3 r4"),
        ("r7", "eqtrd", "r6 r5"),
        ("r8", "oveq1d", "r7", f"|- ( N e. NN -> ( ( {TN} - {NM} ) / {N1} ) "
         f"= {Q} )"),
        ("r9", "oveq12d", "r2 r8", f"|- ( N e. NN -> ( ( {TN} _C {NM} ) x. "
         f"( ( {TN} - {NM} ) / {N1} ) ) = ( {CT} x. {Q} ) )"),
        ("r10", "eqtrd", "b r9"),
        ("ci", "bccl", "", f"|- ( ( {TN} e. NN0 /\\ N e. ZZ ) -> {CT} e. NN0 )"),
        ("c", "syl2anc", "tn nz ci"),
        ("cc", "nn0cnd", "c"),
        ("cz", "nn0zd", "c"),
        ("di", "bccl", "", f"|- ( ( {TN} e. NN0 /\\ {N1} e. ZZ ) -> {D} e. "
         "NN0 )"),
        ("dn", "syl2anc", "tn n1z di"),
        ("dc", "nn0cnd", "dn"),
        ("dz", "nn0zd", "dn"),
        ("q", "divcld", "nc n1c n1ne"),
        ("d1", "oveq2d", "r10", f"|- ( N e. NN -> ( {N1} x. {D} ) = "
         f"( {N1} x. ( {CT} x. {Q} ) ) )"),
        ("d2", "mul12d", "n1c cc q"),
        ("d3", "divcan2d", "nc n1c n1ne"),
        ("d4", "oveq2d", "d3", f"|- ( N e. NN -> ( {CT} x. ( {N1} x. {Q} ) ) "
         f"= ( {CT} x. N ) )"),
        ("d5", "eqtrd", "d1 d2"),
        ("d6", "eqtrd", "d5 d4"),
        ("d7", "subdid", "n1c cc dc"),
        ("d8", "oveq2d", "d6", f"|- ( N e. NN -> ( ( {N1} x. {CT} ) - "
         f"( {N1} x. {D} ) ) = ( ( {N1} x. {CT} ) - ( {CT} x. N ) ) )"),
        ("d9", "adddird", "nc oc cc"),
        ("d10", "mullidd", "cc"),
        ("d11", "oveq2d", "d10", f"|- ( N e. NN -> ( ( N x. {CT} ) + ( 1 x. "
         f"{CT} ) ) = ( ( N x. {CT} ) + {CT} ) )"),
        ("d12", "eqtrd", "d9 d11"),
        ("d13", "mulcomd", "cc nc"),
        ("d14", "oveq12d", "d12 d13", f"|- ( N e. NN -> ( ( {N1} x. {CT} ) - "
         f"( {CT} x. N ) ) = ( ( ( N x. {CT} ) + {CT} ) - ( N x. {CT} ) ) )"),
        ("ncc", "mulcld", "nc cc"),
        ("d15", "pncan2d", "ncc cc"),
        ("d16", "eqtrd", "d7 d8"),
        ("d17", "eqtrd", "d16 d14"),
        ("d18", "eqtrd", "d17 d15"),
        ("cdc", "subcld", "cc dc"),
        ("d19", "mulcomd", "n1c cdc"),
        ("d20", "eqtr3d", "d19 d18"),
        ("cdz", "zsubcld", "cz dz"),
        ("j", "3jca", "cdz n1z cz"),
        ("w", "jca", "j d20"),
        ("dl", "dvds0lem", "", f"|- ( ( ( ( {CT} - {D} ) e. ZZ /\\ {N1} e. ZZ "
         f"/\\ {CT} e. ZZ ) /\\ ( ( {CT} - {D} ) x. {N1} ) = {CT} ) -> "
         f"{N1} || {CT} )"),
        ("nn", "syl", "w dl"),
        ("y1", "2nn0", ""),
        ("y2", "0nn0", ""),
        ("y3", "nn0mulcli", "y1 y2", "|- ( 2 x. 0 ) e. NN0"),
        ("y4", "0z", ""),
        ("y5i", "bccl", "", "|- ( ( ( 2 x. 0 ) e. NN0 /\\ 0 e. ZZ ) -> "
         "( ( 2 x. 0 ) _C 0 ) e. NN0 )"),
        ("y5", "mp2an", "y3 y4 y5i"),
        ("y6", "nn0zi", "y5"),
        ("y7i", "1dvds", "", "|- ( ( ( 2 x. 0 ) _C 0 ) e. ZZ -> "
         "1 || ( ( 2 x. 0 ) _C 0 ) )"),
        ("y7", "ax-mp", "y6 y7i"),
        ("y8", "0p1e1", ""),
        ("y9", "eqbrtri", "y8 y7"),
        ("q1", "oveq1", "", f"|- ( N = 0 -> {N1} = ( 0 + 1 ) )"),
        ("q2", "oveq2", "", f"|- ( N = 0 -> {TN} = ( 2 x. 0 ) )"),
        ("q3", "id", "", "|- ( N = 0 -> N = 0 )"),
        ("q4", "oveq12d", "q2 q3", f"|- ( N = 0 -> {CT} = "
         "( ( 2 x. 0 ) _C 0 ) )"),
        ("q5", "breq12d", "q1 q4", f"|- ( N = 0 -> ( {N1} || {CT} <-> "
         "( 0 + 1 ) || ( ( 2 x. 0 ) _C 0 ) ) )"),
        ("ze", "mpbiri", "y9 q5"),
        ("jo", "jaoi", "nn ze"),
        ("en", "elnn0", "", "|- ( N e. NN0 <-> ( N e. NN \\/ N = 0 ) )"),
        ("qed", "sylbi", "en jo"),
    ],
)

ALL = [bcle2pow, bcctrle4pow, bcctrge2, bcctrp1mul, dvdsbcctrp1, dvdsbcctr,
       bcctrdvds]
