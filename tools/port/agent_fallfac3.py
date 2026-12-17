"""A binomial coefficient of a multiple, and the falling factorial bounded
by a power, proved by induction with ` nn0indd ` ."""
AUTHOR = "opus"
CB = "Mathlib.Data.Nat.Choose.Basic"
FB = "Mathlib.Data.Nat.Factorial.Basic"

PH = "( M e. NN0 /\\ N e. NN )"
P = f"|- ( {PH} -> "
MN = "( M x. N )"
A = f"( {MN} + N )"
M1 = "( M + 1 )"
A1 = f"( {A} - 1 )"
N1 = "( N - 1 )"
CA = f"( {A1} _C {N1} )"
AP = f"( {A1} + 1 )"
NP = f"( {N1} + 1 )"

bcmuladd = dict(
    label="bcmuladd", lean="choose__mul__add", module=CB,
    text="Binomial coefficient of a multiple of ` N ` choose ` N ` .  "
    "Compare ~ bcp1nk .",
    hyps=[],
    concl=f"|- ( {PH} -> ( {A} _C N ) = ( {M1} x. {CA} ) )",
    steps=[
        ("m", "simpl", "", f"{P}M e. NN0 )"),
        ("n", "simpr", "", f"{P}N e. NN )"),
        ("mc", "nn0cnd", "m"),
        ("nc", "nncnd", "n"),
        ("nne", "nnne0d", "n"),
        ("n0", "nnnn0d", "n"),
        ("mn", "nn0mulcld", "m n0"),
        ("ai", "nn0nnaddcl", "", f"|- ( ( {MN} e. NN0 /\\ N e. NN ) -> "
         f"{A} e. NN )"),
        ("a", "syl2anc", "mn n ai"),
        ("ac", "nncnd", "a"),
        ("am", "nnm1nn0", "", f"|- ( {A} e. NN -> {A1} e. NN0 )"),
        ("a1", "syl", "a am"),
        ("nm", "nnm1nn0", "", f"|- ( N e. NN -> {N1} e. NN0 )"),
        ("n1", "syl", "n nm"),
        ("mnr", "nn0red", "mn"),
        ("nr", "nnred", "n"),
        ("mn0", "nn0ge0d", "mn"),
        ("le1", "addge02d", "nr mnr", f"{P}( 0 <_ {MN} <-> N <_ {A} ) )"),
        ("le2", "mpbid", "mn0 le1"),
        ("ar", "nnred", "a"),
        ("or", "1red", "", f"{P}1 e. RR )"),
        ("le3", "lesub1d", "nr ar or", f"{P}( N <_ {A} <-> {N1} <_ {A1} ) )"),
        ("le4", "mpbid", "le2 le3"),
        ("el", "elfz2nn0", "", f"|- ( {N1} e. ( 0 ... {A1} ) <-> "
         f"( {N1} e. NN0 /\\ {A1} e. NN0 /\\ {N1} <_ {A1} ) )"),
        ("ela", "a1i", "el", f"{P}( {N1} e. ( 0 ... {A1} ) <-> "
         f"( {N1} e. NN0 /\\ {A1} e. NN0 /\\ {N1} <_ {A1} ) ) )"),
        ("in", "mpbir3and", "n1 a1 le4 ela"),
        ("pk", "bcp1nk", "", f"|- ( {N1} e. ( 0 ... {A1} ) -> "
         f"( {AP} _C {NP} ) = ( {CA} x. ( {AP} / {NP} ) ) )"),
        ("p", "syl", "in pk"),
        ("o", "1cnd", "", f"{P}1 e. CC )"),
        ("ea", "npcand", "ac o"),
        ("en", "npcand", "nc o"),
        ("l", "oveq12d", "ea en", f"{P}( {AP} _C {NP} ) = ( {A} _C N ) )"),
        ("q", "oveq12d", "ea en", f"{P}( {AP} / {NP} ) = ( {A} / N ) )"),
        ("d1", "adddirp1d", "mc nc"),
        ("d2", "oveq1d", "d1", f"{P}( ( {M1} x. N ) / N ) = ( {A} / N ) )"),
        ("m1c", "addcld", "mc o"),
        ("d3", "divcan4d", "m1c nc nne"),
        ("d4", "eqtr3d", "d2 d3"),
        ("q2", "eqtrd", "q d4"),
        ("r", "oveq2d", "q2", f"{P}( {CA} x. ( {AP} / {NP} ) ) = "
         f"( {CA} x. {M1} ) )"),
        ("e", "3eqtr3d", "p l r"),
        ("n1z", "nn0zd", "n1"),
        ("ci", "bccl", "", f"|- ( ( {A1} e. NN0 /\\ {N1} e. ZZ ) -> "
         f"{CA} e. NN0 )"),
        ("c", "syl2anc", "a1 n1z ci"),
        ("cc", "nn0cnd", "c"),
        ("cm", "mulcomd", "cc m1c"),
        ("qed", "eqtrd", "e cm"),
    ],
)

Q = "( N e. NN0 /\\ K e. NN0 )"
F = "( N FallFac {} )"
E = "( N ^ {} )"


def mot(v):
    """Returns the induction motive at ` v ` ."""
    return f"{F.format(v)} <_ {E.format(v)}"


def sub(tag, v):
    """Steps proving ` ( x = v -> ( mot(x) <-> mot(v) ) ) ` ."""
    h = f"|- ( x = {v} -> "
    return [
        (tag + "a", "oveq2", "", f"{h}{F.format('x')} = {F.format(v)} )"),
        (tag + "b", "oveq2", "", f"{h}{E.format('x')} = {E.format(v)} )"),
        (tag, "breq12d", f"{tag}a {tag}b",
         f"{h}( {mot('x')} <-> {mot(v)} ) )"),
    ]


Y1 = "( y + 1 )"
CTX = f"( ( N e. NN0 /\\ y e. NN0 ) /\\ {mot('y')} )"
C1 = f"( {CTX} /\\ {Y1} <_ N )"
C2 = f"( {CTX} /\\ -. {Y1} <_ N )"
FY = F.format("y")
FY1 = F.format(Y1)
EY = E.format("y")
EY1 = E.format(Y1)

fallfacleexp = dict(
    label="fallfacleexp", lean="descFactorial__le__pow", module=FB,
    text="A falling factorial of a nonnegative integer is at most the "
    "corresponding power.  Compare ~ fallfacgt0 .",
    hyps=[],
    concl=f"|- ( {Q} -> {mot('K')} )",
    dvlines=["$d x y N $.", "$d x y K $."],
    steps=sub("h0", "0") + sub("hy", "y") + sub("h1", Y1) + sub("hn", "K") + [
        ("bn", "id", "", "|- ( N e. NN0 -> N e. NN0 )"),
        ("bc", "nn0cnd", "bn"),
        ("bf", "fallfac0", "", f"|- ( N e. CC -> {F.format('0')} = 1 )"),
        ("bf2", "syl", "bc bf"),
        ("be", "exp0d", "bc"),
        ("beq", "eqtr4d", "bf2 be"),
        ("o", "1red", "", "|- ( N e. NN0 -> 1 e. RR )"),
        ("bo", "eqeltrd", "bf2 o"),
        ("base", "eqled", "bo beq"),
        # Common facts in the step context.
        ("n", "simpll", "", f"|- ( {CTX} -> N e. NN0 )"),
        ("y", "simplr", "", f"|- ( {CTX} -> y e. NN0 )"),
        ("ih", "simpr", "", f"|- ( {CTX} -> {mot('y')} )"),
        ("nr", "nn0red", "n"),
        ("nc", "nn0cnd", "n"),
        ("yr", "nn0red", "y"),
        ("y1", "peano2nn0", "", f"|- ( y e. NN0 -> {Y1} e. NN0 )"),
        ("y1n", "syl", "y y1"),
        ("y1r", "nn0red", "y1n"),
        ("e1", "expp1d", "nc y"),
        ("en", "nn0expcld", "n y1n"),
        ("enr", "nn0red", "en"),
        ("eyn", "nn0expcld", "n y"),
        ("eyr", "nn0red", "eyn"),
        ("fri", "refallfaccl", "", f"|- ( ( N e. RR /\\ {Y1} e. NN0 ) -> "
         f"{FY1} e. RR )"),
        ("fr1", "syl2anc", "nr y1n fri"),
        ("fyi", "refallfaccl", "", f"|- ( ( N e. RR /\\ y e. NN0 ) -> "
         f"{FY} e. RR )"),
        ("fyr", "syl2anc", "nr y fyi"),
        ("gti", "fallfacgt0", "", f"|- ( ( N e. NN0 /\\ {Y1} e. NN0 ) -> "
         f"( 0 < {FY1} <-> {Y1} <_ N ) )"),
        ("gt", "syl2anc", "n y1n gti"),
        # Case ( y + 1 ) <_ N.
        ("an", "simpr", "", f"|- ( {C1} -> {Y1} <_ N )"),
        ("ay", "adantr", "y", f"|- ( {C1} -> y e. NN0 )"),
        ("an0", "adantr", "n", f"|- ( {C1} -> N e. NN0 )"),
        ("anr", "adantr", "nr", f"|- ( {C1} -> N e. RR )"),
        ("ayr", "adantr", "yr", f"|- ( {C1} -> y e. RR )"),
        ("ay1r", "adantr", "y1r", f"|- ( {C1} -> {Y1} e. RR )"),
        ("ayl", "lep1d", "ayr"),
        ("ayn", "letrd", "ayr ay1r anr ayl an"),
        ("ag", "fallfacgt0", "", f"|- ( ( N e. NN0 /\\ y e. NN0 ) -> "
         f"( 0 < {FY} <-> y <_ N ) )"),
        ("ag2", "syl2anc", "an0 ay ag"),
        ("ag3", "mpbird", "ayn ag2"),
        ("afr", "adantr", "fyr", f"|- ( {C1} -> {FY} e. RR )"),
        ("aer", "adantr", "eyr", f"|- ( {C1} -> {EY} e. RR )"),
        ("ar0", "0red", "", f"|- ( {C1} -> 0 e. RR )"),
        ("af0", "ltled", "ar0 afr ag3"),
        ("asr", "resubcld", "anr ayr"),
        ("as0", "subge0d", "anr ayr", f"|- ( {C1} -> ( 0 <_ ( N - y ) <-> "
         "y <_ N ) )"),
        ("as1", "mpbird", "ayn as0"),
        ("ay0", "nn0ge0d", "ay"),
        ("as2", "subge02d", "anr ayr", f"|- ( {C1} -> ( 0 <_ y <-> "
         "( N - y ) <_ N ) )"),
        ("as3", "mpbid", "ay0 as2"),
        ("aih", "adantr", "ih", f"|- ( {C1} -> {mot('y')} )"),
        ("am", "lemul12ad", "afr aer asr anr af0 as1 aih as3"),
        ("anc", "nn0cnd", "an0"),
        ("api", "fallfacp1", "", f"|- ( ( N e. CC /\\ y e. NN0 ) -> {FY1} "
         f"= ( {FY} x. ( N - y ) ) )"),
        ("ap", "syl2anc", "anc ay api"),
        ("ae", "adantr", "e1", f"|- ( {C1} -> {EY1} = ( {EY} x. N ) )"),
        ("am2", "eqbrtrd", "ap am"),
        ("c1", "breqtrrd", "am2 ae"),
        # Case -. ( y + 1 ) <_ N.
        ("bnl", "simpr", "", f"|- ( {C2} -> -. {Y1} <_ N )"),
        ("bgt", "adantr", "gt", f"|- ( {C2} -> ( 0 < {FY1} <-> "
         f"{Y1} <_ N ) )"),
        ("bnt", "mtbird", "bnl bgt"),
        ("bfr", "adantr", "fr1", f"|- ( {C2} -> {FY1} e. RR )"),
        ("br0", "0red", "", f"|- ( {C2} -> 0 e. RR )"),
        ("ble", "lenltd", "bfr br0", f"|- ( {C2} -> ( {FY1} <_ 0 <-> "
         f"-. 0 < {FY1} ) )"),
        ("bf0", "mpbird", "bnt ble"),
        ("ben", "adantr", "en", f"|- ( {C2} -> {EY1} e. NN0 )"),
        ("be0", "nn0ge0d", "ben"),
        ("ber", "nn0red", "ben"),
        ("c2", "letrd", "bfr br0 ber bf0 be0"),
        ("step", "pm2.61dan", "c1 c2"),
        ("qed", "nn0indd", "h0 hy h1 hn base step"),
    ],
)

ALL = [bcmuladd, fallfacleexp]
