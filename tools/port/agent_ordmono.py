"""Strictly monotone integer-indexed sequences, from Mathlib."""
AUTHOR = "opus"
MONO = "Mathlib.Order.Monotone.Basic"
FK = "( F ` k )"
FK1 = "( F ` ( k + 1 ) )"
FM = "( F ` M )"
FM1 = "( F ` ( M + 1 ) )"
FN = "( F ` N )"
M1 = "( M + 1 )"
STEP = f"{FK1} < {FK}"
IN3 = "k e. ( M ... ( N - 1 ) )"
DVK = ["$d k F $.", "$d k M $.", "$d k N $.", "$d k ph $."]



def real(tag, v, mem):
    """Steps proving ` ( ph -> ( F ` v ) e. RR ) ` from ` mem ` ."""
    return [
        (tag + "a", "fveq2", "", f"|- ( k = {v} -> {FK} = ( F ` {v} ) )"),
        (tag + "b", "eleq1d", tag + "a",
         f"|- ( k = {v} -> ( {FK} e. RR <-> ( F ` {v} ) e. RR ) )"),
        (tag, "rspcdva", f"{tag}b rall {mem}",
         f"|- ( ph -> ( F ` {v} ) e. RR )"),
    ]


monoord2lt = dict(
    label="monoord2lt", lean="strictAnti__nat__of__succ__lt", module=MONO,
    text="Ordering relation for a strictly monotonic sequence, decreasing "
    "case.  Analogous to ~ monoord2 , with the case ` M = N ` excluded.  "
    "Compare the increasing case ~ smonoord .",
    dvlines=DVK,
    hyps=[
        ("m", "|- ( ph -> M e. ZZ )"),
        ("n", f"|- ( ph -> N e. ( ZZ>= ` {M1} ) )"),
        ("r", "|- ( ( ph /\\ k e. ( M ... N ) ) -> ( F ` k ) e. RR )"),
        ("s", f"|- ( ( ph /\\ {IN3} ) ->\n      {STEP} )"),
    ],
    concl=f"|- ( ph -> {FN} < {FM} )",
    steps=[
        ("ssi", "fzp1ss", "", f"|- ( M e. ZZ -> ( {M1} ... N ) C_ ( M ... N ) )"),
        ("ss", "syl", "m ssi"),
        ("r2a", "sselda", "ss",
         f"|- ( ( ph /\\ k e. ( {M1} ... N ) ) -> k e. ( M ... N ) )"),
        ("r2", "syldan", "r2a r"),
        ("ss3i", "fzp1ss", "",
         f"|- ( M e. ZZ -> ( {M1} ... ( N - 1 ) ) C_ "
         f"( M ... ( N - 1 ) ) )"),
        ("ss3", "syl", "m ss3i"),
        ("r3a", "sselda", "ss3",
         f"|- ( ( ph /\\ k e. ( {M1} ... ( N - 1 ) ) ) -> {IN3} )"),
        ("r3b", "syldan", "r3a s"),
        ("ltr", "ltrelxr", "", "|- < C_ ( RR* X. RR* )"),
        ("rli", "brel", "ltr",
         f"|- ( {STEP} -> ( {FK1} e. RR* /\\ {FK} e. RR* ) )"),
        ("rl", "syl", "r3b rli"),
        ("lti", "xrltle", "",
         f"|- ( ( {FK1} e. RR* /\\ {FK} e. RR* ) -> "
         f"( {STEP} -> {FK1} <_ {FK} ) )"),
        ("lt", "syl", "rl lti"),
        ("r3", "mpd", "r3b lt"),
        ("mo", "monoord2", "n r2 r3"),
        ("all", "ralrimiva", "s", f"|- ( ph -> A. {IN3} {STEP} )"),
        ("n1i", "eluzp1m1", "",
         f"|- ( ( M e. ZZ /\\ N e. ( ZZ>= ` {M1} ) ) -> "
         f"( N - 1 ) e. ( ZZ>= ` M ) )"),
        ("n1", "syl2anc", "m n n1i"),
        ("mi", "eluzfz1", "",
         "|- ( ( N - 1 ) e. ( ZZ>= ` M ) -> M e. ( M ... ( N - 1 ) ) )"),
        ("mm", "syl", "n1 mi"),
        ("sa", "fvoveq1", "", f"|- ( k = M -> {FK1} = {FM1} )"),
        ("sb", "fveq2", "", f"|- ( k = M -> {FK} = {FM} )"),
        ("sc", "breq12d", "sa sb",
         f"|- ( k = M -> ( {STEP} <-> {FM1} < {FM} ) )"),
        ("a", "rspcdva", "sc all mm", f"|- ( ph -> {FM1} < {FM} )"),
        ("nmi", "peano2uzr", "",
         f"|- ( ( M e. ZZ /\\ N e. ( ZZ>= ` {M1} ) ) -> N e. ( ZZ>= ` M ) )"),
        ("nm", "syl2anc", "m n nmi"),
        ("rall", "ralrimiva", "r",
         "|- ( ph -> A. k e. ( M ... N ) ( F ` k ) e. RR )"),
        ("nfi", "eluzfz2", "",
         "|- ( N e. ( ZZ>= ` M ) -> N e. ( M ... N ) )"),
        ("nf", "syl", "nm nfi"),
        *real("rn", "N", "nf"),
        ("m1fi", "eluzfz1", "",
         f"|- ( N e. ( ZZ>= ` {M1} ) -> {M1} e. ( {M1} ... N ) )"),
        ("m1f", "syl", "n m1fi"),
        ("m1g", "sseldd", "ss m1f", f"|- ( ph -> {M1} e. ( M ... N ) )"),
        *real("rm1", M1, "m1g"),
        ("mfi", "eluzfz1", "",
         "|- ( N e. ( ZZ>= ` M ) -> M e. ( M ... N ) )"),
        ("mf", "syl", "nm mfi"),
        *real("rm", "M", "mf"),
        ("qed", "lelttrd", "rn rm1 rm mo a"),
    ],
)

T = "( ZZ>= ` M )"


def pred(v):
    """Returns the induction predicate at ` v ` ."""
    return f"( ph -> {v} <_ ( F ` {v} ) )"


def sub(tag, v):
    """Steps proving ` ( j = v -> ( P(j) <-> P(v) ) ) ` ."""
    return [
        (tag + "a", "id", "", f"|- ( j = {v} -> j = {v} )"),
        (tag + "b", "fveq2", "", f"|- ( j = {v} -> ( F ` j ) = ( F ` {v} ) )"),
        (tag + "c", "breq12d", f"{tag}a {tag}b",
         f"|- ( j = {v} -> ( j <_ ( F ` j ) <-> {v} <_ ( F ` {v} ) ) )"),
        (tag, "imbi2d", f"{tag}c",
         f"|- ( j = {v} -> ( {pred('j')} <-> {pred(v)} ) )"),
    ]


X = f"( ( k e. {T} /\\ ph ) /\\ k <_ {FK} )"
K1 = "( k + 1 )"
monoidle = dict(
    label="monoidle", lean=None, module=MONO,
    text="A strictly increasing sequence of integers from an upper set of "
    "integers to itself satisfies ` N <_ ( F `` N ) ` .  This combines "
    "Mathlib's strictMono__nat__of__lt__succ and StrictMono.le__apply.  "
    "Compare ~ monoord .",
    dvlines=["$d j k F $.", "$d j k M $.", "$d j k N $.", "$d j k ph $.",
             "$d j k Z $.", "$d j k $."],
    hyps=[
        ("z", f"|- Z = {T}"),
        ("f", "|- ( ph -> F : Z --> Z )"),
        ("i", f"|- ( ( ph /\\ k e. Z ) -> {FK} < {FK1} )"),
        ("n", "|- ( ph -> N e. Z )"),
    ],
    concl=f"|- ( ph -> N <_ {FN} )",
    steps=[
        *sub("s1", "M"),
        *sub("s2", "k"),
        *sub("s3", K1),
        *sub("s4", "N"),
        ("nt", "eleqtrdi", "n z", f"|- ( ph -> N e. {T} )"),
        ("mzi", "eluzel2", "", f"|- ( N e. {T} -> M e. ZZ )"),
        ("mz", "syl", "nt mzi"),
        ("mti", "uzid", "", f"|- ( M e. ZZ -> M e. {T} )"),
        ("mt", "syl", "mz mti"),
        ("mzz", "eleqtrrdi", "mt z", "|- ( ph -> M e. Z )"),
        ("fm", "ffvelcdmd", "f mzz", f"|- ( ph -> {FM} e. Z )"),
        ("fmt", "eleqtrdi", "fm z", f"|- ( ph -> {FM} e. {T} )"),
        ("bli", "eluzle", "", f"|- ( {FM} e. {T} -> M <_ {FM} )"),
        ("bl", "syl", "fmt bli"),
        ("b", "a1i", "bl", f"|- ( M e. ZZ -> {pred('M')} )"),
        ("kt", "simpll", "", f"|- ( {X} -> k e. {T} )"),
        ("p", "simplr", "", f"|- ( {X} -> ph )"),
        ("le", "simpr", "", f"|- ( {X} -> k <_ {FK} )"),
        ("kz", "eleqtrrdi", "kt z", f"|- ( {X} -> k e. Z )"),
        ("lt", "syl2anc", "p kz i"),
        ("ff", "syl", "p f"),
        ("fk", "ffvelcdmd", "ff kz", f"|- ( {X} -> {FK} e. Z )"),
        ("fkt", "eleqtrdi", "fk z", f"|- ( {X} -> {FK} e. {T} )"),
        ("fkzi", "eluzelz", "", f"|- ( {FK} e. {T} -> {FK} e. ZZ )"),
        ("fkz", "syl", "fkt fkzi"),
        ("fkr", "zred", "fkz"),
        ("k1i", "peano2uz", "", f"|- ( k e. {T} -> {K1} e. {T} )"),
        ("k1t", "syl", "kt k1i"),
        ("k1z", "eleqtrrdi", "k1t z", f"|- ( {X} -> {K1} e. Z )"),
        ("fk1", "ffvelcdmd", "ff k1z", f"|- ( {X} -> {FK1} e. Z )"),
        ("fk1t", "eleqtrdi", "fk1 z", f"|- ( {X} -> {FK1} e. {T} )"),
        ("fk1zi", "eluzelz", "", f"|- ( {FK1} e. {T} -> {FK1} e. ZZ )"),
        ("fk1z", "syl", "fk1t fk1zi"),
        ("fk1r", "zred", "fk1z"),
        ("kzzi", "eluzelz", "", f"|- ( k e. {T} -> k e. ZZ )"),
        ("kzz", "syl", "kt kzzi"),
        ("kr", "zred", "kzz"),
        ("klt", "lelttrd", "kr fkr fk1r le lt", f"|- ( {X} -> k < {FK1} )"),
        ("zli", "zltp1le", "",
         f"|- ( ( k e. ZZ /\\ {FK1} e. ZZ ) -> "
         f"( k < {FK1} <-> {K1} <_ {FK1} ) )"),
        ("zl", "syl2anc", "kzz fk1z zli"),
        ("st", "mpbid", "klt zl"),
        ("ste", "exp31", "st"),
        ("stp", "a2d", "ste"),
        ("ind", "uzind4", "s1 s2 s3 s4 b stp",
         f"|- ( N e. {T} -> {pred('N')} )"),
        ("qed", "mpcom", "nt ind"),
    ],
)

ALL = [monoord2lt, monoidle]
