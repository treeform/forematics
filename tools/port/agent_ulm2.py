"""Subsequences of convergent and Cauchy sequences, from Mathlib."""
AUTHOR = "opus"
TEND = "Mathlib.Order.Filter.AtTopBot.Tendsto"
CAU = "Mathlib.Topology.UniformSpace.Cauchy"
T = "( ZZ>= ` M )"
UJ = "( ZZ>= ` j )"
def dv(bound, others):
    """Returns distinct variable lines for a list of bound variables."""
    b = " ".join(bound)
    return [f"$d {b} $."] + [f"$d {b} {v} $." for v in others]


def key(tag, v):
    """Step ` ( ( ( ph /\\ j e. Z ) /\\ v e. UJ ) -> ( G ` v ) e. UJ ) ` ."""
    return (tag, "monoiuz", "z g i",
            f"|- ( ( ( ph /\\ j e. Z ) /\\ {v} e. {UJ} ) -> "
            f"( G ` {v} ) e. {UJ} )")


C = f"( ( ph /\\ j e. Z ) /\\ k e. {UJ} )"
monoiuz = dict(
    label="monoiuz", lean=None, module=TEND,
    text="If ` F ` is a strictly increasing map from an upper set of "
    "integers to itself, then ` ( F `` k ) ` is at least ` j ` whenever "
    "` k ` is.  This is the index form of Mathlib's "
    "StrictMono.tendsto__atTop, obtained from ~ monoidle .",
    dvlines=["$d j k n F $.", "$d j k n M $.", "$d j k n Z $.",
             "$d j k n ph $.", "$d j k n $."],
    hyps=[
        ("z", f"|- Z = {T}"),
        ("f", "|- ( ph -> F : Z --> Z )"),
        ("i", "|- ( ( ph /\\ n e. Z ) -> ( F ` n ) < ( F ` ( n + 1 ) ) )"),
    ],
    concl=f"|- ( {C} -> ( F ` k ) e. {UJ} )",
    steps=[
        ("f2", "ad2antrr", "f", f"|- ( {C} -> F : Z --> Z )"),
        ("i1", "adantlr", "i",
         "|- ( ( ( ph /\\ j e. Z ) /\\ n e. Z ) -> "
         "( F ` n ) < ( F ` ( n + 1 ) ) )"),
        ("i2", "adantlr", "i1",
         f"|- ( ( {C} /\\ n e. Z ) -> ( F ` n ) < ( F ` ( n + 1 ) ) )"),
        ("jz", "simplr", "", f"|- ( {C} -> j e. Z )"),
        ("kj", "simpr", "", f"|- ( {C} -> k e. {UJ} )"),
        ("kzi", "uztrn2", "z", f"|- ( ( j e. Z /\\ k e. {UJ} ) -> k e. Z )"),
        ("kz", "syl2anc", "jz kj kzi"),
        ("le", "monoidle", "z f2 i2 kz", f"|- ( {C} -> k <_ ( F ` k ) )"),
        ("fk", "ffvelcdmd", "f2 kz", f"|- ( {C} -> ( F ` k ) e. Z )"),
        ("fkt", "eleqtrdi", "fk z", f"|- ( {C} -> ( F ` k ) e. {T} )"),
        ("fkzi", "eluzelz", "", f"|- ( ( F ` k ) e. {T} -> ( F ` k ) e. ZZ )"),
        ("fkz", "syl", "fkt fkzi"),
        ("kzzi", "eluzelz", "", f"|- ( k e. {UJ} -> k e. ZZ )"),
        ("kzz", "syl", "kj kzzi"),
        ("e1i", "eluz2", "",
         "|- ( ( F ` k ) e. ( ZZ>= ` k ) <-> "
         "( k e. ZZ /\\ ( F ` k ) e. ZZ /\\ k <_ ( F ` k ) ) )"),
        ("e1", "syl3anbrc", "kzz fkz le e1i"),
        ("ti", "uztrn", "",
         f"|- ( ( ( F ` k ) e. ( ZZ>= ` k ) /\\ k e. {UJ} ) -> "
         f"( F ` k ) e. {UJ} )"),
        ("qed", "syl2anc", "e1 kj ti"),
    ],
)

STRICT = "|- ( ( ph /\\ n e. Z ) -> ( G ` n ) < ( G ` ( n + 1 ) ) )"
EM = f"E. j e. Z A. m e. {UJ} ( F ` m ) e. u"
EK = f"E. j e. Z A. k e. {UJ} ( F ` ( G ` k ) ) e. u"
AM = f"( P e. X /\\ A. u e. J ( P e. u -> {EM} ) )"
AK = f"( P e. X /\\ A. u e. J ( P e. u -> {EK} ) )"
FG = "( F o. G )"


def comp(tag):
    """Steps proving that ` ( F o. G ) ` maps ` Z ` to ` X ` ."""
    return [
        (tag + "i", "fco", "",
         f"|- ( ( F : Z --> X /\\ G : Z --> Z ) -> {FG} : Z --> X )"),
        (tag, "syl2anc", "f g " + tag + "i"),
    ]


lmsubseq = dict(
    label="lmsubseq", lean=None, module=TEND,
    text="A subsequence of a convergent sequence in a topological space "
    "converges to the same limit.  The index map ` G ` is strictly "
    "increasing.  This combines Mathlib's Filter.Tendsto.comp and "
    "StrictMono.tendsto__atTop.  Compare ~ lmcvg and ~ monoiuz .",
    dvlines=dv(["j", "k", "m", "n", "u"],
               ["F", "G", "J", "M", "P", "X", "Z", "ph"]),
    hyps=[
        ("z", f"|- Z = {T}"),
        ("j", "|- ( ph -> J e. ( TopOn ` X ) )"),
        ("m", "|- ( ph -> M e. ZZ )"),
        ("f", "|- ( ph -> F : Z --> X )"),
        ("g", "|- ( ph -> G : Z --> Z )"),
        ("i", STRICT),
        ("l", "|- ( ph -> F ( ~~>t ` J ) P )"),
    ],
    concl=f"|- ( ph -> {FG} ( ~~>t ` J ) P )",
    steps=[
        key("key", "k"),
        ("sa", "fveq2", "", "|- ( m = ( G ` k ) -> ( F ` m ) = "
         "( F ` ( G ` k ) ) )"),
        ("sb", "eleq1d", "sa", "|- ( m = ( G ` k ) -> ( ( F ` m ) e. u <-> "
         "( F ` ( G ` k ) ) e. u ) )"),
        ("rv", "rspcv", "sb",
         f"|- ( ( G ` k ) e. {UJ} -> ( A. m e. {UJ} ( F ` m ) e. u -> "
         f"( F ` ( G ` k ) ) e. u ) )"),
        ("r1", "syl", "key rv"),
        ("r2", "ralrimdva", "r1",
         f"|- ( ( ph /\\ j e. Z ) -> ( A. m e. {UJ} ( F ` m ) e. u -> "
         f"A. k e. {UJ} ( F ` ( G ` k ) ) e. u ) )"),
        ("r3", "reximdva", "r2", f"|- ( ph -> ( {EM} -> {EK} ) )"),
        ("r4", "imim2d", "r3",
         f"|- ( ph -> ( ( P e. u -> {EM} ) -> ( P e. u -> {EK} ) ) )"),
        ("r5", "ralimdv", "r4",
         f"|- ( ph -> ( A. u e. J ( P e. u -> {EM} ) -> "
         f"A. u e. J ( P e. u -> {EK} ) ) )"),
        ("r6", "anim2d", "r5", f"|- ( ph -> ( {AM} -> {AK} ) )"),
        ("ve", "eqidd", "", "|- ( ( ph /\\ m e. Z ) -> ( F ` m ) = ( F ` m ) )"),
        ("b1", "lmbrf", "j z m f ve",
         f"|- ( ph -> ( F ( ~~>t ` J ) P <-> {AM} ) )"),
        ("c1", "mpbid", "l b1"),
        ("c2", "mpd", "c1 r6"),
        *comp("fg"),
        ("vci", "fvco3", "",
         f"|- ( ( G : Z --> Z /\\ k e. Z ) -> ( {FG} ` k ) = "
         f"( F ` ( G ` k ) ) )"),
        ("vc", "sylan", "g vci"),
        ("b2", "lmbrf", "j z m fg vc",
         f"|- ( ph -> ( {FG} ( ~~>t ` J ) P <-> {AK} ) )"),
        ("qed", "mpbird", "c2 b2"),
    ],
)

C4 = f"( ( ( ph /\\ j e. Z ) /\\ m e. {UJ} ) /\\ k e. {UJ} )"
PF = "( ( F ` a ) D ( F ` b ) ) < x"
PG = "( ( F ` ( G ` m ) ) D ( F ` ( G ` k ) ) ) < x"
PC = f"( ( {FG} ` m ) D ( {FG} ` k ) ) < x"
AF = f"A. a e. {UJ} A. b e. {UJ} {PF}"
AC = f"A. m e. {UJ} A. k e. {UJ} {PC}"


def onz(tag, v, mem):
    """Steps proving ` ( C4 -> ( ( F o. G ) ` v ) = ( F ` ( G ` v ) ) ) ` ."""
    return [
        (tag + "i", "uztrn2", "z", f"|- ( ( j e. Z /\\ {v} e. {UJ} ) -> "
         f"{v} e. Z )"),
        (tag + "z", "syl2anc", f"jz {mem} {tag}i"),
        (tag + "v", "fvco3", "",
         f"|- ( ( G : Z --> Z /\\ {v} e. Z ) -> ( {FG} ` {v} ) = "
         f"( F ` ( G ` {v} ) ) )"),
        (tag, "syl2anc", f"g4 {tag}z {tag}v"),
    ]


causubseq = dict(
    label="causubseq", lean=None, module=CAU,
    text="A subsequence of a Cauchy sequence is Cauchy.  The index map "
    "` G ` is strictly increasing.  This combines Mathlib's "
    "CauchySeq.comp__tendsto and StrictMono.tendsto__atTop.  Compare "
    "~ cauf2 and ~ monoiuz .",
    dvlines=dv(["a", "b", "j", "k", "m", "n", "x"],
               ["D", "F", "G", "M", "X", "Z", "ph"]),
    hyps=[
        ("z", f"|- Z = {T}"),
        ("d", "|- ( ph -> D e. ( *Met ` X ) )"),
        ("m", "|- ( ph -> M e. ZZ )"),
        ("f", "|- ( ph -> F : Z --> X )"),
        ("g", "|- ( ph -> G : Z --> Z )"),
        ("i", STRICT),
        ("c", "|- ( ph -> F e. ( Cau ` D ) )"),
    ],
    concl=f"|- ( ph -> {FG} e. ( Cau ` D ) )",
    steps=[
        key("keyk", "k"),
        key("keym", "m"),
        ("gm", "adantr", "keym", f"|- ( {C4} -> ( G ` m ) e. {UJ} )"),
        ("gk", "adantlr", "keyk", f"|- ( {C4} -> ( G ` k ) e. {UJ} )"),
        ("s1a", "fveq2", "", "|- ( a = ( G ` m ) -> ( F ` a ) = "
         "( F ` ( G ` m ) ) )"),
        ("s1b", "oveq1d", "s1a", "|- ( a = ( G ` m ) -> ( ( F ` a ) D "
         "( F ` b ) ) = ( ( F ` ( G ` m ) ) D ( F ` b ) ) )"),
        ("s1", "breq1d", "s1b", f"|- ( a = ( G ` m ) -> ( {PF} <-> "
         "( ( F ` ( G ` m ) ) D ( F ` b ) ) < x ) )"),
        ("s2a", "fveq2", "", "|- ( b = ( G ` k ) -> ( F ` b ) = "
         "( F ` ( G ` k ) ) )"),
        ("s2b", "oveq2d", "s2a", "|- ( b = ( G ` k ) -> "
         "( ( F ` ( G ` m ) ) D ( F ` b ) ) = "
         "( ( F ` ( G ` m ) ) D ( F ` ( G ` k ) ) ) )"),
        ("s2", "breq1d", "s2b", "|- ( b = ( G ` k ) -> "
         f"( ( ( F ` ( G ` m ) ) D ( F ` b ) ) < x <-> {PG} ) )"),
        ("rv", "rspc2v", "s1 s2",
         f"|- ( ( ( G ` m ) e. {UJ} /\\ ( G ` k ) e. {UJ} ) -> "
         f"( {AF} -> {PG} ) )"),
        ("r1", "syl2anc", "gm gk rv"),
        ("jz", "simpllr", "", f"|- ( {C4} -> j e. Z )"),
        ("mj", "simplr", "", f"|- ( {C4} -> m e. {UJ} )"),
        ("kj", "simpr", "", f"|- ( {C4} -> k e. {UJ} )"),
        ("g4", "ad3antrrr", "g", f"|- ( {C4} -> G : Z --> Z )"),
        *onz("em", "m", "mj"),
        *onz("ek", "k", "kj"),
        ("eo", "oveq12d", "em ek",
         f"|- ( {C4} -> ( ( {FG} ` m ) D ( {FG} ` k ) ) = "
         "( ( F ` ( G ` m ) ) D ( F ` ( G ` k ) ) ) )"),
        ("eb", "breq1d", "eo", f"|- ( {C4} -> ( {PC} <-> {PG} ) )"),
        ("r2", "sylibrd", "r1 eb"),
        ("r3", "ralrimdva", "r2",
         f"|- ( ( ( ph /\\ j e. Z ) /\\ m e. {UJ} ) -> ( {AF} -> "
         f"A. k e. {UJ} {PC} ) )"),
        ("r4", "ralrimdva", "r3",
         f"|- ( ( ph /\\ j e. Z ) -> ( {AF} -> {AC} ) )"),
        ("r5", "reximdva", "r4",
         f"|- ( ph -> ( E. j e. Z {AF} -> E. j e. Z {AC} ) )"),
        ("r6", "ralimdv", "r5",
         f"|- ( ph -> ( A. x e. RR+ E. j e. Z {AF} -> "
         f"A. x e. RR+ E. j e. Z {AC} ) )"),
        ("b1", "cauf2", "z d m f",
         f"|- ( ph -> ( F e. ( Cau ` D ) <-> A. x e. RR+ E. j e. Z {AF} ) )"),
        ("c1", "mpbid", "c b1"),
        ("c2", "mpd", "c1 r6"),
        *comp("fg"),
        ("b2", "cauf2", "z d m fg",
         f"|- ( ph -> ( {FG} e. ( Cau ` D ) <-> "
         f"A. x e. RR+ E. j e. Z {AC} ) )"),
        ("qed", "mpbird", "c2 b2"),
    ],
)

GP = "( n e. Z |-> ( n + K ) )"
Q = "( ph /\\ i e. Z )"


def inz(tag, ctx, v, mem):
    """Steps proving ` ( ctx -> ( v + K ) e. Z ) ` from step ` mem ` ."""
    return [
        (tag + "t", "eleqtrdi", f"{mem} z", f"|- ( {ctx} -> {v} e. {T} )"),
        (tag + "k", "adantr", "k", f"|- ( {ctx} -> K e. NN0 )"),
        (tag + "i", "uzaddcl", "", f"|- ( ( {v} e. {T} /\\ K e. NN0 ) -> "
         f"( {v} + K ) e. {T} )"),
        (tag + "a", "syl2anc", f"{tag}t {tag}k {tag}i"),
        (tag, "eleqtrrdi", f"{tag}a z", f"|- ( {ctx} -> ( {v} + K ) e. Z )"),
    ]


lmshft = dict(
    label="lmshft", lean=None, module="Mathlib.Order.Filter.AtTopBot.Basic",
    text="A sequence shifted by ` K ` terms converges to the same limit.  "
    "This is the forward direction of Mathlib's "
    "Filter.tendsto__add__atTop__iff__nat, obtained from ~ lmsubseq .  "
    "Compare ~ climshft .",
    dvlines=dv(["i", "n", "y"], ["F", "J", "K", "M", "P", "X", "Z", "ph"]),
    hyps=[
        ("z", f"|- Z = {T}"),
        ("j", "|- ( ph -> J e. ( TopOn ` X ) )"),
        ("m", "|- ( ph -> M e. ZZ )"),
        ("f", "|- ( ph -> F : Z --> X )"),
        ("k", "|- ( ph -> K e. NN0 )"),
        ("l", "|- ( ph -> F ( ~~>t ` J ) P )"),
    ],
    concl="|- ( ph -> ( n e. Z |-> ( F ` ( n + K ) ) ) ( ~~>t ` J ) P )",
    steps=[
        ("nz", "simpr", "", "|- ( ( ph /\\ n e. Z ) -> n e. Z )"),
        *inz("cn", "( ph /\\ n e. Z )", "n", "nz"),
        ("gf", "fmpttd", "cn", f"|- ( ph -> {GP} : Z --> Z )"),
        ("ge", "eqid", "", f"|- {GP} = {GP}"),
        ("iz", "simpr", "", f"|- ( {Q} -> i e. Z )"),
        *inz("ci", Q, "i", "iz"),
        ("su1", "oveq1", "", "|- ( n = i -> ( n + K ) = ( i + K ) )"),
        ("v1", "fvmptd3", "ge su1 iz ci",
         f"|- ( {Q} -> ( {GP} ` i ) = ( i + K ) )"),
        ("i1i", "peano2uzs", "z", "|- ( i e. Z -> ( i + 1 ) e. Z )"),
        ("i1", "syl", "iz i1i"),
        *inz("cj", Q, "( i + 1 )", "i1"),
        ("su2", "oveq1", "",
         "|- ( n = ( i + 1 ) -> ( n + K ) = ( ( i + 1 ) + K ) )"),
        ("v2", "fvmptd3", "ge su2 i1 cj",
         f"|- ( {Q} -> ( {GP} ` ( i + 1 ) ) = ( ( i + 1 ) + K ) )"),
        ("izi", "eluzelz", "", f"|- ( i e. {T} -> i e. ZZ )"),
        ("izz", "syl", "cit izi"),
        ("ir", "zred", "izz"),
        ("i1ri", "peano2re", "", "|- ( i e. RR -> ( i + 1 ) e. RR )"),
        ("i1r", "syl", "ir i1ri"),
        ("kr", "nn0red", "cik"),
        ("lt1", "ltp1d", "ir"),
        ("lt2", "ltadd1d", "ir i1r kr"),
        ("lt3", "mpbid", "lt1 lt2"),
        ("st", "3brtr4d", "lt3 v1 v2"),
        ("sub", "lmsubseq", "z j m f gf st l"),
        ("fe", "feqmptd", "f", "|- ( ph -> F = ( y e. Z |-> ( F ` y ) ) )"),
        ("gq", "eqidd", "", f"|- ( ph -> {GP} = {GP} )"),
        ("fy", "fveq2", "",
         "|- ( y = ( n + K ) -> ( F ` y ) = ( F ` ( n + K ) ) )"),
        ("co", "fmptco", "cn gq fe fy"),
        ("br", "breq1d", "co", f"|- ( ph -> ( ( F o. {GP} ) ( ~~>t ` J ) P "
         "<-> ( n e. Z |-> ( F ` ( n + K ) ) ) ( ~~>t ` J ) P ) )"),
        ("qed", "mpbid", "sub br"),
    ],
)

ALL = [monoiuz, lmsubseq, causubseq, lmshft]
