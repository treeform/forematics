"""Normed rings and normed modules: second pass, from Mathlib."""
AUTHOR = "opus"
RB = "Mathlib.Analysis.Normed.Ring.Basic"
MB = "Mathlib.Analysis.Normed.Module.Basic"
HX = ("x", "|- X = ( Base ` R )")
HN = ("n", "|- N = ( norm ` R )")
HT = ("t", "|- .x. = ( .r ` R )")
HM = ("m", "|- .- = ( -g ` R )")
HO = ("o", "|- .1. = ( 1r ` R )")
HU = ("u", "|- U = ( Unit ` R )")
PL = "( +g ` R )"
EQS = {
    "be": "|- ( Base ` R ) = ( Base ` R )",
    "ze": "|- ( 0g ` R ) = ( 0g ` R )",
    "pe": f"|- {PL} = {PL}",
    "we": "|- ( Base ` W ) = ( Base ` W )",
    "fm": "|- ( -g ` F ) = ( -g ` F )",
}


def eqids(*names):
    """Returns eqid steps for structure components not in the statement."""
    return [(n, "eqid", "", EQS[n]) for n in names]


# unitnmgt0: Units.norm_pos.
P1 = "( R e. NrmRing /\\ R e. NzRing /\\ A e. U )"
unitnmgt0 = dict(
    label="unitnmgt0", lean="Units.norm__pos", module=RB,
    text="The norm of a unit of a nonzero normed ring is positive.  "
    "Compare ~ unitnmn0 .",
    hyps=[HN, HU],
    concl=f"|- ( {P1} -> 0 < ( N ` A ) )",
    steps=eqids("be", "ze") + [
        ("r", "simp1", "", f"|- ( {P1} -> R e. NrmRing )"),
        ("z", "simp2", "", f"|- ( {P1} -> R e. NzRing )"),
        ("a", "simp3", "", f"|- ( {P1} -> A e. U )"),
        ("ngi", "nrgngp", "", "|- ( R e. NrmRing -> R e. NrmGrp )"),
        ("ng", "syl", "r ngi"),
        ("axi", "unitcl", "be u", "|- ( A e. U -> A e. ( Base ` R ) )"),
        ("ax", "syl", "a axi"),
        ("n0i", "nzrunit", "u ze",
         "|- ( ( R e. NzRing /\\ A e. U ) -> A =/= ( 0g ` R ) )"),
        ("n0", "syl2anc", "z a n0i"),
        ("gti", "nmgt0", "be n ze",
         "|- ( ( R e. NrmGrp /\\ A e. ( Base ` R ) ) -> "
         "( A =/= ( 0g ` R ) <-> 0 < ( N ` A ) ) )"),
        ("gt", "syl2anc", "ng ax gti"),
        ("qed", "mpbid", "n0 gt"),
    ],
)

# nmexpneg: norm_neg_pow.
NZ = "( R e. NrmRing /\\ R e. NzRing )"
P2 = f"( {NZ} /\\ ( M e. NN0 /\\ A e. X ) )"
IA = "( I ` A )"
nmexpneg = dict(
    label="nmexpneg", lean="norm__neg__pow", module=RB,
    text="The norm of a power of the negative of an element of a nonzero "
    "normed ring equals the norm of the power of the element.  Mathlib "
    "does not need the ring to be nonzero.  Compare ~ nmexp and ~ nminv .",
    hyps=[HX, HN, ("i", "|- I = ( invg ` R )"),
          ("e", "|- .^ = ( .g ` ( mulGrp ` R ) )")],
    concl=f"|- ( {P2} -> ( N ` ( M .^ {IA} ) ) = ( N ` ( M .^ A ) ) )",
    steps=[
        ("rz", "simpl", "", f"|- ( {P2} -> {NZ} )"),
        ("r", "simpld", "rz"),
        ("mn", "simprl", "", f"|- ( {P2} -> M e. NN0 )"),
        ("a", "simprr", "", f"|- ( {P2} -> A e. X )"),
        ("ngi", "nrgngp", "", "|- ( R e. NrmRing -> R e. NrmGrp )"),
        ("ng", "syl", "r ngi"),
        ("gri", "ngpgrp", "", "|- ( R e. NrmGrp -> R e. Grp )"),
        ("gr", "syl", "ng gri"),
        ("iai", "grpinvcl", "x i",
         f"|- ( ( R e. Grp /\\ A e. X ) -> {IA} e. X )"),
        ("ia", "syl2anc", "gr a iai"),
        ("e1i", "nmexp", "x n e",
         f"|- ( ( {NZ} /\\ ( M e. NN0 /\\ {IA} e. X ) ) -> "
         f"( N ` ( M .^ {IA} ) ) = ( ( N ` {IA} ) ^ M ) )"),
        ("e1", "syl12anc", "rz mn ia e1i"),
        ("nvi", "nminv", "x n i",
         f"|- ( ( R e. NrmGrp /\\ A e. X ) -> "
         f"( N ` {IA} ) = ( N ` A ) )"),
        ("nv", "syl2anc", "ng a nvi"),
        ("e2", "oveq1d", "nv",
         f"|- ( {P2} -> ( ( N ` {IA} ) ^ M ) = ( ( N ` A ) ^ M ) )"),
        ("e3", "nmexp", "x n e",
         f"|- ( {P2} -> ( N ` ( M .^ A ) ) = ( ( N ` A ) ^ M ) )"),
        ("e4", "eqtrd", "e1 e2"),
        ("qed", "eqtr4d", "e4 e3"),
    ],
)

# nmmulle: norm_mul_le_of_le.
nmmulle = dict(
    label="nmmulle", lean="norm__mul__le__of__le", module=RB,
    text="The norm of a product in a normed ring, with bounds on the norms "
    "of the factors.  Compare ~ nmmul and ~ nmtrile .",
    hyps=[HX, HN, HT,
          ("r", "|- ( ph -> R e. NrmRing )"),
          ("a", "|- ( ph -> A e. X )"),
          ("b", "|- ( ph -> B e. X )"),
          ("s", "|- ( ph -> S e. RR )"),
          ("v", "|- ( ph -> T e. RR )"),
          ("1", "|- ( ph -> ( N ` A ) <_ S )"),
          ("2", "|- ( ph -> ( N ` B ) <_ T )")],
    concl="|- ( ph -> ( N ` ( A .x. B ) ) <_ ( S x. T ) )",
    steps=[
        ("ngi", "nrgngp", "", "|- ( R e. NrmRing -> R e. NrmGrp )"),
        ("ng", "syl", "r ngi"),
        ("mi", "nmmul", "x n t",
         "|- ( ( R e. NrmRing /\\ A e. X /\\ B e. X ) -> "
         "( N ` ( A .x. B ) ) = ( ( N ` A ) x. ( N ` B ) ) )"),
        ("mu", "syl3anc", "r a b mi"),
        ("nai", "nmcl", "x n",
         "|- ( ( R e. NrmGrp /\\ A e. X ) -> ( N ` A ) e. RR )"),
        ("na", "syl2anc", "ng a nai"),
        ("nbi", "nmcl", "x n",
         "|- ( ( R e. NrmGrp /\\ B e. X ) -> ( N ` B ) e. RR )"),
        ("nb", "syl2anc", "ng b nbi"),
        ("gai", "nmge0", "x n",
         "|- ( ( R e. NrmGrp /\\ A e. X ) -> 0 <_ ( N ` A ) )"),
        ("ga", "syl2anc", "ng a gai"),
        ("gbi", "nmge0", "x n",
         "|- ( ( R e. NrmGrp /\\ B e. X ) -> 0 <_ ( N ` B ) )"),
        ("gb", "syl2anc", "ng b gbi"),
        ("le", "lemul12ad", "na s nb v ga gb 1 2"),
        ("qed", "eqbrtrd", "mu le"),
    ],
)


def nmcls(tag, v, fv):
    """Returns steps proving that the norm of v is real."""
    return [
        (tag + "i", "nmcl", "x n",
         f"|- ( ( R e. NrmGrp /\\ {v} e. X ) -> ( N ` {v} ) e. RR )"),
        (tag, "syl2anc", f"ng {fv} {tag}i"),
    ]


def ringpre(p):
    """Returns steps giving the ring facts under the antecedent p."""
    return [
        ("r", "simp1", "", f"|- ( {p} -> R e. NrmRing )"),
        ("abc", "simp2", "", f"|- ( {p} -> ( A e. X /\\ B e. X /\\ "
         "C e. X ) )"),
        ("a", "simp1d", "abc"),
        ("b", "simp2d", "abc"),
        ("c", "simp3d", "abc"),
        ("ri", "nrgring", "", "|- ( R e. NrmRing -> R e. Ring )"),
        ("rg", "syl", "r ri"),
        ("gri", "ringgrp", "", "|- ( R e. Ring -> R e. Grp )"),
        ("gr", "syl", "rg gri"),
        ("ngi", "nrgngp", "", "|- ( R e. NrmRing -> R e. NrmGrp )"),
        ("ng", "syl", "r ngi"),
        ("o1i", "ringidcl", "x o", "|- ( R e. Ring -> .1. e. X )"),
        ("o1", "syl", "rg o1i"),
        ("abi", "ringcl", "x t",
         "|- ( ( R e. Ring /\\ A e. X /\\ B e. X ) -> "
         "( A .x. B ) e. X )"),
        ("ab", "syl3anc", "rg a b abi"),
    ]


def subcl(tag, u, v, fu, fv):
    """Returns steps proving that ( u .- v ) lies in the base set."""
    return [
        (tag + "i", "grpsubcl", "x m",
         f"|- ( ( R e. Grp /\\ {u} e. X /\\ {v} e. X ) -> "
         f"( {u} .- {v} ) e. X )"),
        (tag, "syl3anc", f"gr {fu} {fv} {tag}i"),
    ]


def mulcl(tag, u, v, fu, fv):
    """Returns steps proving that ( u .x. v ) lies in the base set."""
    return [
        (tag + "i", "ringcl", "x t",
         f"|- ( ( R e. Ring /\\ {u} e. X /\\ {v} e. X ) -> "
         f"( {u} .x. {v} ) e. X )"),
        (tag, "syl3anc", f"rg {fu} {fv} {tag}i"),
    ]


# nmsubmulle: norm_sub_mul_le.
P4 = ("( R e. NrmRing /\\ ( A e. X /\\ B e. X /\\ C e. X ) /\\ "
      "( N ` A ) <_ 1 )")
OB = "( .1. .- B )"
AOB = f"( A .x. {OB} )"
CA = "( C .- A )"
CAB = "( C .- ( A .x. B ) )"
nmsubmulle = dict(
    label="nmsubmulle", lean="norm__sub__mul__le", module=RB,
    text="A bound for the norm of ` ( C .- ( A .x. B ) ) ` in a normed "
    "ring when the norm of ` A ` is at most one.  Compare ~ nmtri2 .",
    hyps=[HX, HN, HT, HM, HO],
    concl=f"|- ( {P4} -> ( N ` {CAB} ) <_ "
    f"( ( N ` {CA} ) + ( N ` {OB} ) ) )",
    steps=eqids("pe") + ringpre(P4) + [
        ("h", "simp3", "", f"|- ( {P4} -> ( N ` A ) <_ 1 )"),
    ] + subcl("ob", ".1.", "B", "o1", "b") + subcl("ca", "C", "A", "c", "a")
    + subcl("cab", "C", "( A .x. B )", "c", "ab")
    + mulcl("aob", "A", OB, "a", "ob") + [
        ("e1", "ringsubdi", "x t m rg a o1 b"),
        ("e2i", "ringridm", "x t o",
         "|- ( ( R e. Ring /\\ A e. X ) -> ( A .x. .1. ) = A )"),
        ("e2", "syl2anc", "rg a e2i"),
        ("e3", "oveq1d", "e2",
         f"|- ( {P4} -> ( ( A .x. .1. ) .- ( A .x. B ) ) = "
         "( A .- ( A .x. B ) ) )"),
        ("e4", "eqtrd", "e1 e3"),
        ("e5", "oveq2d", "e4",
         f"|- ( {P4} -> ( {CA} {PL} {AOB} ) = "
         f"( {CA} {PL} ( A .- ( A .x. B ) ) ) )"),
        ("e6i", "grpnpncan", "x pe m",
         "|- ( ( R e. Grp /\\ ( C e. X /\\ A e. X /\\ ( A .x. B ) e. X ) ) "
         f"-> ( {CA} {PL} ( A .- ( A .x. B ) ) ) = {CAB} )"),
        ("e6", "syl13anc", "gr c a ab e6i"),
        ("e7", "eqtrd", "e5 e6"),
        ("t1i", "nmtri", "x n pe",
         f"|- ( ( R e. NrmGrp /\\ {CA} e. X /\\ {AOB} e. X ) -> "
         f"( N ` ( {CA} {PL} {AOB} ) ) <_ "
         f"( ( N ` {CA} ) + ( N ` {AOB} ) ) )"),
        ("t1", "syl3anc", "ng ca aob t1i"),
        ("t2", "fveq2d", "e7",
         f"|- ( {P4} -> ( N ` ( {CA} {PL} {AOB} ) ) = ( N ` {CAB} ) )"),
        ("t3", "eqbrtrrd", "t2 t1"),
        ("m1i", "nmmul", "x n t",
         f"|- ( ( R e. NrmRing /\\ A e. X /\\ {OB} e. X ) -> "
         f"( N ` {AOB} ) = ( ( N ` A ) x. ( N ` {OB} ) ) )"),
        ("m1", "syl3anc", "r a ob m1i"),
    ] + nmcls("na", "A", "a") + nmcls("nob", OB, "ob")
    + nmcls("nca", CA, "ca") + nmcls("ncab", CAB, "cab")
    + nmcls("naob", AOB, "aob") + [
        ("gobi", "nmge0", "x n",
         f"|- ( ( R e. NrmGrp /\\ {OB} e. X ) -> 0 <_ ( N ` {OB} ) )"),
        ("gob", "syl2anc", "ng ob gobi"),
        ("one", "1red", "", f"|- ( {P4} -> 1 e. RR )"),
        ("l1", "lemul1ad", "na one nob gob h"),
        ("nobc", "recnd", "nob"),
        ("l2", "mullidd", "nobc"),
        ("l3", "breqtrd", "l1 l2"),
        ("l4", "eqbrtrd", "m1 l3"),
        ("l5", "leadd2d", "naob nob nca",
         f"|- ( {P4} -> ( ( N ` {AOB} ) <_ ( N ` {OB} ) <-> "
         f"( ( N ` {CA} ) + ( N ` {AOB} ) ) <_ "
         f"( ( N ` {CA} ) + ( N ` {OB} ) ) ) )"),
        ("l6", "mpbid", "l4 l5"),
        ("s1", "readdcld", "nca naob"),
        ("s2", "readdcld", "nca nob"),
        ("qed", "letrd", "ncab s1 s2 t3 l6"),
    ],
)

# nmsubmulle2: norm_sub_mul_le'.
P5 = ("( R e. NrmRing /\\ ( A e. X /\\ B e. X /\\ C e. X ) /\\ "
      "( N ` B ) <_ 1 )")
OA = "( .1. .- A )"
OAB = f"( {OA} .x. B )"
CB = "( C .- B )"
nmsubmulle2 = dict(
    label="nmsubmulle2", lean="norm__sub__mul__le'", module=RB,
    text="A bound for the norm of ` ( C .- ( A .x. B ) ) ` in a normed "
    "ring when the norm of ` B ` is at most one.  Compare ~ nmsubmulle .",
    hyps=[HX, HN, HT, HM, HO],
    concl=f"|- ( {P5} -> ( N ` {CAB} ) <_ "
    f"( ( N ` {OA} ) + ( N ` {CB} ) ) )",
    steps=eqids("pe") + ringpre(P5) + [
        ("h", "simp3", "", f"|- ( {P5} -> ( N ` B ) <_ 1 )"),
    ] + subcl("oa", ".1.", "A", "o1", "a") + subcl("cb", "C", "B", "c", "b")
    + subcl("cab", "C", "( A .x. B )", "c", "ab")
    + mulcl("oab", OA, "B", "oa", "b") + [
        ("e1", "ringsubdir", "x t m rg o1 a b"),
        ("e2i", "ringlidm", "x t o",
         "|- ( ( R e. Ring /\\ B e. X ) -> ( .1. .x. B ) = B )"),
        ("e2", "syl2anc", "rg b e2i"),
        ("e3", "oveq1d", "e2",
         f"|- ( {P5} -> ( ( .1. .x. B ) .- ( A .x. B ) ) = "
         "( B .- ( A .x. B ) ) )"),
        ("e4", "eqtrd", "e1 e3"),
        ("e5", "oveq2d", "e4",
         f"|- ( {P5} -> ( {CB} {PL} {OAB} ) = "
         f"( {CB} {PL} ( B .- ( A .x. B ) ) ) )"),
        ("e6i", "grpnpncan", "x pe m",
         "|- ( ( R e. Grp /\\ ( C e. X /\\ B e. X /\\ ( A .x. B ) e. X ) ) "
         f"-> ( {CB} {PL} ( B .- ( A .x. B ) ) ) = {CAB} )"),
        ("e6", "syl13anc", "gr c b ab e6i"),
        ("e7", "eqtrd", "e5 e6"),
        ("t1i", "nmtri", "x n pe",
         f"|- ( ( R e. NrmGrp /\\ {CB} e. X /\\ {OAB} e. X ) -> "
         f"( N ` ( {CB} {PL} {OAB} ) ) <_ "
         f"( ( N ` {CB} ) + ( N ` {OAB} ) ) )"),
        ("t1", "syl3anc", "ng cb oab t1i"),
        ("t2", "fveq2d", "e7",
         f"|- ( {P5} -> ( N ` ( {CB} {PL} {OAB} ) ) = ( N ` {CAB} ) )"),
        ("t3", "eqbrtrrd", "t2 t1"),
        ("m1i", "nmmul", "x n t",
         f"|- ( ( R e. NrmRing /\\ {OA} e. X /\\ B e. X ) -> "
         f"( N ` {OAB} ) = ( ( N ` {OA} ) x. ( N ` B ) ) )"),
        ("m1", "syl3anc", "r oa b m1i"),
    ] + nmcls("nb", "B", "b") + nmcls("noa", OA, "oa")
    + nmcls("ncb", CB, "cb") + nmcls("ncab", CAB, "cab")
    + nmcls("noab", OAB, "oab") + [
        ("goai", "nmge0", "x n",
         f"|- ( ( R e. NrmGrp /\\ {OA} e. X ) -> 0 <_ ( N ` {OA} ) )"),
        ("goa", "syl2anc", "ng oa goai"),
        ("one", "1red", "", f"|- ( {P5} -> 1 e. RR )"),
        ("l1", "lemul2ad", "nb one noa goa h"),
        ("noac", "recnd", "noa"),
        ("l2", "mulridd", "noac"),
        ("l3", "breqtrd", "l1 l2"),
        ("l4", "eqbrtrd", "m1 l3"),
        ("l5", "leadd2d", "noab noa ncb",
         f"|- ( {P5} -> ( ( N ` {OAB} ) <_ ( N ` {OA} ) <-> "
         f"( ( N ` {CB} ) + ( N ` {OAB} ) ) <_ "
         f"( ( N ` {CB} ) + ( N ` {OA} ) ) ) )"),
        ("l6", "mpbid", "l4 l5"),
        ("s1", "readdcld", "ncb noab"),
        ("s2", "readdcld", "ncb noa"),
        ("l7", "letrd", "ncab s1 s2 t3 l6"),
        ("ncbc", "recnd", "ncb"),
        ("l8", "addcomd", "ncbc noac"),
        ("qed", "breqtrd", "l7 l8"),
    ],
)

# Algebra maps in a normed module which is also a ring.
HA = ("a", "|- A = ( algSc ` W )")
HF = ("f", "|- F = ( Scalar ` W )")
HK = ("k", "|- K = ( Base ` F )")
HS = ("s", "|- .x. = ( .s ` W )")
HO1 = ("o", "|- .1. = ( 1r ` W )")
HNW = ("n", "|- N = ( norm ` W )")
HMF = ("m", "|- M = ( norm ` F )")
HD = ("d", "|- D = ( dist ` W )")
HE = ("e", "|- E = ( dist ` F )")
WR = "( W e. NrmMod /\\ W e. Ring )"
W3 = "( W e. NrmMod /\\ W e. NrmRing /\\ W e. NzRing )"
VB = "( Base ` W )"


def ascl(tag, v, fv):
    """Returns steps rewriting ( A ` v ) as ( v .x. .1. )."""
    return [
        (tag + "i", "asclval", "a f k s o",
         f"|- ( {v} e. K -> ( A ` {v} ) = ( {v} .x. .1. ) )"),
        (tag, "syl", f"{fv} {tag}i"),
    ]


def one(fr):
    """Returns steps proving that .1. lies in the base set of W."""
    return [
        ("o1i", "ringidcl", "we o", f"|- ( W e. Ring -> .1. e. {VB} )"),
        ("o1", "syl", f"{fr} o1i"),
    ]


P6 = "( W e. NrmMod /\\ W e. Ring /\\ X e. K )"
nmascl = dict(
    label="nmascl", lean="norm__algebraMap", module=MB,
    text="The norm of the image of a scalar under the algebra scalar "
    "injection of a normed module which is a ring.  Mathlib assumes a "
    "normed algebra over a normed field.  Compare ~ nmvs and ~ asclval .",
    hyps=[HA, HF, HK, HS, HO1, HNW, HMF],
    concl=f"|- ( {P6} -> ( N ` ( A ` X ) ) = "
    "( ( M ` X ) x. ( N ` .1. ) ) )",
    steps=eqids("we") + [
        ("w", "simp1", "", f"|- ( {P6} -> W e. NrmMod )"),
        ("rg", "simp2", "", f"|- ( {P6} -> W e. Ring )"),
        ("x", "simp3", "", f"|- ( {P6} -> X e. K )"),
    ] + ascl("av", "X", "x") + one("rg") + [
        ("e1", "fveq2d", "av",
         f"|- ( {P6} -> ( N ` ( A ` X ) ) = ( N ` ( X .x. .1. ) ) )"),
        ("vi", "nmvs", "we n s f k m",
         f"|- ( ( W e. NrmMod /\\ X e. K /\\ .1. e. {VB} ) -> "
         "( N ` ( X .x. .1. ) ) = ( ( M ` X ) x. ( N ` .1. ) ) )"),
        ("v", "syl3anc", "w x o1 vi"),
        ("qed", "eqtrd", "e1 v"),
    ],
)

P7 = f"( {W3} /\\ X e. K )"
nmvs1 = dict(
    label="nmvs1", lean="Algebra.norm__smul__one__eq__norm", module=MB,
    text="The norm of a scalar multiple of the unity of a nonzero normed "
    "ring which is a normed module is the norm of the scalar.  Mathlib "
    "assumes a normed algebra over a normed field.  Compare ~ nmvs and "
    "~ nm1 .",
    hyps=[HF, HK, HS, HO1, HNW, HMF],
    concl=f"|- ( {P7} -> ( N ` ( X .x. .1. ) ) = ( M ` X ) )",
    steps=eqids("we") + [
        ("w3", "simpl", "", f"|- ( {P7} -> {W3} )"),
        ("w", "simp1d", "w3"),
        ("nr", "simp2d", "w3"),
        ("nz", "simp3d", "w3"),
        ("x", "simpr", "", f"|- ( {P7} -> X e. K )"),
        ("rgi", "nrgring", "", "|- ( W e. NrmRing -> W e. Ring )"),
        ("rg", "syl", "nr rgi"),
    ] + one("rg") + [
        ("vi", "nmvs", "we n s f k m",
         f"|- ( ( W e. NrmMod /\\ X e. K /\\ .1. e. {VB} ) -> "
         "( N ` ( X .x. .1. ) ) = ( ( M ` X ) x. ( N ` .1. ) ) )"),
        ("v", "syl3anc", "w x o1 vi"),
        ("n1i", "nm1", "n o",
         "|- ( ( W e. NrmRing /\\ W e. NzRing ) -> ( N ` .1. ) = 1 )"),
        ("n1", "syl2anc", "nr nz n1i"),
        ("e", "oveq2d", "n1",
         f"|- ( {P7} -> ( ( M ` X ) x. ( N ` .1. ) ) = "
         "( ( M ` X ) x. 1 ) )"),
        ("fgi", "nlmngp2", "f", "|- ( W e. NrmMod -> F e. NrmGrp )"),
        ("fg", "syl", "w fgi"),
        ("mxi", "nmcl", "k m",
         "|- ( ( F e. NrmGrp /\\ X e. K ) -> ( M ` X ) e. RR )"),
        ("mx", "syl2anc", "fg x mxi"),
        ("mxc", "recnd", "mx"),
        ("mr", "mulridd", "mxc"),
        ("qed", "3eqtrd", "v e mr"),
    ],
)

nmascl1 = dict(
    label="nmascl1", lean="norm__algebraMap'", module=MB,
    text="The norm of the image of a scalar under the algebra scalar "
    "injection of a nonzero normed ring which is a normed module is the "
    "norm of the scalar.  Mathlib assumes a normed algebra over a normed "
    "field.  Compare ~ nmascl .",
    hyps=[HA, HF, HK, HS, HO1, HNW, HMF],
    concl=f"|- ( {P7} -> ( N ` ( A ` X ) ) = ( M ` X ) )",
    steps=[
        ("x", "simpr", "", f"|- ( {P7} -> X e. K )"),
    ] + ascl("av", "X", "x") + [
        ("e1", "fveq2d", "av",
         f"|- ( {P7} -> ( N ` ( A ` X ) ) = ( N ` ( X .x. .1. ) ) )"),
        ("e2", "nmvs1", "f k s o n m",
         f"|- ( {P7} -> ( N ` ( X .x. .1. ) ) = ( M ` X ) )"),
        ("qed", "eqtrd", "e1 e2"),
    ],
)

P8 = f"( {WR} /\\ ( X e. K /\\ Y e. K ) )"
dsascl = dict(
    label="dsascl", lean="dist__algebraMap", module=MB,
    text="The distance between the images of two scalars under the algebra "
    "scalar injection of a normed module which is a ring.  Mathlib assumes "
    "a normed algebra over a normed field.  Compare ~ nlmdsdir .",
    hyps=[HA, HF, HK, HS, HO1, HNW, HD, HE],
    concl=f"|- ( {P8} -> ( ( A ` X ) D ( A ` Y ) ) = "
    "( ( X E Y ) x. ( N ` .1. ) ) )",
    steps=eqids("we") + [
        ("w", "simpll", "", f"|- ( {P8} -> W e. NrmMod )"),
        ("rg", "simplr", "", f"|- ( {P8} -> W e. Ring )"),
        ("x", "simprl", "", f"|- ( {P8} -> X e. K )"),
        ("y", "simprr", "", f"|- ( {P8} -> Y e. K )"),
    ] + ascl("av", "X", "x") + ascl("aw", "Y", "y") + one("rg") + [
        ("eq", "oveq12d", "av aw",
         f"|- ( {P8} -> ( ( A ` X ) D ( A ` Y ) ) = "
         "( ( X .x. .1. ) D ( Y .x. .1. ) ) )"),
        ("dsi", "nlmdsdir", "we s f k d n e",
         f"|- ( ( W e. NrmMod /\\ ( X e. K /\\ Y e. K /\\ .1. e. {VB} ) ) "
         "-> ( ( X E Y ) x. ( N ` .1. ) ) = "
         "( ( X .x. .1. ) D ( Y .x. .1. ) ) )"),
        ("ds", "syl13anc", "w x y o1 dsi"),
        ("qed", "eqtr4d", "eq ds"),
    ],
)

P9 = f"( {W3} /\\ ( X e. K /\\ Y e. K ) )"
XY = "( X ( -g ` F ) Y )"
dsascl1 = dict(
    label="dsascl1", lean="dist__algebraMap'", module=MB,
    text="The algebra scalar injection of a nonzero normed ring which is a "
    "normed module preserves distances.  Mathlib assumes a normed algebra "
    "over a normed field.  Compare ~ dsascl .",
    hyps=[HA, HF, HK, HS, HO1, HNW, HD, HE],
    concl=f"|- ( {P9} -> ( ( A ` X ) D ( A ` Y ) ) = ( X E Y ) )",
    steps=eqids("fm") + [
        ("w3", "simpl", "", f"|- ( {P9} -> {W3} )"),
        ("w", "simp1d", "w3"),
        ("nr", "simp2d", "w3"),
        ("nz", "simp3d", "w3"),
        ("xy", "simpr", "", f"|- ( {P9} -> ( X e. K /\\ Y e. K ) )"),
        ("x", "simpld", "xy"),
        ("y", "simprd", "xy"),
        ("rgi", "nrgring", "", "|- ( W e. NrmRing -> W e. Ring )"),
        ("rg", "syl", "nr rgi"),
        ("wr", "jca", "w rg"),
        ("d1i", "dsascl", "a f k s o n d e",
         f"|- ( ( {WR} /\\ ( X e. K /\\ Y e. K ) ) -> "
         "( ( A ` X ) D ( A ` Y ) ) = ( ( X E Y ) x. ( N ` .1. ) ) )"),
        ("d1", "syl2anc", "wr xy d1i"),
        ("n1i", "nm1", "n o",
         "|- ( ( W e. NrmRing /\\ W e. NzRing ) -> ( N ` .1. ) = 1 )"),
        ("n1", "syl2anc", "nr nz n1i"),
        ("eq", "oveq2d", "n1",
         f"|- ( {P9} -> ( ( X E Y ) x. ( N ` .1. ) ) = "
         "( ( X E Y ) x. 1 ) )"),
        ("fgi", "nlmngp2", "f", "|- ( W e. NrmMod -> F e. NrmGrp )"),
        ("fg", "syl", "w fgi"),
        ("fri", "ngpgrp", "", "|- ( F e. NrmGrp -> F e. Grp )"),
        ("fr", "syl", "fg fri"),
        ("ne", "eqid", "", "|- ( norm ` F ) = ( norm ` F )"),
        ("dvi", "ngpds", "ne k fm e",
         f"|- ( ( F e. NrmGrp /\\ X e. K /\\ Y e. K ) -> "
         f"( X E Y ) = ( ( norm ` F ) ` {XY} ) )"),
        ("dv", "syl3anc", "fg x y dvi"),
        ("sbi", "grpsubcl", "k fm",
         f"|- ( ( F e. Grp /\\ X e. K /\\ Y e. K ) -> {XY} e. K )"),
        ("sb", "syl3anc", "fr x y sbi"),
        ("nri", "nmcl", "k ne",
         f"|- ( ( F e. NrmGrp /\\ {XY} e. K ) -> "
         f"( ( norm ` F ) ` {XY} ) e. RR )"),
        ("nrr", "syl2anc", "fg sb nri"),
        ("dr", "eqeltrd", "dv nrr"),
        ("drc", "recnd", "dr"),
        ("mr", "mulridd", "drc"),
        ("qed", "3eqtrd", "d1 eq mr"),
    ],
)

ALL = [unitnmgt0, nmexpneg, nmmulle, nmsubmulle, nmsubmulle2, nmascl,
       dsascl, nmvs1, nmascl1, dsascl1]
