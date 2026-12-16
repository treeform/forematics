"""Membership laws for left ideals and facts about ideal spans."""
AUTHOR = "opus"
DEFS = "Mathlib.RingTheory.Ideal.Defs"
LATT = "Mathlib.RingTheory.Ideal.Lattice"
SPAN = "Mathlib.RingTheory.Ideal.Span"
HYPS = {
    "u": "|- U = ( LIdeal ` R )",
    "u2": "|- U = ( 2Ideal ` R )",
    "b": "|- B = ( Base ` R )",
    "n": "|- N = ( invg ` R )",
    "p": "|- .+ = ( +g ` R )",
    "t": "|- .x. = ( .r ` R )",
    "e": "|- E = ( Unit ` R )",
    "o": "|- .1. = ( 1r ` R )",
    "d": "|- .|| = ( ||r ` R )",
    "g": "|- .^ = ( .g ` ( mulGrp ` R ) )",
    "k": "|- K = ( RSpan ` R )",
    "z": "|- .0. = ( 0g ` R )",
}
RU = "( R e. Ring /\\ I e. U )"
SG = "I e. ( SubGrp ` R )"
GSTEP = ("g", "lidlsubg", "u", f"|- ( {RU} -> {SG} )")
LM = "( ringLMod ` R )"
SC = f"( Scalar ` {LM} )"
MG = "( mulGrp ` R )"
BR = "( Base ` R )"
LI = "( LIdeal ` R )"


def hyps(names):
    """Returns the hypotheses with the given short names."""
    return [(h, HYPS[h]) for h in names.split()]


def eqid(name, cls):
    """Returns a step proving that a class equals itself."""
    return (name, "eqid", "", f"|- {cls} = {cls}")


# Steps turning ring hypotheses into hypotheses about ` ( ringLMod ` R ) ` .
RLMB = [("rb", "rlmbas", "", f"|- {BR} = ( Base ` {LM} )"), ("v", "eqtri", "b rb")]
RLMK = [("rv", "rspval", "",
         f"|- ( RSpan ` R ) = ( LSpan ` {LM} )"), ("kk", "eqtri", "k rv")]
RLMZ = [("r0", "rlm0", "", f"|- ( 0g ` R ) = ( 0g ` {LM} )"), ("zz", "eqtri", "z r0")]
RLMOD = ("lm", "rlmlmod", "", f"|- ( R e. Ring -> {LM} e. LMod )")

C3 = "( R e. Ring /\\ I e. U /\\ X e. B )"
lidlnegclb = dict(
    label="lidlnegclb", lean="Ideal.neg__mem__iff", module=DEFS,
    text="An element is in a left ideal iff its negative is.  "
    "Biconditional form of ~ lidlnegcl .",
    hyps=hyps("u b n"),
    concl=f"|- ( {C3} -> ( ( N ` X ) e. I <-> X e. I ) )",
    steps=[
        GSTEP,
        ("g3", "3adant3", "g", f"|- ( {C3} -> {SG} )"),
        ("x", "simp3", "", f"|- ( {C3} -> X e. B )"),
        ("ib", "subginvclb", "b n",
         f"|- ( ( {SG} /\\ X e. B ) -> ( ( N ` X ) e. I <-> X e. I ) )"),
        ("qed", "syl2anc", "g3 x ib"),
    ],
)


def addcl(label, lean, text, xin):
    """Packs a cancellation law for a sum with one summand in the ideal."""
    pre = "( X e. I /\\ Y e. B )" if xin else "( X e. B /\\ Y e. I )"
    c = f"( {RU} /\\ {pre} )"
    free = "Y" if xin else "X"
    return dict(
        label=label, lean=lean, module=DEFS, text=text,
        hyps=hyps("u b p"),
        concl=f"|- ( {c} -> ( ( X .+ Y ) e. I <-> {free} e. I ) )",
        steps=[
            GSTEP,
            ("g2", "adantr", "g", f"|- ( {c} -> {SG} )"),
            ("x", "simprl", "", f"|- ( {c} -> X e. {'I' if xin else 'B'} )"),
            ("y", "simprr", "", f"|- ( {c} -> Y e. {'B' if xin else 'I'} )"),
            ("ab", "subgaddclb1" if xin else "subgaddclb2", "b p",
             f"|- ( ( {SG} /\\ {'X' if xin else 'Y'} e. I /\\ "
             f"{free} e. B ) -> ( ( X .+ Y ) e. I <-> {free} e. I ) )"),
            ("qed", "syl3anc", "g2 x y ab" if xin else "g2 y x ab"),
        ],
    )


lidladdclbr = addcl(
    "lidladdclbr", "Ideal.add__mem__iff__right",
    "If the first summand is in a left ideal, the sum is in the ideal "
    "iff the second summand is.  Compare ~ lidlacl .",
    True,
)

lidladdclbl = addcl(
    "lidladdclbl", "Ideal.add__mem__iff__left",
    "If the second summand is in a left ideal, the sum is in the ideal "
    "iff the first summand is.  Compare ~ lidlacl .",
    False,
)

CU = f"( {RU} /\\ ( X e. B /\\ Y e. E ) )"
DU = f"( {CU} /\\ ( Y .x. X ) e. I )"
EU = f"( {CU} /\\ X e. I )"
JY = "( ( invr ` R ) ` Y )"
ONE = "( 1r ` R )"
lidlmclbu = dict(
    label="lidlmclbu", lean="Ideal.unit__mul__mem__iff__mem", module=DEFS,
    text="Multiplying on the left by a unit does not change membership in "
    "a left ideal.  Compare ~ lidlmcl .",
    hyps=hyps("u b t e"),
    concl=f"|- ( {CU} -> ( ( Y .x. X ) e. I <-> X e. I ) )",
    steps=[
        eqid("ji", "( invr ` R )"),
        eqid("oi", ONE),
        ("us", "unitss", "b e"),
        ("r", "simplll", "", f"|- ( {DU} -> R e. Ring )"),
        ("i", "simpllr", "", f"|- ( {DU} -> I e. U )"),
        ("x", "simplrl", "", f"|- ( {DU} -> X e. B )"),
        ("y", "simplrr", "", f"|- ( {DU} -> Y e. E )"),
        ("yx", "simpr", "", f"|- ( {DU} -> ( Y .x. X ) e. I )"),
        ("yb", "sselid", "us y"),
        ("jei", "unitinvcl", "e ji",
         f"|- ( ( R e. Ring /\\ Y e. E ) -> {JY} e. E )"),
        ("je", "syl2anc", "r y jei"),
        ("jb", "sselid", "us je"),
        ("mci", "lidlmcl", "u b t",
         f"|- ( ( {RU} /\\ ( {JY} e. B /\\ ( Y .x. X ) e. I ) ) -> "
         f"( {JY} .x. ( Y .x. X ) ) e. I )"),
        ("mc", "syl22anc", "r i jb yx mci"),
        ("asi", "ringass", "b t",
         f"|- ( ( R e. Ring /\\ ( {JY} e. B /\\ Y e. B /\\ X e. B ) ) -> "
         f"( ( {JY} .x. Y ) .x. X ) = ( {JY} .x. ( Y .x. X ) ) )"),
        ("as", "syl13anc", "r jb yb x asi"),
        ("lii", "unitlinv", "e ji t oi",
         f"|- ( ( R e. Ring /\\ Y e. E ) -> ( {JY} .x. Y ) = {ONE} )"),
        ("li", "syl2anc", "r y lii"),
        ("o1", "oveq1d", "li",
         f"|- ( {DU} -> ( ( {JY} .x. Y ) .x. X ) = ( {ONE} .x. X ) )"),
        ("lmi", "ringlidm", "b t oi",
         f"|- ( ( R e. Ring /\\ X e. B ) -> ( {ONE} .x. X ) = X )"),
        ("lm", "syl2anc", "r x lmi"),
        ("e1", "eqtrd", "o1 lm"),
        ("e2", "eqtr3d", "as e1"),
        ("d1", "eqeltrrd", "e2 mc"),
        ("r2", "simplll", "", f"|- ( {EU} -> R e. Ring )"),
        ("i2", "simpllr", "", f"|- ( {EU} -> I e. U )"),
        ("y2", "simplrr", "", f"|- ( {EU} -> Y e. E )"),
        ("x2", "simpr", "", f"|- ( {EU} -> X e. I )"),
        ("yb2", "sselid", "us y2"),
        ("mci2", "lidlmcl", "u b t",
         f"|- ( ( {RU} /\\ ( Y e. B /\\ X e. I ) ) -> ( Y .x. X ) e. I )"),
        ("d2", "syl22anc", "r2 i2 yb2 x2 mci2"),
        ("qed", "impbida", "d1 d2"),
    ],
)

RC = "( R e. CRing /\\ I e. U )"
CC = f"( {RC} /\\ ( X e. B /\\ Y e. E ) )"
lidlmclbu2 = dict(
    label="lidlmclbu2", lean="Ideal.mul__unit__mem__iff__mem", module=DEFS,
    text="In a commutative ring, multiplying by a unit does not change "
    "membership in an ideal.  Compare ~ lidlmclbu .",
    hyps=hyps("u b t e"),
    concl=f"|- ( {CC} -> ( ( X .x. Y ) e. I <-> X e. I ) )",
    steps=[
        ("cr", "crngring", "", "|- ( R e. CRing -> R e. Ring )"),
        ("a2", "anim1i", "cr", f"|- ( {RC} -> {RU} )"),
        ("a3", "anim1i", "a2", f"|- ( {CC} -> {CU} )"),
        ("t4", "lidlmclbu", "u b t e",
         f"|- ( {CU} -> ( ( Y .x. X ) e. I <-> X e. I ) )"),
        ("bu", "syl", "a3 t4"),
        ("c", "simpll", "", f"|- ( {CC} -> R e. CRing )"),
        ("x", "simprl", "", f"|- ( {CC} -> X e. B )"),
        ("y", "simprr", "", f"|- ( {CC} -> Y e. E )"),
        ("us", "unitss", "b e"),
        ("yb", "sselid", "us y"),
        ("cmi", "crngcom", "b t",
         "|- ( ( R e. CRing /\\ X e. B /\\ Y e. B ) -> "
         "( X .x. Y ) = ( Y .x. X ) )"),
        ("cm", "syl3anc", "c x yb cmi"),
        ("el", "eleq1d", "cm",
         f"|- ( {CC} -> ( ( X .x. Y ) e. I <-> ( Y .x. X ) e. I ) )"),
        ("qed", "bitrd", "el bu"),
    ],
)

CD = f"( {RU} /\\ ( X e. I /\\ X .|| Y ) )"
FD = f"( ( {CD} /\\ z e. B ) /\\ ( z .x. X ) = Y )"
lidldvdscl = dict(
    label="lidldvdscl", lean="Ideal.mem__of__dvd", module=DEFS,
    text="A left ideal contains every left multiple of its elements, "
    "stated with ~ df-dvdsr .  Compare ~ lidlmcl .",
    hyps=hyps("u b t d"),
    concl=f"|- ( {CD} -> Y e. I )",
    dvlines=["$d z B $.", "$d z I $.", "$d z R $.", "$d z U $.",
             "$d z X $.", "$d z Y $.", "$d z .x. $.", "$d z .|| $."],
    steps=[
        ("r", "simp-4l", "", f"|- ( {FD} -> R e. Ring )"),
        ("i", "simp-4r", "", f"|- ( {FD} -> I e. U )"),
        ("z", "simplr", "", f"|- ( {FD} -> z e. B )"),
        ("xx", "simpllr", "", f"|- ( {FD} -> ( X e. I /\\ X .|| Y ) )"),
        ("x", "simpld", "xx"),
        ("mci", "lidlmcl", "u b t",
         f"|- ( ( {RU} /\\ ( z e. B /\\ X e. I ) ) -> ( z .x. X ) e. I )"),
        ("mc", "syl22anc", "r i z x mci"),
        ("eq", "simpr", "", f"|- ( {FD} -> ( z .x. X ) = Y )"),
        ("in", "eqeltrrd", "eq mc"),
        ("ex", "ex", "in",
         f"|- ( ( {CD} /\\ z e. B ) -> ( ( z .x. X ) = Y -> Y e. I ) )"),
        ("rl", "rexlimdva", "ex",
         f"|- ( {CD} -> ( E. z e. B ( z .x. X ) = Y -> Y e. I ) )"),
        ("cx", "simprl", "", f"|- ( {CD} -> X e. I )"),
        ("ci", "simplr", "", f"|- ( {CD} -> I e. U )"),
        ("ssi", "lidlss", "b u", "|- ( I e. U -> I C_ B )"),
        ("ss", "syl", "ci ssi"),
        ("xb", "sseldd", "ss cx"),
        ("dv", "simprr", "", f"|- ( {CD} -> X .|| Y )"),
        ("d2i", "dvdsr2", "b d t",
         "|- ( X e. B -> ( X .|| Y <-> E. z e. B ( z .x. X ) = Y ) )"),
        ("d2", "syl", "xb d2i"),
        ("rx", "mpbid", "dv d2"),
        ("qed", "mpd", "rx rl"),
    ],
)

PX = (f"( {RU} /\\ ( X e. B /\\ M e. NN0 /\\ N e. ( ZZ>= ` M ) ) /\\ "
      "( M .^ X ) e. I )")
KX = "( ( N - M ) .^ X )"
lidlexpuz = dict(
    label="lidlexpuz", lean="Ideal.pow__mem__of__pow__mem", module=DEFS,
    text="If a power of an element is in a left ideal, so is every higher "
    "power.  Compare ~ lidlmcl .",
    hyps=hyps("u b g"),
    concl=f"|- ( {PX} -> ( N .^ X ) e. I )",
    steps=[
        eqid("me", MG),
        eqid("re", "( .r ` R )"),
        ("r", "simp1l", "", f"|- ( {PX} -> R e. Ring )"),
        ("i", "simp1r", "", f"|- ( {PX} -> I e. U )"),
        ("x", "simp21", "", f"|- ( {PX} -> X e. B )"),
        ("m", "simp22", "", f"|- ( {PX} -> M e. NN0 )"),
        ("n", "simp23", "", f"|- ( {PX} -> N e. ( ZZ>= ` M ) )"),
        ("mx", "simp3", "", f"|- ( {PX} -> ( M .^ X ) e. I )"),
        ("mndi", "ringmgp", "me", f"|- ( R e. Ring -> {MG} e. Mnd )"),
        ("mnd", "syl", "r mndi"),
        ("ki", "uznn0sub", "",
         "|- ( N e. ( ZZ>= ` M ) -> ( N - M ) e. NN0 )"),
        ("k", "syl", "n ki"),
        ("mb", "mgpbas", "me b", f"|- B = ( Base ` {MG} )"),
        ("mp", "mgpplusg", "me re", f"|- ( .r ` R ) = ( +g ` {MG} )"),
        ("diri", "mulgnn0dir", "mb g mp",
         f"|- ( ( {MG} e. Mnd /\\ ( ( N - M ) e. NN0 /\\ M e. NN0 /\\ "
         f"X e. B ) ) -> ( ( ( N - M ) + M ) .^ X ) = "
         f"( {KX} ( .r ` R ) ( M .^ X ) ) )"),
        ("dir", "syl13anc", "mnd k m x diri"),
        ("nci", "eluzelcn", "", "|- ( N e. ( ZZ>= ` M ) -> N e. CC )"),
        ("nc", "syl", "n nci"),
        ("mci", "nn0cn", "", "|- ( M e. NN0 -> M e. CC )"),
        ("mc", "syl", "m mci"),
        ("npi", "npcan", "",
         "|- ( ( N e. CC /\\ M e. CC ) -> ( ( N - M ) + M ) = N )"),
        ("np", "syl2anc", "nc mc npi"),
        ("np2", "oveq1d", "np",
         f"|- ( {PX} -> ( ( ( N - M ) + M ) .^ X ) = ( N .^ X ) )"),
        ("e", "eqtr3d", "dir np2"),
        ("kbi", "mulgnn0cl", "mb g",
         f"|- ( ( {MG} e. Mnd /\\ ( N - M ) e. NN0 /\\ X e. B ) -> "
         f"{KX} e. B )"),
        ("kb", "syl3anc", "mnd k x kbi"),
        ("lmi", "lidlmcl", "u b re",
         f"|- ( ( {RU} /\\ ( {KX} e. B /\\ ( M .^ X ) e. I ) ) -> "
         f"( {KX} ( .r ` R ) ( M .^ X ) ) e. I )"),
        ("lm", "syl22anc", "r i kb mx lmi"),
        ("qed", "eqeltrrd", "e lm"),
    ],
)

CE = f"( {RU} /\\ ( X e. I /\\ N e. NN ) )"
lidlexpcl = dict(
    label="lidlexpcl", lean="Ideal.pow__mem__of__mem", module=DEFS,
    text="A left ideal is closed under positive powers.  Compare "
    "~ lidlexpuz .",
    hyps=hyps("u g"),
    concl=f"|- ( {CE} -> ( N .^ X ) e. I )",
    steps=[
        eqid("be", BR),
        eqid("me", MG),
        ("ru", "simpl", "", f"|- ( {CE} -> {RU} )"),
        ("ci", "simplr", "", f"|- ( {CE} -> I e. U )"),
        ("ssi", "lidlss", "be u", f"|- ( I e. U -> I C_ {BR} )"),
        ("ss", "syl", "ci ssi"),
        ("xi", "simprl", "", f"|- ( {CE} -> X e. I )"),
        ("xb", "sseldd", "ss xi"),
        ("o", "1nn0", "", "|- 1 e. NN0"),
        ("o2", "a1i", "o", f"|- ( {CE} -> 1 e. NN0 )"),
        ("nn", "simprr", "", f"|- ( {CE} -> N e. NN )"),
        ("nui", "elnnuz", "", "|- ( N e. NN <-> N e. ( ZZ>= ` 1 ) )"),
        ("nu", "sylib", "nn nui"),
        ("x3", "3jca", "xb o2 nu",
         f"|- ( {CE} -> ( X e. {BR} /\\ 1 e. NN0 /\\ "
         "N e. ( ZZ>= ` 1 ) ) )"),
        ("mbe", "mgpbas", "me be", f"|- {BR} = ( Base ` {MG} )"),
        ("m1i", "mulg1", "mbe g", f"|- ( X e. {BR} -> ( 1 .^ X ) = X )"),
        ("m1", "syl", "xb m1i"),
        ("m1x", "eqeltrd", "m1 xi"),
        ("pi", "lidlexpuz", "u be g",
         f"|- ( ( {RU} /\\ ( X e. {BR} /\\ 1 e. NN0 /\\ "
         "N e. ( ZZ>= ` 1 ) ) /\\ ( 1 .^ X ) e. I ) -> ( N .^ X ) e. I )"),
        ("qed", "syl3anc", "ru x3 m1x pi"),
    ],
)

CL = f"( {RU} /\\ ( X e. I /\\ Y e. B /\\ ( Y .x. X ) = .1. ) )"
lidllinvel = dict(
    label="lidllinvel", lean="Ideal.eq__top__of__unit__mem", module=LATT,
    text="A left ideal containing an element with a left inverse is the "
    "whole ring.  Compare ~ lidl1el .",
    hyps=hyps("u b t o"),
    concl=f"|- ( {CL} -> I = B )",
    steps=[
        ("r", "simpll", "", f"|- ( {CL} -> R e. Ring )"),
        ("i", "simplr", "", f"|- ( {CL} -> I e. U )"),
        ("x", "simpr1", "", f"|- ( {CL} -> X e. I )"),
        ("y", "simpr2", "", f"|- ( {CL} -> Y e. B )"),
        ("eq", "simpr3", "", f"|- ( {CL} -> ( Y .x. X ) = .1. )"),
        ("mci", "lidlmcl", "u b t",
         f"|- ( ( {RU} /\\ ( Y e. B /\\ X e. I ) ) -> ( Y .x. X ) e. I )"),
        ("mc", "syl22anc", "r i y x mci"),
        ("one", "eqeltrrd", "eq mc"),
        ("ru", "simpl", "", f"|- ( {CL} -> {RU} )"),
        ("lei", "lidl1el", "u b o",
         f"|- ( {RU} -> ( .1. e. I <-> I = B ) )"),
        ("le", "syl", "ru lei"),
        ("qed", "mpbid", "one le"),
    ],
)

C2 = f"( {RU} /\\ ( X e. I /\\ Y e. B ) )"
OP = "( oppR ` R )"
LO = f"( LIdeal ` {OP} )"
MO = f"( .r ` {OP} )"
twoidlmcl = dict(
    label="2idlmcl", lean="Ideal.mul__mem__right", module=DEFS,
    text="A two-sided ideal is closed under multiplication on the right.  "
    "Compare ~ lidlmcl .",
    hyps=hyps("u2 b t"),
    concl=f"|- ( {C2} -> ( X .x. Y ) e. I )",
    steps=[
        eqid("oe", OP),
        eqid("ue", LO),
        eqid("om", MO),
        ("r", "simpll", "", f"|- ( {C2} -> R e. Ring )"),
        ("iu", "simplr", "", f"|- ( {C2} -> I e. U )"),
        ("i2", "eleqtrdi", "iu u2", f"|- ( {C2} -> I e. ( 2Ideal ` R ) )"),
        ("ij", "2idlridld", "i2 oe", f"|- ( {C2} -> I e. {LO} )"),
        ("ori", "opprring", "oe", f"|- ( R e. Ring -> {OP} e. Ring )"),
        ("or", "syl", "r ori"),
        ("x", "simprl", "", f"|- ( {C2} -> X e. I )"),
        ("y", "simprr", "", f"|- ( {C2} -> Y e. B )"),
        ("ob", "opprbas", "oe b", f"|- B = ( Base ` {OP} )"),
        ("mci", "lidlmcl", "ue ob om",
         f"|- ( ( ( {OP} e. Ring /\\ I e. {LO} ) /\\ ( Y e. B /\\ "
         f"X e. I ) ) -> ( Y {MO} X ) e. I )"),
        ("mc", "syl22anc", "or ij y x mci"),
        ("omi", "opprmul", "b t oe om",
         f"|- ( Y {MO} X ) = ( X .x. Y )"),
        ("qed", "eqeltrrid", "omi mc"),
    ],
)

CS = "( R e. Ring /\\ I e. U /\\ G C_ B )"
rspssb = dict(
    label="rspssb", lean="Ideal.span__le", module=SPAN,
    text="The span of a set is contained in a left ideal iff the set is.  "
    "Compare ~ rspssp and ~ lspssb .",
    hyps=hyps("k b u"),
    concl=f"|- ( {CS} -> ( ( K ` G ) C_ I <-> G C_ I ) )",
    steps=[
        ("idi", "rspssid", "k b",
         "|- ( ( R e. Ring /\\ G C_ B ) -> G C_ ( K ` G ) )"),
        ("id", "3adant2", "idi", f"|- ( {CS} -> G C_ ( K ` G ) )"),
        ("s2", "sstr2", "",
         "|- ( G C_ ( K ` G ) -> ( ( K ` G ) C_ I -> G C_ I ) )"),
        ("d1", "syl", "id s2"),
        ("spi", "rspssp", "k u",
         "|- ( ( R e. Ring /\\ I e. U /\\ G C_ I ) -> ( K ` G ) C_ I )"),
        ("sp", "3expia", "spi",
         f"|- ( {RU} -> ( G C_ I -> ( K ` G ) C_ I ) )"),
        ("d2", "3adant3", "sp",
         f"|- ( {CS} -> ( G C_ I -> ( K ` G ) C_ I ) )"),
        ("qed", "impbid", "d1 d2"),
    ],
)

CM = "( R e. Ring /\\ H C_ B /\\ G C_ H )"
rspss = dict(
    label="rspss", lean="Ideal.span__mono", module=SPAN,
    text="The span of a subset is contained in the span of the set.  "
    "Compare ~ lspss .",
    hyps=hyps("k b"),
    concl=f"|- ( {CM} -> ( K ` G ) C_ ( K ` H ) )",
    steps=[
        eqid("ue", LI),
        ("r", "simp1", "", f"|- ( {CM} -> R e. Ring )"),
        ("h", "simp2", "", f"|- ( {CM} -> H C_ B )"),
        ("g", "simp3", "", f"|- ( {CM} -> G C_ H )"),
        ("cli", "rspcl", "k b ue",
         f"|- ( ( R e. Ring /\\ H C_ B ) -> ( K ` H ) e. {LI} )"),
        ("cl", "syl2anc", "r h cli"),
        ("gb", "sstrd", "g h"),
        ("hki", "rspssid", "k b",
         "|- ( ( R e. Ring /\\ H C_ B ) -> H C_ ( K ` H ) )"),
        ("hk", "syl2anc", "r h hki"),
        ("gk", "sstrd", "g hk"),
        ("sbi", "rspssb", "k b ue",
         f"|- ( ( R e. Ring /\\ ( K ` H ) e. {LI} /\\ G C_ B ) -> "
         "( ( K ` G ) C_ ( K ` H ) <-> G C_ ( K ` H ) ) )"),
        ("sb", "syl3anc", "r cl gb sbi"),
        ("qed", "mpbird", "gk sb"),
    ],
)

rspsnss = dict(
    label="rspsnss", lean="Ideal.span__singleton__le__iff__mem", module=SPAN,
    text="The span of a singleton is contained in a left ideal iff the "
    "element is in the ideal.  Compare ~ rspssb .",
    hyps=hyps("k b u"),
    concl=f"|- ( {C3} -> ( ( K ` {{ X }} ) C_ I <-> X e. I ) )",
    steps=[
        ("r", "simp1", "", f"|- ( {C3} -> R e. Ring )"),
        ("i", "simp2", "", f"|- ( {C3} -> I e. U )"),
        ("x", "simp3", "", f"|- ( {C3} -> X e. B )"),
        ("sx", "snssd", "x", f"|- ( {C3} -> {{ X }} C_ B )"),
        ("sbi", "rspssb", "k b u",
         "|- ( ( R e. Ring /\\ I e. U /\\ { X } C_ B ) -> "
         "( ( K ` { X } ) C_ I <-> { X } C_ I ) )"),
        ("sb", "syl3anc", "r i sx sbi"),
        ("sni", "snssg", "", "|- ( X e. B -> ( X e. I <-> { X } C_ I ) )"),
        ("sn", "syl", "x sni"),
        ("qed", "bitr4d", "sb sn"),
    ],
)

rspeq0b = dict(
    label="rspeq0b", lean="Ideal.span__eq__bot", module=SPAN,
    text="The span of a set is the zero ideal iff the set contains no "
    "element other than zero.  Compare ~ lspeq0b .",
    hyps=hyps("k b z"),
    concl="|- ( ( R e. Ring /\\ G C_ B ) -> "
    "( ( K ` G ) = { .0. } <-> G C_ { .0. } ) )",
    steps=RLMB + RLMK + RLMZ + [
        ("lb", "lspeq0b", "v zz kk",
         f"|- ( ( {LM} e. LMod /\\ G C_ B ) -> "
         "( ( K ` G ) = { .0. } <-> G C_ { .0. } ) )"),
        RLMOD,
        ("qed", "sylan", "lm lb"),
    ],
)

CX = "( R e. Ring /\\ X e. B )"
rspsneq0b = dict(
    label="rspsneq0b", lean="Ideal.span__singleton__eq__bot", module=SPAN,
    text="The span of a singleton is the zero ideal iff the element is "
    "zero.  Compare ~ rspeq0b .",
    hyps=hyps("k b z"),
    concl="|- ( ( R e. Ring /\\ X e. B ) -> "
    "( ( K ` { X } ) = { .0. } <-> X = .0. ) )",
    steps=[
        ("r", "simpl", "", f"|- ( {CX} -> R e. Ring )"),
        ("x", "simpr", "", f"|- ( {CX} -> X e. B )"),
        ("sx", "snssd", "x", f"|- ( {CX} -> {{ X }} C_ B )"),
        ("e0i", "rspeq0b", "k b z",
         "|- ( ( R e. Ring /\\ { X } C_ B ) -> "
         "( ( K ` { X } ) = { .0. } <-> { X } C_ { .0. } ) )"),
        ("e0", "syl2anc", "r sx e0i"),
        ("sni", "snssg", "",
         "|- ( X e. B -> ( X e. { .0. } <-> { X } C_ { .0. } ) )"),
        ("sn", "syl", "x sni"),
        ("eli", "elsng", "", "|- ( X e. B -> ( X e. { .0. } <-> X = .0. ) )"),
        ("el", "syl", "x eli"),
        ("b1", "bitr4d", "e0 sn"),
        ("qed", "bitrd", "b1 el"),
    ],
)

rspempty = dict(
    label="rspempty", lean="Ideal.span__empty", module=SPAN,
    text="The span of the empty set is the zero ideal.  Compare ~ lsp0 .",
    hyps=hyps("k z"),
    concl="|- ( R e. Ring -> ( K ` (/) ) = { .0. } )",
    steps=RLMK + RLMZ + [
        ("l0", "lsp0", "zz kk",
         f"|- ( {LM} e. LMod -> ( K ` (/) ) = {{ .0. }} )"),
        RLMOD,
        ("qed", "syl", "lm l0"),
    ],
)

rspbas = dict(
    label="rspbas", lean="Ideal.span__univ", module=SPAN,
    text="The span of the base set is the whole ring.  Compare ~ rsp1 .",
    hyps=hyps("k b"),
    concl="|- ( R e. Ring -> ( K ` B ) = B )",
    steps=[
        eqid("ue", LI),
        ("bb", "ssid", "", "|- B C_ B"),
        ("cli", "rspcl", "k b ue",
         f"|- ( ( R e. Ring /\\ B C_ B ) -> ( K ` B ) e. {LI} )"),
        ("cl", "mpan2", "bb cli"),
        ("ssi", "lidlss", "b ue",
         f"|- ( ( K ` B ) e. {LI} -> ( K ` B ) C_ B )"),
        ("s1", "syl", "cl ssi"),
        ("idi", "rspssid", "k b",
         "|- ( ( R e. Ring /\\ B C_ B ) -> B C_ ( K ` B ) )"),
        ("s2", "mpan2", "bb idi"),
        ("qed", "eqssd", "s1 s2"),
    ],
)

CN = "( R e. Ring /\\ Y e. E /\\ X e. B )"
rspsnmulu = dict(
    label="rspsnmulu", lean="Ideal.span__singleton__mul__left__unit",
    module=SPAN,
    text="Multiplying the generator on the left by a unit does not change "
    "the span of a singleton.  Compare ~ lspsnvsu .",
    hyps=hyps("k b t e"),
    concl=f"|- ( {CN} -> ( K ` {{ ( Y .x. X ) }} ) = ( K ` {{ X }} ) )",
    steps=RLMB + RLMK + [
        eqid("fe", SC),
        eqid("ke", f"( Base ` {SC} )"),
        eqid("ee", f"( Unit ` {SC} )"),
        ("rvs", "rlmvsca", "", f"|- ( .r ` R ) = ( .s ` {LM} )"),
        ("tt", "eqtri", "t rvs"),
        ("lsi", "lspsnvsu", "fe ke v tt kk ee",
         f"|- ( ( {LM} e. LMod /\\ Y e. ( Unit ` {SC} ) /\\ X e. B ) -> "
         "( K ` { ( Y .x. X ) } ) = ( K ` { X } ) )"),
        ("r", "simp1", "", f"|- ( {CN} -> R e. Ring )"),
        ("y", "simp2", "", f"|- ( {CN} -> Y e. E )"),
        ("x", "simp3", "", f"|- ( {CN} -> X e. B )"),
        RLMOD,
        ("lmr", "syl", "r lm"),
        ("sci", "rlmsca", "", f"|- ( R e. Ring -> R = {SC} )"),
        ("sc", "syl", "r sci"),
        ("fu", "fveq2d", "sc",
         f"|- ( {CN} -> ( Unit ` R ) = ( Unit ` {SC} ) )"),
        ("y2", "eleqtrdi", "y e", f"|- ( {CN} -> Y e. ( Unit ` R ) )"),
        ("y3", "eleqtrd", "y2 fu"),
        ("qed", "syl3anc", "lmr y3 x lsi"),
    ],
)

CN2 = "( R e. CRing /\\ Y e. E /\\ X e. B )"
rspsnmulu2 = dict(
    label="rspsnmulu2", lean="Ideal.span__singleton__mul__right__unit",
    module=SPAN,
    text="In a commutative ring, multiplying the generator by a unit does "
    "not change the span of a singleton.  Compare ~ rspsnmulu .",
    hyps=hyps("k b t e"),
    concl=f"|- ( {CN2} -> ( K ` {{ ( X .x. Y ) }} ) = ( K ` {{ X }} ) )",
    steps=[
        ("c", "simp1", "", f"|- ( {CN2} -> R e. CRing )"),
        ("y", "simp2", "", f"|- ( {CN2} -> Y e. E )"),
        ("x", "simp3", "", f"|- ( {CN2} -> X e. B )"),
        ("us", "unitss", "b e"),
        ("yb", "sselid", "us y"),
        ("cmi", "crngcom", "b t",
         "|- ( ( R e. CRing /\\ X e. B /\\ Y e. B ) -> "
         "( X .x. Y ) = ( Y .x. X ) )"),
        ("cm", "syl3anc", "c x yb cmi"),
        ("s", "sneqd", "cm",
         f"|- ( {CN2} -> {{ ( X .x. Y ) }} = {{ ( Y .x. X ) }} )"),
        ("f", "fveq2d", "s",
         f"|- ( {CN2} -> ( K ` {{ ( X .x. Y ) }} ) = "
         "( K ` { ( Y .x. X ) } ) )"),
        ("cr", "crngring", "", "|- ( R e. CRing -> R e. Ring )"),
        ("a", "3anim1i", "cr", f"|- ( {CN2} -> {CN} )"),
        ("ui", "rspsnmulu", "k b t e",
         f"|- ( {CN} -> ( K ` {{ ( Y .x. X ) }} ) = ( K ` {{ X }} ) )"),
        ("u", "syl", "a ui"),
        ("qed", "eqtrd", "f u"),
    ],
)

rspsnneg = dict(
    label="rspsnneg", lean="Ideal.span__singleton__neg", module=SPAN,
    text="The span of a singleton does not change when the generator is "
    "negated.  Compare ~ lspsnneg .",
    hyps=hyps("k b n"),
    concl=f"|- ( {CX} -> ( K ` {{ ( N ` X ) }} ) = ( K ` {{ X }} ) )",
    steps=RLMB + RLMK + [
        ("rvn", "rlmvneg", "",
         f"|- ( invg ` R ) = ( invg ` {LM} )"),
        ("nn", "eqtri", "n rvn"),
        ("lsi", "lspsnneg", "v nn kk",
         f"|- ( ( {LM} e. LMod /\\ X e. B ) -> "
         "( K ` { ( N ` X ) } ) = ( K ` { X } ) )"),
        RLMOD,
        ("qed", "sylan", "lm lsi"),
    ],
)

CP = "( R e. Ring /\\ X e. B /\\ Y e. B )"
KP = "( K ` { X , Y } )"
KS = "( K ` { X } )"
rspprdvds1 = dict(
    label="rspprdvds1", lean="Ideal.span__pair__eq__span__left__iff__dvd",
    module=SPAN,
    text="The span of a pair equals the span of its first element iff the "
    "second element is a left multiple of the first.  Compare "
    "~ rspsn .",
    hyps=hyps("k b d"),
    concl=f"|- ( {CP} -> ( {KP} = {KS} <-> X .|| Y ) )",
    dvlines=["$d x B $.", "$d x K $.", "$d x R $.", "$d x X $.",
             "$d x Y $.", "$d x .|| $."],
    steps=[
        eqid("ue", LI),
        ("r", "simp1", "", f"|- ( {CP} -> R e. Ring )"),
        ("x", "simp2", "", f"|- ( {CP} -> X e. B )"),
        ("y", "simp3", "", f"|- ( {CP} -> Y e. B )"),
        ("pb", "prssd", "x y", f"|- ( {CP} -> {{ X , Y }} C_ B )"),
        ("sxb", "snssd", "x", f"|- ( {CP} -> {{ X }} C_ B )"),
        ("sp", "snsspr1", "", "|- { X } C_ { X , Y }"),
        ("sp2", "a1i", "sp", f"|- ( {CP} -> {{ X }} C_ {{ X , Y }} )"),
        ("msi", "rspss", "k b",
         "|- ( ( R e. Ring /\\ { X , Y } C_ B /\\ { X } C_ { X , Y } ) -> "
         f"{KS} C_ {KP} )"),
        ("ms", "syl3anc", "r pb sp2 msi"),
        ("ib", "biantrud", "ms",
         f"|- ( {CP} -> ( {KP} C_ {KS} <-> "
         f"( {KP} C_ {KS} /\\ {KS} C_ {KP} ) ) )"),
        ("eqs", "eqss", "",
         f"|- ( {KP} = {KS} <-> ( {KP} C_ {KS} /\\ {KS} C_ {KP} ) )"),
        ("b1", "bitr4id", "eqs ib"),
        ("cli", "rspcl", "k b ue",
         f"|- ( ( R e. Ring /\\ {{ X }} C_ B ) -> {KS} e. {LI} )"),
        ("cl", "syl2anc", "r sxb cli"),
        ("sbi", "rspssb", "k b ue",
         f"|- ( ( R e. Ring /\\ {KS} e. {LI} /\\ {{ X , Y }} C_ B ) -> "
         f"( {KP} C_ {KS} <-> {{ X , Y }} C_ {KS} ) )"),
        ("sb", "syl3anc", "r cl pb sbi"),
        ("pri", "prssg", "",
         f"|- ( ( X e. B /\\ Y e. B ) -> ( ( X e. {KS} /\\ Y e. {KS} ) "
         f"<-> {{ X , Y }} C_ {KS} ) )"),
        ("pr", "syl2anc", "x y pri"),
        ("xki", "rspsnid", "b k",
         f"|- ( ( R e. Ring /\\ X e. B ) -> X e. {KS} )"),
        ("xk", "syl2anc", "r x xki"),
        ("ba", "biantrurd", "xk",
         f"|- ( {CP} -> ( Y e. {KS} <-> ( X e. {KS} /\\ Y e. {KS} ) ) )"),
        ("sni", "rspsn", "b k d",
         f"|- ( ( R e. Ring /\\ X e. B ) -> {KS} = {{ x | X .|| x }} )"),
        ("sn", "syl2anc", "r x sni"),
        ("el", "eleq2d", "sn",
         f"|- ( {CP} -> ( Y e. {KS} <-> Y e. {{ x | X .|| x }} ) )"),
        ("bq", "breq2", "", "|- ( x = Y -> ( X .|| x <-> X .|| Y ) )"),
        ("abi", "elabg", "bq",
         "|- ( Y e. B -> ( Y e. { x | X .|| x } <-> X .|| Y ) )"),
        ("ab", "syl", "y abi"),
        ("c1", "bitrd", "b1 sb"),
        ("c2", "bitr4d", "c1 pr"),
        ("c3", "bitr4d", "c2 ba"),
        ("c4", "bitrd", "c3 el"),
        ("qed", "bitrd", "c4 ab"),
    ],
)

CQ = "( R e. Ring /\\ Y e. B /\\ X e. B )"
rspprdvds2 = dict(
    label="rspprdvds2", lean="Ideal.span__pair__eq__span__right__iff__dvd",
    module=SPAN,
    text="The span of a pair equals the span of its second element iff the "
    "first element is a left multiple of the second.  Compare "
    "~ rspprdvds1 .",
    hyps=hyps("k b d"),
    concl=f"|- ( {CP} -> ( {KP} = ( K ` {{ Y }} ) <-> Y .|| X ) )",
    steps=[
        ("pc", "prcom", "", "|- { X , Y } = { Y , X }"),
        ("f", "fveq2i", "pc", f"|- {KP} = ( K ` {{ Y , X }} )"),
        ("e", "eqeq1i", "f",
         f"|- ( {KP} = ( K ` {{ Y }} ) <-> "
         "( K ` { Y , X } ) = ( K ` { Y } ) )"),
        ("p1", "rspprdvds1", "k b d",
         f"|- ( {CQ} -> ( ( K ` {{ Y , X }} ) = ( K ` {{ Y }} ) <-> "
         "Y .|| X ) )"),
        ("p2", "3com23", "p1"),
        ("qed", "bitrid", "e p2"),
    ],
)

ALL = [
    lidlnegclb, lidladdclbr, lidladdclbl, lidlmclbu, lidlmclbu2, lidldvdscl,
    lidlexpuz, lidlexpcl, lidllinvel, twoidlmcl, rspssb, rspss, rspsnss,
    rspeq0b, rspsneq0b, rspempty, rspbas, rspsnmulu, rspsnmulu2, rspsnneg,
    rspprdvds1, rspprdvds2,
]
