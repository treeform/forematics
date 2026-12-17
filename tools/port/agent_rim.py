"""Ring isomorphisms reflect zero, one and units, kernels of ring
homomorphisms, and injectivity of homomorphisms out of division rings, from
Mathlib's Algebra.Ring.Equiv and RingTheory.Ideal.Maps."""
AUTHOR = "opus"
EQUIV = "Mathlib.Algebra.Ring.Equiv"
MAPS = "Mathlib.RingTheory.Ideal.Maps"
UEQUIV = "Mathlib.Algebra.Group.Units.Equiv"
RI = "F e. ( R RingIso S )"
RH = "F e. ( R RingHom S )"
CS = "( Base ` S )"
UR = "( Unit ` R )"
US = "( Unit ` S )"
P = f"( {RI} /\\ X e. B )"
Q = f"( {RH} /\\ S e. NzRing )"
KER = "( `' F \" { Z } )"
HB = ("b", "|- B = ( Base ` R )")
H0 = ("0", "|- .0. = ( 0g ` R )")
HZ = ("z", "|- Z = ( 0g ` S )")
H1 = ("1", "|- .1. = ( 1r ` R )")
HN = ("n", "|- N = ( 1r ` S )")


def eqid(name, cls):
    """Returns a step proving that a class equals itself."""
    return (name, "eqid", "", f"|- {cls} = {cls}")


def isof1(p):
    """Returns steps ending in {p}f1: P -> F : B -1-1-> ( Base ` S )."""
    return [
        eqid(p + "c", CS),
        (p + "fo", "rimf1o", f"b {p}c",
         f"|- ( {RI} -> F : B -1-1-onto-> {CS} )"),
        (p + "o1", "f1of1", "",
         f"|- ( F : B -1-1-onto-> {CS} -> F : B -1-1-> {CS} )"),
        (p + "f10", "syl", f"{p}fo {p}o1"),
        (p + "f1", "adantr", f"{p}f10", f"|- ( {P} -> F : B -1-1-> {CS} )"),
    ]


rimeq0 = dict(
    label="rimeq0", lean="RingEquiv.map__eq__zero__iff", module=EQUIV,
    text="A ring isomorphism maps an element to zero exactly when the "
    "element is zero.  Compare ~ f1ghm0to0 .",
    hyps=[HB, H0, HZ],
    concl=f"|- ( {P} -> ( ( F ` X ) = Z <-> X = .0. ) )",
    steps=isof1("i") + [
        ("rh", "rimrhm", "", f"|- ( {RI} -> {RH} )"),
        ("gh0", "rhmghm", "", f"|- ( {RH} -> F e. ( R GrpHom S ) )"),
        ("gh1", "syl", "rh gh0"),
        ("gh", "adantr", "gh1", f"|- ( {P} -> F e. ( R GrpHom S ) )"),
        ("x", "simpr", "", f"|- ( {P} -> X e. B )"),
        ("m", "f1ghm0to0", "b ic 0 z",
         f"|- ( ( F e. ( R GrpHom S ) /\\ F : B -1-1-> {CS} /\\ X e. B ) "
         "-> ( ( F ` X ) = Z <-> X = .0. ) )"),
        ("qed", "syl3anc", "gh if1 x m"),
    ],
)

rimne0 = dict(
    label="rimne0", lean="RingEquiv.map__ne__zero__iff", module=EQUIV,
    text="A ring isomorphism maps an element to a nonzero element exactly "
    "when the element is nonzero.  Compare ~ rimeq0 .",
    hyps=[HB, H0, HZ],
    concl=f"|- ( {P} -> ( ( F ` X ) =/= Z <-> X =/= .0. ) )",
    steps=[
        ("a", "rimeq0", "b 0 z",
         f"|- ( {P} -> ( ( F ` X ) = Z <-> X = .0. ) )"),
        ("qed", "necon3bid", "a"),
    ],
)

rimeq1 = dict(
    label="rimeq1", lean="RingEquiv.map__eq__one__iff", module=EQUIV,
    text="A ring isomorphism maps an element to the unity exactly when the "
    "element is the unity.  Compare ~ rimeq0 .",
    hyps=[HB, H1, HN],
    concl=f"|- ( {P} -> ( ( F ` X ) = N <-> X = .1. ) )",
    steps=isof1("i") + [
        ("rh0", "rimrhm", "", f"|- ( {RI} -> {RH} )"),
        ("rh", "adantr", "rh0", f"|- ( {P} -> {RH} )"),
        ("r0", "rhmrcl1", "", f"|- ( {RH} -> R e. Ring )"),
        ("r", "syl", "rh r0"),
        ("o0", "ringidcl", "b 1", "|- ( R e. Ring -> .1. e. B )"),
        ("o", "syl", "r o0"),
        ("x", "simpr", "", f"|- ( {P} -> X e. B )"),
        ("xo", "jca", "x o", f"|- ( {P} -> ( X e. B /\\ .1. e. B ) )"),
        ("fv0", "f1fveq", "",
         f"|- ( ( F : B -1-1-> {CS} /\\ ( X e. B /\\ .1. e. B ) ) -> "
         "( ( F ` X ) = ( F ` .1. ) <-> X = .1. ) )"),
        ("fv", "syl2anc", "if1 xo fv0"),
        ("f10", "rhm1", "1 n", f"|- ( {RH} -> ( F ` .1. ) = N )"),
        ("f1", "syl", "rh f10"),
        ("e", "eqeq2d", "f1",
         f"|- ( {P} -> ( ( F ` X ) = ( F ` .1. ) <-> ( F ` X ) = N ) )"),
        ("qed", "bitr3d", "e fv"),
    ],
)

rimne1 = dict(
    label="rimne1", lean="RingEquiv.map__ne__one__iff", module=EQUIV,
    text="A ring isomorphism maps an element to a value other than the "
    "unity exactly when the element is not the unity.  Compare ~ rimeq1 .",
    hyps=[HB, H1, HN],
    concl=f"|- ( {P} -> ( ( F ` X ) =/= N <-> X =/= .1. ) )",
    steps=[
        ("a", "rimeq1", "b 1 n",
         f"|- ( {P} -> ( ( F ` X ) = N <-> X = .1. ) )"),
        ("qed", "necon3bid", "a"),
    ],
)

C2 = f"( {P} /\\ ( F ` X ) e. {US} )"
rimunit = dict(
    label="rimunit", lean="MulEquiv.isUnit__map", module=UEQUIV,
    text="A ring isomorphism maps an element to a unit exactly when the "
    "element is a unit.  Compare ~ elrhmunit .",
    hyps=[HB],
    concl=f"|- ( {P} -> ( ( F ` X ) e. {US} <-> X e. {UR} ) )",
    steps=[
        ("fi", "simpl", "", f"|- ( {P} -> {RI} )"),
        ("rh0", "rimrhm", "", f"|- ( {RI} -> {RH} )"),
        ("rh", "syl", "fi rh0"),
        ("cv0", "rimcnv", "", f"|- ( {RI} -> `' F e. ( S RingIso R ) )"),
        ("cv1", "rimrhm", "",
         "|- ( `' F e. ( S RingIso R ) -> `' F e. ( S RingHom R ) )"),
        ("cv2", "syl", "fi cv0"),
        ("cv", "syl", "cv2 cv1"),
        ("u0", "elrhmunit", "",
         f"|- ( ( `' F e. ( S RingHom R ) /\\ ( F ` X ) e. {US} ) -> "
         f"( `' F ` ( F ` X ) ) e. {UR} )"),
        ("u1", "sylan", "cv u0",
         f"|- ( {C2} -> ( `' F ` ( F ` X ) ) e. {UR} )"),
        eqid("bc", CS),
        ("fo0", "rimf1o", "b bc", f"|- ( {RI} -> F : B -1-1-onto-> {CS} )"),
        ("fo", "syl", "fi fo0"),
        ("x", "simpr", "", f"|- ( {P} -> X e. B )"),
        ("iv0", "f1ocnvfv1", "",
         f"|- ( ( F : B -1-1-onto-> {CS} /\\ X e. B ) -> "
         "( `' F ` ( F ` X ) ) = X )"),
        ("iv1", "syl2anc", "fo x iv0"),
        ("iv", "adantr", "iv1",
         f"|- ( {C2} -> ( `' F ` ( F ` X ) ) = X )"),
        ("ue", "eleq1d", "iv",
         f"|- ( {C2} -> ( ( `' F ` ( F ` X ) ) e. {UR} <-> X e. {UR} ) )"),
        ("u2", "mpbid", "u1 ue"),
        ("fwd", "ex", "u2"),
        ("w0", "elrhmunit", "",
         f"|- ( ( {RH} /\\ X e. {UR} ) -> ( F ` X ) e. {US} )"),
        ("w1", "sylan", "rh w0",
         f"|- ( ( {P} /\\ X e. {UR} ) -> ( F ` X ) e. {US} )"),
        ("bwd", "ex", "w1"),
        ("qed", "impbid", "fwd bwd"),
    ],
)

rimker = dict(
    label="rimker", lean="RingHom.ker__coe__equiv", module=MAPS,
    text="The kernel of a ring isomorphism is trivial.  Compare "
    "~ rhmkerinj .",
    hyps=[HB, H0, HZ],
    concl=f"|- ( {RI} -> {KER} = {{ .0. }} )",
    steps=[
        eqid("c", CS),
        ("fo", "rimf1o", "b c", f"|- ( {RI} -> F : B -1-1-onto-> {CS} )"),
        ("o1", "f1of1", "",
         f"|- ( F : B -1-1-onto-> {CS} -> F : B -1-1-> {CS} )"),
        ("f1", "syl", "fo o1"),
        ("rh0", "rimrhm", "", f"|- ( {RI} -> {RH} )"),
        ("k0", "rhmkerinj", "b c 0 z",
         f"|- ( {RH} -> ( F : B -1-1-> {CS} <-> {KER} = {{ .0. }} ) )"),
        ("k", "syl", "rh0 k0"),
        ("qed", "mpbid", "f1 k"),
    ],
)

rhmker1 = dict(
    label="rhmker1", lean="RingHom.one__notMem__ker", module=MAPS,
    text="The unity is not in the kernel of a ring homomorphism into a "
    "nonzero ring.  Compare ~ rhm1ne0 .",
    hyps=[H1, HZ],
    concl=f"|- ( {Q} -> -. .1. e. {KER} )",
    steps=[
        ("ne", "rhm1ne0", "1 z", f"|- ( {Q} -> ( F ` .1. ) =/= Z )"),
        eqid("bb", "( Base ` R )"),
        eqid("cc", CS),
        ("f0", "rhmf", "bb cc",
         f"|- ( {RH} -> F : ( Base ` R ) --> {CS} )"),
        ("ff", "ffun", "", f"|- ( F : ( Base ` R ) --> {CS} -> Fun F )"),
        ("fn0", "syl", "f0 ff"),
        ("fn", "adantr", "fn0", f"|- ( {Q} -> Fun F )"),
        ("v0", "fvimacnvi", "",
         f"|- ( ( Fun F /\\ .1. e. {KER} ) -> ( F ` .1. ) e. {{ Z }} )"),
        ("v1", "elsni", "", "|- ( ( F ` .1. ) e. { Z } -> ( F ` .1. ) = Z )"),
        ("v2", "syl", "v0 v1"),
        ("v3", "sylan", "fn v2",
         f"|- ( ( {Q} /\\ .1. e. {KER} ) -> ( F ` .1. ) = Z )"),
        ("v4", "ex", "v3"),
        ("v5", "necon3ad", "v4",
         f"|- ( {Q} -> ( ( F ` .1. ) =/= Z -> -. .1. e. {KER} ) )"),
        ("qed", "mpd", "ne v5"),
    ],
)

rhmkerne = dict(
    label="rhmkerne", lean="RingHom.ker__ne__top", module=MAPS,
    text="The kernel of a ring homomorphism into a nonzero ring is not the "
    "whole ring.  Compare ~ rhmker1 .",
    hyps=[HB, HZ],
    concl=f"|- ( {Q} -> {KER} =/= B )",
    steps=[
        eqid("e1", "( 1r ` R )"),
        ("r0", "rhmrcl1", "", f"|- ( {RH} -> R e. Ring )"),
        ("r", "adantr", "r0", f"|- ( {Q} -> R e. Ring )"),
        ("o0", "ringidcl", "b e1", "|- ( R e. Ring -> ( 1r ` R ) e. B )"),
        ("o", "syl", "r o0"),
        ("k", "rhmker1", "e1 z",
         f"|- ( {Q} -> -. ( 1r ` R ) e. {KER} )"),
        ("n0", "nelne1", "",
         f"|- ( ( ( 1r ` R ) e. B /\\ -. ( 1r ` R ) e. {KER} ) -> "
         f"B =/= {KER} )"),
        ("n", "syl2anc", "o k n0"),
        ("qed", "necomd", "n"),
    ],
)

PX = "( ph /\\ x e. B )"
drnghmf1 = dict(
    label="drnghmf1", lean=None, module="Mathlib.Algebra.Field.Basic",
    text="A ring homomorphism from a division ring to a nonzero ring is "
    "injective.  This is \"RingHom.injective\" as used in Lean's Mathlib, "
    "for division rings.  Compare ~ drnghmeq0 .",
    hyps=[HB, ("c", "|- C = ( Base ` S )"), H0, HZ,
          ("f", f"|- ( ph -> {RH} )"),
          ("r", "|- ( ph -> R e. DivRing )"),
          ("s", "|- ( ph -> S e. NzRing )")],
    concl="|- ( ph -> F : B -1-1-> C )",
    dvlines=[f"$d x {v} $." for v in ("B", "C", "F", "R", "S", "Z", ".0.", "ph")],
    steps=[
        ("fx", "adantr", "f", f"|- ( {PX} -> {RH} )"),
        ("rx", "adantr", "r", f"|- ( {PX} -> R e. DivRing )"),
        ("sx", "adantr", "s", f"|- ( {PX} -> S e. NzRing )"),
        ("xx", "simpr", "", f"|- ( {PX} -> x e. B )"),
        ("e", "drnghmeq0", "b 0 z fx rx sx xx",
         f"|- ( {PX} -> ( ( F ` x ) = Z <-> x = .0. ) )"),
        ("e1", "biimpd", "e"),
        ("al", "ralrimiva", "e1",
         "|- ( ph -> A. x e. B ( ( F ` x ) = Z -> x = .0. ) )"),
        ("g0", "rhmghm", "", f"|- ( {RH} -> F e. ( R GrpHom S ) )"),
        ("g", "syl", "f g0"),
        ("i0", "ghmf1", "b c 0 z",
         "|- ( F e. ( R GrpHom S ) -> ( F : B -1-1-> C <-> "
         "A. x e. B ( ( F ` x ) = Z -> x = .0. ) ) )"),
        ("i", "syl", "g i0"),
        ("qed", "mpbird", "al i"),
    ],
)

ALL = [rimeq0, rimne0, rimeq1, rimne1, rimunit, rimker, rhmker1, rhmkerne,
       drnghmf1]
