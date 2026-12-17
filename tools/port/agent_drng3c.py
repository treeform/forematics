"""Characteristic under injective ring homomorphisms, and casts modulo it.

From Mathlib's `Mathlib.Algebra.CharP.Algebra` and `Mathlib.Algebra.CharP.Basic`.
"""
AUTHOR = "opus"
CALG = "Mathlib.Algebra.CharP.Algebra"
CBASIC = "Mathlib.Algebra.CharP.Basic"

# Internal stand-ins for symbols that do not occur in a statement.
RH = "( R RingHom S )"
ONE = "( 1r ` R )"
ONES = "( 1r ` S )"
ODR = "( od ` R )"
ODS = "( od ` S )"
PH = "( F e. ( R RingHom S ) /\\ F : B -1-1-> C )"


def lean(name):
    """Writes a Lean name in set.mm comment markup."""
    return name.replace("_", "__").replace("₀", "<HTML>&#8320;</HTML>")


def eqid(name, cls):
    """Supplies a definition hypothesis by reflexivity."""
    return [(name, "eqid", "", f"|- {cls} = {cls}")]


chrrhmf1 = dict(
    label="chrrhmf1", lean=lean("charP_of_injective_ringHom"), module=CALG,
    text="The codomain of an injective ring homomorphism has the same "
    "characteristic as its domain.  Compare ~ chrrhm .",
    hyps=[("b", "|- B = ( Base ` R )"), ("c", "|- C = ( Base ` S )")],
    concl=f"|- ( {PH} -> ( chr ` S ) = ( chr ` R ) )",
    steps=eqid("o", ONE) + eqid("os", ONES) + eqid("dr", ODR)
    + eqid("ds", ODS) + eqid("cr", "( chr ` R )")
    + eqid("cs", "( chr ` S )") + [
        ("h1", "simpl", "", f"|- ( {PH} -> F e. {RH} )"),
        ("h2", "simpr", "", f"|- ( {PH} -> F : B -1-1-> C )"),
        ("g0", "rhmghm", "",
         f"|- ( F e. {RH} -> F e. ( R GrpHom S ) )"),
        ("g1", "syl", "h1 g0"),
        ("g2", "ghmmhm", "",
         "|- ( F e. ( R GrpHom S ) -> F e. ( R MndHom S ) )"),
        ("g", "syl", "g1 g2"),
        ("rr0", "rhmrcl1", "", f"|- ( F e. {RH} -> R e. Ring )"),
        ("rr", "syl", "h1 rr0"),
        ("one0", "ringidcl", "b o", f"|- ( R e. Ring -> {ONE} e. B )"),
        ("one", "syl", "rr one0"),
        ("m0", "odmhmf1", "b dr ds",
         f"|- ( ( F e. ( R MndHom S ) /\\ F : B -1-1-> C /\\ {ONE} e. B ) "
         f"-> ( {ODS} ` ( F ` {ONE} ) ) = ( {ODR} ` {ONE} ) )"),
        ("m", "syl3anc", "g h2 one m0"),
        ("r0", "rhm1", "o os",
         f"|- ( F e. {RH} -> ( F ` {ONE} ) = {ONES} )"),
        ("r1", "syl", "h1 r0"),
        ("r2", "fveq2d", "r1",
         f"|- ( {PH} -> ( {ODS} ` ( F ` {ONE} ) ) = ( {ODS} ` {ONES} ) )"),
        ("e", "eqtr3d", "r2 m"),
        ("vs", "chrval", "ds os cs"),
        ("vr", "chrval", "dr o cr"),
        ("qed", "3eqtr3g", "e vs vr"),
    ],
)

drnghmchr = dict(
    label="drnghmchr", lean=lean("RingHom.charP_iff_charP"), module=CALG,
    text="A ring homomorphism from a division ring to a nonzero ring "
    "preserves the characteristic.  Compare ~ fldextchr .",
    hyps=[
        ("f", "|- ( ph -> F e. ( R RingHom S ) )"),
        ("r", "|- ( ph -> R e. DivRing )"),
        ("s", "|- ( ph -> S e. NzRing )"),
    ],
    concl="|- ( ph -> ( chr ` S ) = ( chr ` R ) )",
    steps=eqid("b", "( Base ` R )") + eqid("c", "( Base ` S )")
    + eqid("z0", "( 0g ` R )") + eqid("zs", "( 0g ` S )") + [
        ("i", "drnghmf1", "b c z0 zs f r s"),
        ("c0", "chrrhmf1", "b c",
         f"|- ( ( F e. {RH} /\\ F : ( Base ` R ) -1-1-> ( Base ` S ) ) -> "
         f"( chr ` S ) = ( chr ` R ) )"),
        ("qed", "syl2anc", "f i c0"),
    ],
)

chrzrhmod = dict(
    label="chrzrhmod", lean=lean("CharP.intCast_eq_intCast_mod"),
    module=CBASIC,
    text="In a ring of positive characteristic, the image of an integer "
    "equals the image of its remainder modulo the characteristic.  In "
    "Mathlib the characteristic may also be zero.  Compare ~ chrcong .",
    hyps=[("c", "|- C = ( chr ` R )"), ("l", "|- L = ( ZRHom ` R )")],
    concl="|- ( ( R e. Ring /\\ C e. NN /\\ N e. ZZ ) -> "
    "( L ` N ) = ( L ` ( N mod C ) ) )",
    steps=eqid("z", "( 0g ` R )") + [
        ("h1", "simp1", "",
         "|- ( ( R e. Ring /\\ C e. NN /\\ N e. ZZ ) -> R e. Ring )"),
        ("h2", "simp2", "",
         "|- ( ( R e. Ring /\\ C e. NN /\\ N e. ZZ ) -> C e. NN )"),
        ("h3", "simp3", "",
         "|- ( ( R e. Ring /\\ C e. NN /\\ N e. ZZ ) -> N e. ZZ )"),
        ("m0", "zmodcl", "",
         "|- ( ( N e. ZZ /\\ C e. NN ) -> ( N mod C ) e. NN0 )"),
        ("m1", "syl2anc", "h3 h2 m0"),
        ("mz", "nn0zd", "m1"),
        ("nr", "zred", "h3"),
        ("cp", "nnrpd", "h2"),
        ("a0", "modabs2", "",
         "|- ( ( N e. RR /\\ C e. RR+ ) -> "
         "( ( N mod C ) mod C ) = ( N mod C ) )"),
        ("a1", "syl2anc", "nr cp a0"),
        ("a2", "eqcomd", "a1"),
        ("v0", "moddvds", "",
         "|- ( ( C e. NN /\\ N e. ZZ /\\ ( N mod C ) e. ZZ ) -> "
         "( ( N mod C ) = ( ( N mod C ) mod C ) <-> "
         "C || ( N - ( N mod C ) ) ) )"),
        ("v1", "syl3anc", "h2 h3 mz v0"),
        ("v", "mpbid", "a2 v1"),
        ("g0", "chrcong", "c l z",
         "|- ( ( R e. Ring /\\ N e. ZZ /\\ ( N mod C ) e. ZZ ) -> "
         "( C || ( N - ( N mod C ) ) <-> "
         "( L ` N ) = ( L ` ( N mod C ) ) ) )"),
        ("g", "syl3anc", "h1 h3 mz g0"),
        ("qed", "mpbid", "v g"),
    ],
)

ALL = [chrrhmf1, drnghmchr, chrzrhmod]
