"""Ring homomorphisms out of division rings, from Mathlib."""
AUTHOR = "opus"
GZLEM = "Mathlib.Algebra.GroupWithZero.Units.Lemmas"
RH = "F e. ( R RingHom S )"
UR = "( Unit ` R )"
US = "( Unit ` S )"
HYPS = [
    ("b", "|- B = ( Base ` R )"),
    ("0", "|- .0. = ( 0g ` R )"),
    ("z", "|- Z = ( 0g ` S )"),
    ("f", f"|- ( ph -> {RH} )"),
    ("r", "|- ( ph -> R e. DivRing )"),
    ("s", "|- ( ph -> S e. NzRing )"),
    ("a", "|- ( ph -> A e. B )"),
]

drnghmne0 = dict(
    label="drnghmne0", lean="map__ne__zero", module=GZLEM,
    text="A ring homomorphism from a division ring to a nonzero ring maps "
    "exactly the nonzero elements to nonzero elements.  Compare "
    "~ fldhmf1 .",
    hyps=HYPS,
    concl="|- ( ph -> ( ( F ` A ) =/= Z <-> A =/= .0. ) )",
    steps=[
        ("z0", "rhm0", "0 z", f"|- ( {RH} -> ( F ` .0. ) = Z )"),
        ("zf", "syl", "f z0"),
        ("zf2", "adantr", "zf",
         "|- ( ( ph /\\ A = .0. ) -> ( F ` .0. ) = Z )"),
        ("fv", "fveq2", "", "|- ( A = .0. -> ( F ` A ) = ( F ` .0. ) )"),
        ("fv2", "adantl", "fv",
         "|- ( ( ph /\\ A = .0. ) -> ( F ` A ) = ( F ` .0. ) )"),
        ("c1", "eqtrd", "fv2 zf2"),
        ("c2", "ex", "c1"),
        ("fwd", "necon3d", "c2"),
        ("ui", "eqid", "", f"|- {UR} = {UR}"),
        ("vi", "eqid", "", f"|- {US} = {US}"),
        ("du", "drngunit", "b ui 0",
         f"|- ( R e. DivRing -> ( A e. {UR} <-> "
         "( A e. B /\\ A =/= .0. ) ) )"),
        ("r1", "adantr", "r",
         "|- ( ( ph /\\ A =/= .0. ) -> R e. DivRing )"),
        ("du1", "syl", "r1 du"),
        ("a1", "adantr", "a", "|- ( ( ph /\\ A =/= .0. ) -> A e. B )"),
        ("n1", "simpr", "", "|- ( ( ph /\\ A =/= .0. ) -> A =/= .0. )"),
        ("an", "jca", "a1 n1"),
        ("au", "mpbird", "an du1"),
        ("f1", "adantr", "f", f"|- ( ( ph /\\ A =/= .0. ) -> {RH} )"),
        ("fu0", "elrhmunit", "",
         f"|- ( ( {RH} /\\ A e. {UR} ) -> ( F ` A ) e. {US} )"),
        ("fu", "syl2anc", "f1 au fu0"),
        ("s1", "adantr", "s",
         "|- ( ( ph /\\ A =/= .0. ) -> S e. NzRing )"),
        ("nz0", "nzrunit", "vi z",
         f"|- ( ( S e. NzRing /\\ ( F ` A ) e. {US} ) -> "
         "( F ` A ) =/= Z )"),
        ("nz", "syl2anc", "s1 fu nz0"),
        ("bwd", "ex", "nz"),
        ("qed", "impbid", "fwd bwd"),
    ],
)

drnghmeq0 = dict(
    label="drnghmeq0", lean="map__eq__zero", module=GZLEM,
    text="A ring homomorphism from a division ring to a nonzero ring maps "
    "only zero to zero.  Compare ~ drnghmne0 .",
    hyps=HYPS,
    concl="|- ( ph -> ( ( F ` A ) = Z <-> A = .0. ) )",
    steps=[
        ("a1", "drnghmne0", "b 0 z f r s a"),
        ("qed", "necon4bid", "a1"),
    ],
)

ALL = [drnghmne0, drnghmeq0]
