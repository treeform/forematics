"""Images of subspace sums under left module homomorphisms."""
AUTHOR = "opus"
SMAP = "Mathlib.Algebra.Module.Submodule.Map"
LH = "F e. ( S LMHom T )"
PH = f"( {LH} /\\ U e. X /\\ V e. X )"
NS = "( LSpan ` S )"
NT = "( LSpan ` T )"
YT = "( LSubSp ` T )"
FU = "( F \" U )"
FV = "( F \" V )"

lmhmimalsm = dict(
    label="lmhmimalsm", lean="Submodule.map__sup", module=SMAP,
    text="The image of a sum of subspaces under a homomorphism of left "
    "modules is the sum of their images.  Compare ~ lmhmlsp and ~ lsmsp .",
    hyps=[("x", "|- X = ( LSubSp ` S )"), ("p", "|- .(+) = ( LSSum ` S )"),
          ("a", "|- A = ( LSSum ` T )")],
    concl=f"|- ( {PH} -> ( F \" ( U .(+) V ) ) = ( {FU} A {FV} ) )",
    steps=[
        ("f", "simp1", "", f"|- ( {PH} -> {LH} )"),
        ("u", "simp2", "", f"|- ( {PH} -> U e. X )"),
        ("v", "simp3", "", f"|- ( {PH} -> V e. X )"),
        ("s0", "lmhmlmod1", "", f"|- ( {LH} -> S e. LMod )"),
        ("s", "syl", "f s0"),
        ("t0", "lmhmlmod2", "", f"|- ( {LH} -> T e. LMod )"),
        ("t", "syl", "f t0"),
        ("en", "eqid", "", f"|- {NS} = {NS}"),
        ("e10", "lsmsp", "x en p",
         "|- ( ( S e. LMod /\\ U e. X /\\ V e. X ) -> "
         f"( U .(+) V ) = ( {NS} ` ( U u. V ) ) )"),
        ("e1", "syl3anc", "s u v e10"),
        ("i1", "imaeq2d", "e1",
         f"|- ( {PH} -> ( F \" ( U .(+) V ) ) = "
         f"( F \" ( {NS} ` ( U u. V ) ) ) )"),
        ("eb", "eqid", "", "|- ( Base ` S ) = ( Base ` S )"),
        ("us0", "lssss", "eb x", "|- ( U e. X -> U C_ ( Base ` S ) )"),
        ("us", "syl", "u us0"),
        ("vs0", "lssss", "eb x", "|- ( V e. X -> V C_ ( Base ` S ) )"),
        ("vs", "syl", "v vs0"),
        ("uv", "unssd", "us vs"),
        ("em", "eqid", "", f"|- {NT} = {NT}"),
        ("e20", "lmhmlsp", "eb en em",
         f"|- ( ( {LH} /\\ ( U u. V ) C_ ( Base ` S ) ) -> "
         f"( F \" ( {NS} ` ( U u. V ) ) ) = "
         f"( {NT} ` ( F \" ( U u. V ) ) ) )"),
        ("e2", "syl2anc", "f uv e20"),
        ("c1", "eqtrd", "i1 e2"),
        ("e30", "imaundi", "",
         f"|- ( F \" ( U u. V ) ) = ( {FU} u. {FV} )"),
        ("e3", "fveq2i", "e30",
         f"|- ( {NT} ` ( F \" ( U u. V ) ) ) = "
         f"( {NT} ` ( {FU} u. {FV} ) )"),
        ("c2", "eqtrdi", "c1 e3"),
        ("ey", "eqid", "", f"|- {YT} = {YT}"),
        ("mu0", "lmhmima", "x ey",
         f"|- ( ( {LH} /\\ U e. X ) -> {FU} e. {YT} )"),
        ("mu", "syl2anc", "f u mu0"),
        ("mv0", "lmhmima", "x ey",
         f"|- ( ( {LH} /\\ V e. X ) -> {FV} e. {YT} )"),
        ("mv", "syl2anc", "f v mv0"),
        ("e40", "lsmsp", "ey em a",
         f"|- ( ( T e. LMod /\\ {FU} e. {YT} /\\ {FV} e. {YT} ) -> "
         f"( {FU} A {FV} ) = ( {NT} ` ( {FU} u. {FV} ) ) )"),
        ("e4", "syl3anc", "t mu mv e40"),
        ("qed", "eqtr4d", "c2 e4"),
    ],
)

ALL = [lmhmimalsm]
