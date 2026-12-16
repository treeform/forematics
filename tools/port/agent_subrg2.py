"""Subring facts about integer casts from Mathlib."""
AUTHOR = "opus"
SDEFS = "Mathlib.Algebra.Ring.Subring.Defs"
SBASIC = "Mathlib.Algebra.Ring.Subring.Basic"
SR = "A e. ( SubRing ` R )"
HL = ("l", "|- L = ( ZRHom ` R )")
GR = "( .g ` R )"
OR = "( 1r ` R )"


def eqid(name, cls):
    """Returns a step proving that a class equals itself."""
    return (name, "eqid", "", f"|- {cls} = {cls}")


C2 = f"( {SR} /\\ N e. ZZ )"
NO = f"( N {GR} {OR} )"
subrgzrhcl = dict(
    label="subrgzrhcl", lean="intCast__mem", module=SDEFS,
    text="A subring contains the image of every integer in the ring.",
    hyps=[HL],
    concl=f"|- ( {C2} -> ( L ` N ) e. A )",
    steps=[
        eqid("m", GR),
        eqid("o", OR),
        ("a", "simpl", "", f"|- ( {C2} -> {SR} )"),
        ("n", "simpr", "", f"|- ( {C2} -> N e. ZZ )"),
        ("rri", "subrgrcl", "", f"|- ( {SR} -> R e. Ring )"),
        ("rr", "syl", "a rri"),
        ("zi", "zrhmulg", "l m o",
         f"|- ( ( R e. Ring /\\ N e. ZZ ) -> ( L ` N ) = {NO} )"),
        ("z", "syl2anc", "rr n zi"),
        ("gi", "subrgsubg", "", f"|- ( {SR} -> A e. ( SubGrp ` R ) )"),
        ("g", "syl", "a gi"),
        ("oi", "subrg1cl", "o", f"|- ( {SR} -> {OR} e. A )"),
        ("o1", "syl", "a oi"),
        ("mi", "subgmulgcl", "m",
         f"|- ( ( A e. ( SubGrp ` R ) /\\ N e. ZZ /\\ {OR} e. A ) -> "
         f"{NO} e. A )"),
        ("mm", "syl3anc", "g n o1 mi"),
        ("qed", "eqeltrd", "z mm"),
    ],
)

SUB = "( SubRing ` R )"
X2 = f"( R e. Ring /\\ x e. {SUB} )"
X3 = f"( {X2} /\\ n e. ZZ )"
subrgintzrh = dict(
    label="subrgintzrh", lean="Subring.coe__bot", module=SBASIC,
    text="The smallest subring of a ring, the intersection of all its "
    "subrings, is the image of the integers.",
    dvlines=["$d n x $.", "$d n L $.", "$d x L $.", "$d n R $.",
             "$d x R $."],
    hyps=[HL],
    concl=f"|- ( R e. Ring -> |^| {SUB} = ran L )",
    steps=[
        ("a", "zrhrhm", "l", "|- ( R e. Ring -> L e. ( ZZring RingHom R ) )"),
        ("bi", "rnrhmsubrg", "",
         f"|- ( L e. ( ZZring RingHom R ) -> ran L e. {SUB} )"),
        ("b", "syl", "a bi"),
        ("ci", "intss1", "", f"|- ( ran L e. {SUB} -> |^| {SUB} C_ ran L )"),
        ("c", "syl", "b ci"),
        ("s1i", "subrgzrhcl", "l",
         f"|- ( ( x e. {SUB} /\\ n e. ZZ ) -> ( L ` n ) e. x )"),
        ("s1", "adantll", "s1i", f"|- ( {X3} -> ( L ` n ) e. x )"),
        ("s2", "ralrimiva", "s1",
         f"|- ( {X2} -> A. n e. ZZ ( L ` n ) e. x )"),
        eqid("bb", "( Base ` R )"),
        ("zb", "zringbas", ""),
        ("fi", "rhmf", "zb bb",
         "|- ( L e. ( ZZring RingHom R ) -> L : ZZ --> ( Base ` R ) )"),
        ("f", "syl", "a fi"),
        ("fni", "ffn", "", "|- ( L : ZZ --> ( Base ` R ) -> L Fn ZZ )"),
        ("fn", "syl", "f fni"),
        ("fn2", "adantr", "fn", f"|- ( {X2} -> L Fn ZZ )"),
        ("s3i", "fnfvrnss", "",
         "|- ( ( L Fn ZZ /\\ A. n e. ZZ ( L ` n ) e. x ) -> ran L C_ x )"),
        ("s3", "syl2anc", "fn2 s2 s3i"),
        ("s4", "ralrimiva", "s3",
         f"|- ( R e. Ring -> A. x e. {SUB} ran L C_ x )"),
        ("s5i", "ssint", "",
         f"|- ( ran L C_ |^| {SUB} <-> A. x e. {SUB} ran L C_ x )"),
        ("s5", "sylibr", "s4 s5i"),
        ("qed", "eqssd", "c s5"),
    ],
)

ALL = [subrgzrhcl, subrgintzrh]
