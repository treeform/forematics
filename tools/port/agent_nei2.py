"""Neighborhoods of sets and open singletons.

A set neighborhood is `N e. ( ( nei ` J ) ` S )`.
"""
AUTHOR = "opus"
NS = "Mathlib.Topology.NhdsSet"
NBHD = "Mathlib.Topology.Neighborhoods"
HX = ("1", "|- X = U. J")


def nei(x):
    """Returns the neighborhoods of a set."""
    return f"( ( nei ` J ) ` {x} )"


H1 = "( J e. Top /\\ P e. X )"
RS = "{ x e. ~P X | { P } C_ x }"
RP = "{ x e. ~P X | P e. x }"
opnsnnei = dict(
    label="opnsnnei", lean="isOpen__singleton__iff__nhds__eq__pure",
    module=NBHD,
    text="A singleton is open iff the neighborhoods of its point are "
    "exactly the subsets of the space containing that point.  Compare "
    "~ opnneieqb .",
    hyps=[HX],
    concl=f"|- ( {H1} -> ( {{ P }} e. J <-> {nei('{ P }')} = {RP} ) )",
    steps=[
        ("j", "simpl", "", f"|- ( {H1} -> J e. Top )"),
        ("p", "simpr", "", f"|- ( {H1} -> P e. X )"),
        ("s", "snssd", "p", f"|- ( {H1} -> {{ P }} C_ X )"),
        ("a0", "opnneieqb", "1", f"|- ( ( J e. Top /\\ {{ P }} C_ X ) -> "
         f"( {nei('{ P }')} = {RS} <-> {{ P }} e. J ) )"),
        ("a", "syl2anc", "j s a0"),
        ("b0", "snssg", "", "|- ( P e. X -> ( P e. x <-> { P } C_ x ) )"),
        ("b1", "syl", "p b0"),
        ("b2", "rabbidv", "b1", f"|- ( {H1} -> {RP} = {RS} )"),
        ("b3", "eqeq2d", "b2", f"|- ( {H1} -> ( {nei('{ P }')} = {RP} <-> "
         f"{nei('{ P }')} = {RS} ) )"),
        ("qed", "bitr2d", "b3 a"),
    ],
    dvlines=["$d x J $.", "$d x P $.", "$d x X $."],
)

U = "U_ x e. S T"
W = "U_ x e. S ( ( int ` J ) ` T )"
IT = "( ( int ` J ) ` T )"
C2 = "( ph /\\ x e. S )"
neiiun = dict(
    label="neiiun", lean="bUnion__mem__nhdsSet", module=NS,
    text="An indexed union of neighborhoods of the points of a set, each "
    "indexed by its point, is a neighborhood of the set.  Compare "
    "~ neipsb and ~ iunopn .",
    hyps=[HX, ("2", "|- ( ph -> J e. Top )"),
          ("3", f"|- ( {C2} -> T e. {nei('{ x }')} )")],
    concl=f"|- ( ph -> {U} e. {nei('S')} )",
    steps=[
        ("j1", "adantr", "2", f"|- ( {C2} -> J e. Top )"),
        ("a1", "neii1", "1", f"|- ( ( J e. Top /\\ T e. {nei('{ x }')} ) "
         "-> T C_ X )"),
        ("a2", "syl2anc", "j1 3 a1"),
        ("b1", "neiss2", "1", f"|- ( ( J e. Top /\\ T e. {nei('{ x }')} ) "
         "-> { x } C_ X )"),
        ("b2", "syl2anc", "j1 3 b1"),
        ("c1", "neiint", "1", "|- ( ( J e. Top /\\ { x } C_ X /\\ T C_ X ) "
         f"-> ( T e. {nei('{ x }')} <-> {{ x }} C_ {IT} ) )"),
        ("c2", "syl3anc", "j1 b2 a2 c1"),
        ("c3", "mpbid", "3 c2"),
        ("d1", "ntropn", "1", f"|- ( ( J e. Top /\\ T C_ X ) -> {IT} e. J )"),
        ("d2", "syl2anc", "j1 a2 d1"),
        ("e1", "ntrss2", "1", f"|- ( ( J e. Top /\\ T C_ X ) -> {IT} C_ T )"),
        ("e2", "syl2anc", "j1 a2 e1"),
        ("r1", "ralrimiva", "c3", f"|- ( ph -> A. x e. S {{ x }} C_ {IT} )"),
        ("r2", "ralrimiva", "d2", f"|- ( ph -> A. x e. S {IT} e. J )"),
        ("r3", "ralrimiva", "e2", f"|- ( ph -> A. x e. S {IT} C_ T )"),
        ("r4", "ralrimiva", "a2", "|- ( ph -> A. x e. S T C_ X )"),
        ("s1", "ss2iun", "", f"|- ( A. x e. S {{ x }} C_ {IT} -> "
         f"U_ x e. S {{ x }} C_ {W} )"),
        ("s2", "syl", "r1 s1"),
        ("s3", "iunid", "", "|- U_ x e. S { x } = S"),
        ("s4", "eqsstrrid", "s3 s2"),
        ("o1", "iunopn", "", f"|- ( ( J e. Top /\\ A. x e. S {IT} e. J ) "
         f"-> {W} e. J )"),
        ("o2", "syl2anc", "2 r2 o1"),
        ("n1", "opnneiss", "", f"|- ( ( J e. Top /\\ {W} e. J /\\ S C_ {W} "
         f") -> {W} e. {nei('S')} )"),
        ("n2", "syl3anc", "2 o2 s4 n1"),
        ("t1", "ss2iun", "", f"|- ( A. x e. S {IT} C_ T -> {W} C_ {U} )"),
        ("t2", "syl", "r3 t1"),
        ("u1", "iunss", "", f"|- ( {U} C_ X <-> A. x e. S T C_ X )"),
        ("u2", "sylibr", "r4 u1"),
        ("q0", "ssnei2", "1", f"|- ( ( ( J e. Top /\\ {W} e. {nei('S')} ) "
         f"/\\ ( {W} C_ {U} /\\ {U} C_ X ) ) -> {U} e. {nei('S')} )"),
        ("qed", "syl22anc", "2 n2 t2 u2 q0"),
    ],
    dvlines=["$d x J $.", "$d x S $.", "$d x X $.", "$d x ph $."],
)

ALL = [opnsnnei, neiiun]
