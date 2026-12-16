"""Continuous maps and neighborhoods, second pass, from Mathlib."""
AUTHOR = "opus"
CONT = "Mathlib.Topology.Continuous"
NBHD = "Mathlib.Topology.Neighborhoods"
HX = ("1", "|- X = U. J")
HY = ("2", "|- Y = U. K")
FC = "F e. ( J Cn K )"
KS = "( ( cls ` J ) ` S )"


def i(x):
    """Returns the interior of a set."""
    return f"( ( int ` J ) ` {x} )"


def nei(x):
    """Returns the neighborhoods of a set."""
    return f"( ( nei ` J ) ` {x} )"


def kk(x):
    """Returns the closure of a set in the second topology."""
    return f"( ( cls ` K ) ` {x} )"


def thm(label, lean, text, concl, steps, module=CONT, hyps=None, dv=None):
    """Packs one theorem."""
    d = dict(
        label=label, lean=lean, module=module, text=text,
        hyps=[HX] if hyps is None else hyps, concl=f"|- {concl}",
        steps=steps,
    )
    if dv:
        d["dvlines"] = dv
    return d


A1 = f"( {FC} /\\ S C_ X /\\ S =/= (/) )"
PRE = f"( `' F \" {kk('( F \" S )')} )"
cnclscnvn0 = thm(
    "cnclscnvn0", "nonempty__preimage__closure__image",
    "The preimage of the closure of the image of a nonempty set under a "
    "continuous function is nonempty.  Compare ~ cnclssscnv .",
    f"( {A1} -> {PRE} =/= (/) )",
    [
        ("f", "simp1", "", f"|- ( {A1} -> {FC} )"),
        ("sx", "simp2", "", f"|- ( {A1} -> S C_ X )"),
        ("n", "simp3", "", f"|- ( {A1} -> S =/= (/) )"),
        ("a", "cnclssscnv", "1 2", f"|- ( ( {FC} /\\ S C_ X ) -> {KS} C_ "
         f"{PRE} )"),
        ("a1", "syl2anc", "f sx a"),
        ("j0", "cntop1", "", f"|- ( {FC} -> J e. Top )"),
        ("j", "syl", "f j0"),
        ("b", "clsne0", "1", f"|- ( ( J e. Top /\\ S C_ X ) -> ( {KS} =/= "
         "(/) <-> S =/= (/) ) )"),
        ("b1", "syl2anc", "j sx b"),
        ("b2", "mpbird", "n b1"),
        ("c", "ssn0", "", f"|- ( ( {KS} C_ {PRE} /\\ {KS} =/= (/) ) -> "
         f"{PRE} =/= (/) )"),
        ("qed", "syl2anc", "a1 b2 c"),
    ],
    hyps=[HX, HY],
)

A2 = "( F Fn X /\\ G Fn X /\\ A. x e. X ( F ` x ) = ( G ` x ) )"
cneqfv = thm(
    "cneqfv", "continuous__congr",
    "Two functions on the same domain that agree at every point are both "
    "continuous or both not.",
    f"( {A2} -> ( {FC} <-> G e. ( J Cn K ) ) )",
    [
        ("a", "eqfnfv", "", "|- ( ( F Fn X /\\ G Fn X ) -> ( F = G <-> "
         "A. x e. X ( F ` x ) = ( G ` x ) ) )"),
        ("b", "biimpar", "a"),
        ("c", "3impa", "b"),
        ("d", "eleq1", "", f"|- ( F = G -> ( {FC} <-> G e. ( J Cn K ) ) )"),
        ("qed", "syl", "c d"),
    ],
    hyps=[], dv=["$d x F $.", "$d x G $.", "$d x X $."],
)

T3 = ("( J e. ( TopOn ` X ) /\\ K e. ( TopOn ` Y ) /\\ F : X --> Y )")
H = "A. x e. X A. y e. X ( F ` x ) = ( F ` y )"
PH = f"( {T3} /\\ {H} )"
C = f"( {PH} /\\ u e. K )"
P = "( `' F \" u )"
D = f"( {C} /\\ v e. {P} )"
E = f"( {D} /\\ w e. X )"
cnfvconst = thm(
    "cnfvconst", "continuous__of__const",
    "A function whose values are all equal is continuous.  Compare "
    "~ cnconst , which comes later.",
    f"( {PH} -> {FC} )",
    [
        ("t1", "simpl1", "", f"|- ( {PH} -> J e. ( TopOn ` X ) )"),
        ("t2", "simpl2", "", f"|- ( {PH} -> K e. ( TopOn ` Y ) )"),
        ("ff", "simpl3", "", f"|- ( {PH} -> F : X --> Y )"),
        ("h", "simpr", "", f"|- ( {PH} -> {H} )"),
        ("i", "iscn", "", f"|- ( ( J e. ( TopOn ` X ) /\\ K e. ( TopOn ` Y "
         f") ) -> ( {FC} <-> ( F : X --> Y /\\ A. u e. K {P} e. J ) ) )"),
        ("i1", "syl2anc", "t1 t2 i"),
        ("ct", "adantr", "t1", f"|- ( {C} -> J e. ( TopOn ` X ) )"),
        ("cj", "topontop", "", "|- ( J e. ( TopOn ` X ) -> J e. Top )"),
        ("cj1", "syl", "ct cj"),
        ("z0", "0opn", "", "|- ( J e. Top -> (/) e. J )"),
        ("z1", "syl", "cj1 z0"),
        ("z2", "eleq1", "", f"|- ( {P} = (/) -> ( {P} e. J <-> "
         "(/) e. J ) )"),
        ("z", "syl5ibrcom", "z1 z2"),
        ("cf", "adantr", "ff", f"|- ( {C} -> F : X --> Y )"),
        ("fn0", "ffn", "", "|- ( F : X --> Y -> F Fn X )"),
        ("cfn", "syl", "cf fn0"),
        ("dfn", "adantr", "cfn", f"|- ( {D} -> F Fn X )"),
        ("ep", "elpreima", "", f"|- ( F Fn X -> ( v e. {P} <-> "
         "( v e. X /\\ ( F ` v ) e. u ) ) )"),
        ("ep1", "syl", "dfn ep"),
        ("ep2", "simpr", "", f"|- ( {D} -> v e. {P} )"),
        ("ep3", "mpbid", "ep2 ep1"),
        ("yx", "simpld", "ep3"),
        ("fyu", "simprd", "ep3"),
        ("s1", "cnvimass", "", f"|- {P} C_ dom F"),
        ("s2", "fdm", "", "|- ( F : X --> Y -> dom F = X )"),
        ("cdm", "syl", "cf s2"),
        ("ddm", "adantr", "cdm", f"|- ( {D} -> dom F = X )"),
        ("le", "sseqtrid", "s1 ddm"),
        ("hc", "adantr", "h", f"|- ( {C} -> {H} )"),
        ("hd", "adantr", "hc", f"|- ( {D} -> {H} )"),
        ("he", "adantr", "hd", f"|- ( {E} -> {H} )"),
        ("xx", "simpr", "", f"|- ( {E} -> w e. X )"),
        ("yxe", "adantr", "yx", f"|- ( {E} -> v e. X )"),
        ("q1", "fveq2", "", "|- ( x = w -> ( F ` x ) = ( F ` w ) )"),
        ("q2", "eqeq1d", "q1", "|- ( x = w -> ( ( F ` x ) = ( F ` y ) <-> "
         "( F ` w ) = ( F ` y ) ) )"),
        ("q3", "fveq2", "", "|- ( y = v -> ( F ` y ) = ( F ` v ) )"),
        ("q4", "eqeq2d", "q3", "|- ( y = v -> ( ( F ` w ) = ( F ` y ) <-> "
         "( F ` w ) = ( F ` v ) ) )"),
        ("r", "rspc2v", "q2 q4", f"|- ( ( w e. X /\\ v e. X ) -> ( {H} -> "
         "( F ` w ) = ( F ` v ) ) )"),
        ("r1", "syl2anc", "xx yxe r"),
        ("eq", "mpd", "he r1"),
        ("fyue", "adantr", "fyu", f"|- ( {E} -> ( F ` v ) e. u )"),
        ("fxu", "eqeltrd", "eq fyue"),
        ("efn", "adantr", "dfn", f"|- ( {E} -> F Fn X )"),
        ("xp0", "elpreima", "", f"|- ( F Fn X -> ( w e. {P} <-> "
         "( w e. X /\\ ( F ` w ) e. u ) ) )"),
        ("xp1", "syl", "efn xp0"),
        ("xp2", "jca", "xx fxu"),
        ("xp", "mpbird", "xp2 xp1"),
        ("xp3", "ex", "xp"),
        ("ge", "ssrdv", "xp3"),
        ("pe", "eqssd", "le ge"),
        ("pe1", "ex", "pe"),
        ("pe2", "exlimdv", "pe1", f"|- ( {C} -> ( E. v v e. {P} -> "
         f"{P} = X ) )"),
        ("pe3", "n0", "", f"|- ( {P} =/= (/) <-> E. v v e. {P} )"),
        ("pe4", "biimtrid", "pe3 pe2"),
        ("m0", "toponmax", "", "|- ( J e. ( TopOn ` X ) -> X e. J )"),
        ("m1", "syl", "ct m0"),
        ("m2", "eleq1", "", f"|- ( {P} = X -> ( {P} e. J <-> X e. J ) )"),
        ("m3", "syl5ibrcom", "m1 m2"),
        ("nz", "syld", "pe4 m3"),
        ("pj", "pm2.61dne", "z nz"),
        ("al", "ralrimiva", "pj"),
        ("al2", "jca", "ff al"),
        ("qed", "mpbird", "al2 i1"),
    ],
    hyps=[],
    dv=["$d u v w x y F $.", "$d u v w x y J $.", "$d u v w x y K $.",
        "$d u v w x y X $.", "$d u v w x y Y $."],
)

G1 = "( J e. Top /\\ S C_ X /\\ P e. X )"
ntrelnei = thm(
    "ntrelnei", "mem__interior__iff__mem__nhds",
    "A point is in the interior of a set iff the set is a neighborhood of "
    "the point.  Compare ~ neiint .",
    f"( {G1} -> ( P e. {i('S')} <-> S e. {nei('{ P }')} ) )",
    [
        ("j", "simp1", "", f"|- ( {G1} -> J e. Top )"),
        ("sx", "simp2", "", f"|- ( {G1} -> S C_ X )"),
        ("p", "simp3", "", f"|- ( {G1} -> P e. X )"),
        ("px0", "snssi", "", "|- ( P e. X -> { P } C_ X )"),
        ("px", "syl", "p px0"),
        ("a0", "neiint", "1", f"|- ( ( J e. Top /\\ {{ P }} C_ X /\\ S C_ X "
         f") -> ( S e. {nei('{ P }')} <-> {{ P }} C_ {i('S')} ) )"),
        ("a", "syl3anc", "j px sx a0"),
        ("b0", "snssg", "", f"|- ( P e. X -> ( P e. {i('S')} <-> "
         f"{{ P }} C_ {i('S')} ) )"),
        ("b", "syl", "p b0"),
        ("qed", "bitr4d", "b a"),
    ],
    module=NBHD,
)

G2 = "( J e. Top /\\ S C_ X /\\ N C_ X )"
IN = i("N")
ntrnei = thm(
    "ntrnei", "interior__mem__nhds",
    "The interior of a set is a neighborhood of a set iff the set itself "
    "is.  Mathlib states this for neighborhoods of a point.",
    f"( {G2} -> ( {IN} e. {nei('S')} <-> N e. {nei('S')} ) )",
    [
        ("j", "simp1", "", f"|- ( {G2} -> J e. Top )"),
        ("sx", "simp2", "", f"|- ( {G2} -> S C_ X )"),
        ("nx", "simp3", "", f"|- ( {G2} -> N C_ X )"),
        ("ix0", "ntrss3", "1", f"|- ( ( J e. Top /\\ N C_ X ) -> {IN} "
         "C_ X )"),
        ("ix", "syl2anc", "j nx ix0"),
        ("a0", "neiint", "1", f"|- ( ( J e. Top /\\ S C_ X /\\ {IN} C_ X ) "
         f"-> ( {IN} e. {nei('S')} <-> S C_ {i(IN)} ) )"),
        ("a", "syl3anc", "j sx ix a0"),
        ("b0", "ntridm", "1", f"|- ( ( J e. Top /\\ N C_ X ) -> {i(IN)} = "
         f"{IN} )"),
        ("b1", "syl2anc", "j nx b0"),
        ("b", "sseq2d", "b1", f"|- ( {G2} -> ( S C_ {i(IN)} <-> "
         f"S C_ {IN} ) )"),
        ("c", "bitrd", "a b"),
        ("d", "neiint", "1", f"|- ( {G2} -> ( N e. {nei('S')} <-> "
         f"S C_ {IN} ) )"),
        ("qed", "bitr4d", "c d"),
    ],
    module=NBHD,
)

G3 = "( J e. Top /\\ S e. J /\\ P e. X )"
opnneipb = thm(
    "opnneipb", "IsOpen.mem__nhds__iff",
    "An open set is a neighborhood of a point iff it contains the point.  "
    "Compare ~ opnneip .",
    f"( {G3} -> ( S e. {nei('{ P }')} <-> P e. S ) )",
    [
        ("j", "simpl1", "", f"|- ( ( {G3} /\\ S e. {nei('{ P }')} ) -> "
         "J e. Top )"),
        ("n", "simpr", "", f"|- ( ( {G3} /\\ S e. {nei('{ P }')} ) -> "
         f"S e. {nei('{ P }')} )"),
        ("a0", "ssnei", "", f"|- ( ( J e. Top /\\ S e. {nei('{ P }')} ) -> "
         "{ P } C_ S )"),
        ("a1", "syl2anc", "j n a0"),
        ("p", "simpl3", "", f"|- ( ( {G3} /\\ S e. {nei('{ P }')} ) -> "
         "P e. X )"),
        ("a2", "snssg", "", "|- ( P e. X -> ( P e. S <-> { P } C_ S ) )"),
        ("a3", "syl", "p a2"),
        ("a4", "mpbird", "a1 a3"),
        ("a", "ex", "a4"),
        ("b0", "opnneip", "", f"|- ( ( J e. Top /\\ S e. J /\\ P e. S ) -> "
         f"S e. {nei('{ P }')} )"),
        ("b1", "3expia", "b0"),
        ("b", "3adant3", "b1", f"|- ( {G3} -> ( P e. S -> "
         f"S e. {nei('{ P }')} ) )"),
        ("qed", "impbid", "a b"),
    ],
    module=NBHD,
)

G4 = "( C e. ( Clsd ` J ) /\\ P e. ( X \\ C ) )"
clddifnei = thm(
    "clddifnei", "IsClosed.compl__mem__nhds",
    "The complement of a closed set is a neighborhood of each point "
    "outside the set.",
    f"( {G4} -> ( X \\ C ) e. {nei('{ P }')} )",
    [
        ("c", "simpl", "", f"|- ( {G4} -> C e. ( Clsd ` J ) )"),
        ("p", "simpr", "", f"|- ( {G4} -> P e. ( X \\ C ) )"),
        ("j0", "cldrcl", "", "|- ( C e. ( Clsd ` J ) -> J e. Top )"),
        ("j", "syl", "c j0"),
        ("o0", "cldopn", "1", "|- ( C e. ( Clsd ` J ) -> ( X \\ C ) e. J )"),
        ("o", "syl", "c o0"),
        ("n0", "opnneip", "", "|- ( ( J e. Top /\\ ( X \\ C ) e. J /\\ "
         f"P e. ( X \\ C ) ) -> ( X \\ C ) e. {nei('{ P }')} )"),
        ("qed", "syl3anc", "j o p n0"),
    ],
    module=NBHD,
)

G5 = "( J e. Top /\\ S C_ X /\\ T C_ X )"
G5X = f"( {G5} /\\ x e. S )"
neipssntr = thm(
    "neipssntr", "subset__interior__iff__nhds",
    "A set is included in the interior of another set iff the second set "
    "is a neighborhood of each point of the first.  Compare ~ neiint .",
    f"( {G5} -> ( S C_ {i('T')} <-> A. x e. S T e. {nei('{ x }')} ) )",
    [
        ("a", "dfss3", "", f"|- ( S C_ {i('T')} <-> A. x e. S x e. "
         f"{i('T')} )"),
        ("j", "simpl1", "", f"|- ( {G5X} -> J e. Top )"),
        ("tx", "simpl3", "", f"|- ( {G5X} -> T C_ X )"),
        ("sx", "simpl2", "", f"|- ( {G5X} -> S C_ X )"),
        ("xs", "simpr", "", f"|- ( {G5X} -> x e. S )"),
        ("xx", "sseldd", "sx xs"),
        ("b0", "ntrelnei", "1", f"|- ( ( J e. Top /\\ T C_ X /\\ x e. X ) "
         f"-> ( x e. {i('T')} <-> T e. {nei('{ x }')} ) )"),
        ("b1", "syl3anc", "j tx xx b0"),
        ("b", "ralbidva", "b1"),
        ("qed", "bitrid", "a b"),
    ],
    module=NBHD,
    dv=["$d x J $.", "$d x S $.", "$d x T $.", "$d x X $."],
)

RAB = f"{{ x e. X | S e. {nei('{ x }')} }}"
H6 = "( J e. Top /\\ S C_ X )"
ntrrabnei = thm(
    "ntrrabnei", "interior__eq__nhds'",
    "The interior of a set is the set of points of which it is a "
    "neighborhood.  Compare ~ ntrelnei .",
    f"( {H6} -> {i('S')} = {RAB} )",
    [
        ("a0", "ntrss3", "1", f"|- ( {H6} -> {i('S')} C_ X )"),
        ("a1", "ssel", "", f"|- ( {i('S')} C_ X -> ( y e. {i('S')} -> "
         "y e. X ) )"),
        ("a2", "syl", "a0 a1"),
        ("a", "pm4.71rd", "a2"),
        ("b0", "ntrelnei", "1", f"|- ( ( J e. Top /\\ S C_ X /\\ y e. X ) "
         f"-> ( y e. {i('S')} <-> S e. {nei('{ y }')} ) )"),
        ("b1", "3expa", "b0"),
        ("b", "pm5.32da", "b1"),
        ("c", "bitrd", "a b"),
        ("s1", "sneq", "", "|- ( x = y -> { x } = { y } )"),
        ("s2", "fveq2d", "s1", f"|- ( x = y -> {nei('{ x }')} = "
         f"{nei('{ y }')} )"),
        ("s3", "eleq2d", "s2", f"|- ( x = y -> ( S e. {nei('{ x }')} <-> "
         f"S e. {nei('{ y }')} ) )"),
        ("d", "elrab", "s3", f"|- ( y e. {RAB} <-> ( y e. X /\\ "
         f"S e. {nei('{ y }')} ) )"),
        ("e", "bitr4di", "c d"),
        ("qed", "eqrdv", "e"),
    ],
    module=NBHD,
    dv=["$d x y J $.", "$d x y S $.", "$d x y X $."],
)

ALL = [
    cnclscnvn0, cneqfv, cnfvconst, ntrelnei, ntrnei, opnneipb, clddifnei,
    neipssntr, ntrrabnei,
]
