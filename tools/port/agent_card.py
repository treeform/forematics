"""Cardinality by injections and bijections, and well-founded relations
(Mathlib.SetTheory.Cardinal.Basic, Cardinal.Order, Order.WellFounded)."""
AUTHOR = "opus"
CB = "Mathlib.SetTheory.Cardinal.Basic"
CO = "Mathlib.SetTheory.Cardinal.Order"
WF = "Mathlib.Order.WellFounded"


def thm(label, lean, module, text, concl, steps, dv=None):
    """Packs one closed theorem without hypotheses."""
    out = dict(
        label=label, lean=lean, module=module, text=text, hyps=[],
        concl=concl, steps=steps,
    )
    if dv:
        out["dvlines"] = dv
    return out


P = "( A e. V /\\ B e. W )"
D = "( B \\ A )"
I = "( A i^i B )"
UB = "( A u. B )"
unindjuen = thm(
    "unindjuen", "Cardinal.mk__union__add__mk__inter", CB,
    "The disjoint union of the union and the intersection of two sets is "
    "equinumerous to their disjoint union.  Compare ~ undjudom .",
    f"|- ( {P} -> ( {UB} |_| {I} ) ~~ ( A |_| B ) )",
    [
        ("a", "simpl", "", f"|- ( {P} -> A e. V )"),
        ("b", "simpr", "", f"|- ( {P} -> B e. W )"),
        ("d0", "difexg", "", f"|- ( B e. W -> {D} e. _V )"),
        ("d", "syl", "b d0"),
        ("i0", "inex1g", "", f"|- ( A e. V -> {I} e. _V )"),
        ("i", "syl", "a i0"),
        ("j0", "disjdif", "", f"|- ( A i^i {D} ) = (/)"),
        ("j1", "endjudisj", "",
         f"|- ( ( A e. V /\\ {D} e. _V /\\ ( A i^i {D} ) = (/) ) -> "
         f"( A |_| {D} ) ~~ ( A u. {D} ) )"),
        ("j2", "mp3an3", "j0 j1"),
        ("j3", "syl2anc", "a d j2"),
        ("j4", "undif2", "", f"|- ( A u. {D} ) = {UB}"),
        ("j5", "breqtrdi", "j3 j4"),
        ("j6", "ensymd", "j5"),
        ("r0", "enrefg", "", f"|- ( {I} e. _V -> {I} ~~ {I} )"),
        ("r", "syl", "i r0"),
        ("k0", "djuen", "",
         f"|- ( ( {UB} ~~ ( A |_| {D} ) /\\ {I} ~~ {I} ) -> "
         f"( {UB} |_| {I} ) ~~ ( ( A |_| {D} ) |_| {I} ) )"),
        ("k", "syl2anc", "j6 r k0"),
        ("l0", "djuassen", "",
         f"|- ( ( A e. V /\\ {D} e. _V /\\ {I} e. _V ) -> "
         f"( ( A |_| {D} ) |_| {I} ) ~~ ( A |_| ( {D} |_| {I} ) ) )"),
        ("l", "syl3anc", "a d i l0"),
        ("m0", "inss1", "", f"|- {I} C_ A"),
        ("m1", "ssdisj", "",
         f"|- ( ( {I} C_ A /\\ ( A i^i {D} ) = (/) ) -> "
         f"( {I} i^i {D} ) = (/) )"),
        ("m2", "mp2an", "m0 j0 m1"),
        ("m3", "incom", "", f"|- ( {D} i^i {I} ) = ( {I} i^i {D} )"),
        ("m4", "eqtri", "m3 m2"),
        ("n0", "endjudisj", "",
         f"|- ( ( {D} e. _V /\\ {I} e. _V /\\ ( {D} i^i {I} ) = (/) ) -> "
         f"( {D} |_| {I} ) ~~ ( {D} u. {I} ) )"),
        ("n1", "mp3an3", "m4 n0"),
        ("n2", "syl2anc", "d i n1"),
        ("o1", "uncom", "", f"|- ( {D} u. {I} ) = ( {I} u. {D} )"),
        ("o2", "incom", "", f"|- {I} = ( B i^i A )"),
        ("o3", "uneq1i", "o2",
         f"|- ( {I} u. {D} ) = ( ( B i^i A ) u. {D} )"),
        ("o4", "inundif", "", f"|- ( ( B i^i A ) u. {D} ) = B"),
        ("o5", "3eqtri", "o1 o3 o4"),
        ("n3", "breqtrdi", "n2 o5"),
        ("q0", "enrefg", "", "|- ( A e. V -> A ~~ A )"),
        ("q", "syl", "a q0"),
        ("t0", "djuen", "",
         f"|- ( ( A ~~ A /\\ ( {D} |_| {I} ) ~~ B ) -> "
         f"( A |_| ( {D} |_| {I} ) ) ~~ ( A |_| B ) )"),
        ("t", "syl2anc", "q n3 t0"),
        ("u0", "entr", "",
         f"|- ( ( ( {UB} |_| {I} ) ~~ ( ( A |_| {D} ) |_| {I} ) /\\ "
         f"( ( A |_| {D} ) |_| {I} ) ~~ ( A |_| ( {D} |_| {I} ) ) ) -> "
         f"( {UB} |_| {I} ) ~~ ( A |_| ( {D} |_| {I} ) ) )"),
        ("u", "syl2anc", "k l u0"),
        ("v0", "entr", "",
         f"|- ( ( ( {UB} |_| {I} ) ~~ ( A |_| ( {D} |_| {I} ) ) /\\ "
         f"( A |_| ( {D} |_| {I} ) ) ~~ ( A |_| B ) ) -> "
         f"( {UB} |_| {I} ) ~~ ( A |_| B ) )"),
        ("qed", "syl2anc", "u t v0"),
    ],
)

P3 = "( A e. V /\\ B e. W /\\ -. B e. A )"
SN = "( A u. { B } )"
unsnendju = thm(
    "unsnendju", "Cardinal.mk__insert", CB,
    "Adding a new element to a set gives a set equinumerous to its disjoint "
    "union with ` 1o ` .  Compare ~ dju1en .",
    f"|- ( {P3} -> {SN} ~~ ( A |_| 1o ) )",
    [
        ("a", "simp1", "", f"|- ( {P3} -> A e. V )"),
        ("b", "simp2", "", f"|- ( {P3} -> B e. W )"),
        ("c", "simp3", "", f"|- ( {P3} -> -. B e. A )"),
        ("a0", "enrefg", "", "|- ( A e. V -> A ~~ A )"),
        ("a1", "syl", "a a0"),
        ("b0", "ensn1g", "", "|- ( B e. W -> { B } ~~ 1o )"),
        ("b1", "syl", "b b0"),
        ("b2", "ensymd", "b1"),
        ("c0", "disjsn", "", "|- ( ( A i^i { B } ) = (/) <-> -. B e. A )"),
        ("c1", "sylibr", "c c0"),
        ("e0", "djuenun", "",
         f"|- ( ( A ~~ A /\\ 1o ~~ {{ B }} /\\ ( A i^i {{ B }} ) = (/) ) -> "
         f"( A |_| 1o ) ~~ {SN} )"),
        ("e1", "syl3anc", "a1 b2 c1 e0"),
        ("qed", "ensymd", "e1"),
    ],
)

unsndomdju = thm(
    "unsndomdju", "Cardinal.mk__insert__le", CB,
    "Adding an element to a set gives a set dominated by its disjoint union "
    "with ` 1o ` .  See ~ unsnendju for equality.",
    f"|- ( {P} -> {SN} ~<_ ( A |_| 1o ) )",
    [
        ("a", "simpl", "", f"|- ( {P} -> A e. V )"),
        ("b", "simpr", "", f"|- ( {P} -> B e. W )"),
        ("s0", "snex", "", "|- { B } e. _V"),
        ("s1", "undjudom", "",
         f"|- ( ( A e. V /\\ {{ B }} e. _V ) -> {SN} ~<_ ( A |_| {{ B }} ) )"),
        ("s2", "mpan2", "s0 s1"),
        ("s3", "syl", "a s2"),
        ("a0", "enrefg", "", "|- ( A e. V -> A ~~ A )"),
        ("a1", "syl", "a a0"),
        ("b0", "ensn1g", "", "|- ( B e. W -> { B } ~~ 1o )"),
        ("b1", "syl", "b b0"),
        ("e0", "djuen", "",
         "|- ( ( A ~~ A /\\ { B } ~~ 1o ) -> "
         "( A |_| { B } ) ~~ ( A |_| 1o ) )"),
        ("e1", "syl2anc", "a1 b1 e0"),
        ("e2", "domentr", "",
         f"|- ( ( {SN} ~<_ ( A |_| {{ B }} ) /\\ "
         f"( A |_| {{ B }} ) ~~ ( A |_| 1o ) ) -> {SN} ~<_ ( A |_| 1o ) )"),
        ("qed", "syl2anc", "s3 e1 e2"),
    ],
)

PD = "( A e. V /\\ B C_ A )"
DA = "( A \\ B )"
difdjuen = thm(
    "difdjuen", "Cardinal.mk__sdiff__add__mk", CB,
    "The disjoint union of a difference with the removed subset is "
    "equinumerous to the original set.  Compare ~ endjudisj .",
    f"|- ( {PD} -> ( {DA} |_| B ) ~~ A )",
    [
        ("a", "simpl", "", f"|- ( {PD} -> A e. V )"),
        ("s", "simpr", "", f"|- ( {PD} -> B C_ A )"),
        ("d0", "difexg", "", f"|- ( A e. V -> {DA} e. _V )"),
        ("d", "syl", "a d0"),
        ("b0", "ssexg", "", "|- ( ( B C_ A /\\ A e. V ) -> B e. _V )"),
        ("b", "syl2anc", "s a b0"),
        ("j0", "disjdifr", "", f"|- ( {DA} i^i B ) = (/)"),
        ("j1", "endjudisj", "",
         f"|- ( ( {DA} e. _V /\\ B e. _V /\\ ( {DA} i^i B ) = (/) ) -> "
         f"( {DA} |_| B ) ~~ ( {DA} u. B ) )"),
        ("j2", "mp3an3", "j0 j1"),
        ("j3", "syl2anc", "d b j2"),
        ("u0", "undif1", "", f"|- ( {DA} u. B ) = ( A u. B )"),
        ("u1", "ssequn2", "", "|- ( B C_ A <-> ( A u. B ) = A )"),
        ("u2", "sylib", "s u1"),
        ("u3", "eqtrid", "u0 u2"),
        ("qed", "breqtrd", "j3 u3"),
    ],
)

PS = "( B e. V /\\ A C_ B )"
djudifen = thm(
    "djudifen", "Cardinal.mk__sum__compl", CB,
    "The disjoint union of a subset and its complement is equinumerous to "
    "the whole set.  Compare ~ difdjuen .",
    f"|- ( {PS} -> ( A |_| {D} ) ~~ B )",
    [
        ("b", "simpl", "", f"|- ( {PS} -> B e. V )"),
        ("s", "simpr", "", f"|- ( {PS} -> A C_ B )"),
        ("d0", "difexg", "", f"|- ( B e. V -> {D} e. _V )"),
        ("d", "syl", "b d0"),
        ("a0", "ssexg", "", "|- ( ( A C_ B /\\ B e. V ) -> A e. _V )"),
        ("a", "syl2anc", "s b a0"),
        ("j0", "disjdif", "", f"|- ( A i^i {D} ) = (/)"),
        ("j1", "endjudisj", "",
         f"|- ( ( A e. _V /\\ {D} e. _V /\\ ( A i^i {D} ) = (/) ) -> "
         f"( A |_| {D} ) ~~ ( A u. {D} ) )"),
        ("j2", "mp3an3", "j0 j1"),
        ("j3", "syl2anc", "a d j2"),
        ("u0", "undif", "", f"|- ( A C_ B <-> ( A u. {D} ) = B )"),
        ("u1", "sylib", "s u0"),
        ("qed", "breqtrd", "j3 u1"),
    ],
)

UD = f"( {DA} u. B )"
domdifdju = thm(
    "domdifdju", "Cardinal.le__mk__sdiff__add__mk", CB,
    "A set is dominated by the disjoint union of its difference with "
    "another set and that other set.  Compare ~ difdjuen .",
    f"|- ( {P} -> A ~<_ ( {DA} |_| B ) )",
    [
        ("a", "simpl", "", f"|- ( {P} -> A e. V )"),
        ("b", "simpr", "", f"|- ( {P} -> B e. W )"),
        ("d0", "difexg", "", f"|- ( A e. V -> {DA} e. _V )"),
        ("d", "syl", "a d0"),
        ("s0", "ssun1", "", "|- A C_ ( A u. B )"),
        ("s1", "undif1", "", f"|- {UD} = ( A u. B )"),
        ("s2", "sseqtrri", "s0 s1"),
        ("v0", "unexg", "",
         f"|- ( ( {DA} e. _V /\\ B e. W ) -> {UD} e. _V )"),
        ("v", "syl2anc", "d b v0"),
        ("w0", "ssdomg", "",
         f"|- ( {UD} e. _V -> ( A C_ {UD} -> A ~<_ {UD} ) )"),
        ("w1", "mpi", "s2 w0"),
        ("w", "syl", "v w1"),
        ("x0", "undjudom", "",
         f"|- ( ( {DA} e. _V /\\ B e. W ) -> {UD} ~<_ ( {DA} |_| B ) )"),
        ("x", "syl2anc", "d b x0"),
        ("y0", "domtr", "",
         f"|- ( ( A ~<_ {UD} /\\ {UD} ~<_ ( {DA} |_| B ) ) -> "
         f"A ~<_ ( {DA} |_| B ) )"),
        ("qed", "syl2anc", "w x y0"),
    ],
)

PF = "( F : A -1-1-> B /\\ C C_ ran F /\\ C e. V )"
CI = "( `' F \" C )"
f1cnvimaen = thm(
    "f1cnvimaen", "Cardinal.mk__preimage__of__injective__of__subset__range",
    CB,
    "The preimage of a subset of the range of a one-to-one function is "
    "equinumerous to it.  Compare ~ f1imaeng .",
    f"|- ( {PF} -> {CI} ~~ C )",
    [
        ("f", "simp1", "", f"|- ( {PF} -> F : A -1-1-> B )"),
        ("s", "simp2", "", f"|- ( {PF} -> C C_ ran F )"),
        ("c", "simp3", "", f"|- ( {PF} -> C e. V )"),
        ("g0", "f1f1orn", "",
         "|- ( F : A -1-1-> B -> F : A -1-1-onto-> ran F )"),
        ("g1", "f1ocnv", "",
         "|- ( F : A -1-1-onto-> ran F -> `' F : ran F -1-1-onto-> A )"),
        ("g2", "f1of1", "",
         "|- ( `' F : ran F -1-1-onto-> A -> `' F : ran F -1-1-> A )"),
        ("g3", "3syl", "g0 g1 g2"),
        ("g", "syl", "f g3"),
        ("h0", "f1imaeng", "",
         f"|- ( ( `' F : ran F -1-1-> A /\\ C C_ ran F /\\ C e. V ) -> "
         f"{CI} ~~ C )"),
        ("qed", "syl3anc", "g s c h0"),
    ],
)

PO = "( F : A -1-1-onto-> B /\\ C C_ B /\\ C e. V )"
f1ocnvimaen = thm(
    "f1ocnvimaen", "Cardinal.mk__preimage__equiv", CB,
    "The preimage of a subset of the codomain of a one-to-one onto function "
    "is equinumerous to it.  Compare ~ f1cnvimaen .",
    f"|- ( {PO} -> {CI} ~~ C )",
    [
        ("f", "simp1", "", f"|- ( {PO} -> F : A -1-1-onto-> B )"),
        ("s", "simp2", "", f"|- ( {PO} -> C C_ B )"),
        ("c", "simp3", "", f"|- ( {PO} -> C e. V )"),
        ("g0", "f1ocnv", "",
         "|- ( F : A -1-1-onto-> B -> `' F : B -1-1-onto-> A )"),
        ("g1", "f1of1", "",
         "|- ( `' F : B -1-1-onto-> A -> `' F : B -1-1-> A )"),
        ("g", "syl", "f g0"),
        ("g2", "syl", "g g1"),
        ("h0", "f1imaeng", "",
         f"|- ( ( `' F : B -1-1-> A /\\ C C_ B /\\ C e. V ) -> "
         f"{CI} ~~ C )"),
        ("qed", "syl3anc", "g2 s c h0"),
    ],
)

PI = "( F : A -1-1-> B /\\ C e. V )"
RC = "( ran F i^i C )"
f1cnvimadom = thm(
    "f1cnvimadom", "Cardinal.mk__preimage__of__injective", CB,
    "The preimage of a set under a one-to-one function is dominated by the "
    "set.  Compare ~ f1cnvimaen .",
    f"|- ( {PI} -> {CI} ~<_ C )",
    [
        ("f", "simpl", "", f"|- ( {PI} -> F : A -1-1-> B )"),
        ("c", "simpr", "", f"|- ( {PI} -> C e. V )"),
        ("u0", "f1fun", "", "|- ( F : A -1-1-> B -> Fun F )"),
        ("u", "syl", "f u0"),
        ("e0", "cnvimainrn", "",
         f"|- ( Fun F -> ( `' F \" {RC} ) = {CI} )"),
        ("e", "syl", "u e0"),
        ("i0", "inex2g", "", f"|- ( C e. V -> {RC} e. _V )"),
        ("i", "syl", "c i0"),
        ("s0", "inss1", "", f"|- {RC} C_ ran F"),
        ("n0", "f1cnvimaen", "",
         f"|- ( ( F : A -1-1-> B /\\ {RC} C_ ran F /\\ {RC} e. _V ) -> "
         f"( `' F \" {RC} ) ~~ {RC} )"),
        ("n1", "mp3an2", "s0 n0"),
        ("n", "syl2anc", "f i n1"),
        ("m", "eqbrtrrd", "e n"),
        ("t0", "inss2", "", f"|- {RC} C_ C"),
        ("t1", "ssdomg", "",
         f"|- ( C e. V -> ( {RC} C_ C -> {RC} ~<_ C ) )"),
        ("t2", "mpi", "t0 t1"),
        ("t", "syl", "c t2"),
        ("w0", "endomtr", "",
         f"|- ( ( {CI} ~~ {RC} /\\ {RC} ~<_ C ) -> {CI} ~<_ C )"),
        ("qed", "syl2anc", "m t w0"),
    ],
)

PC = "( A e. V /\\ 1o ~< B )"
canthmap = thm(
    "canthmap", "Cardinal.cantor'", CB,
    "A set is strictly dominated by the set of functions from it to any set "
    "with at least two elements.  Generalizes ~ canth2g .",
    f"|- ( {PC} -> A ~< ( B ^m A ) )",
    [
        ("a", "simpl", "", f"|- ( {PC} -> A e. V )"),
        ("b", "simpr", "", f"|- ( {PC} -> 1o ~< B )"),
        ("c0", "canth2g", "", "|- ( A e. V -> A ~< ~P A )"),
        ("c", "syl", "a c0"),
        ("p0", "pw2eng", "", "|- ( A e. V -> ~P A ~~ ( 2o ^m A ) )"),
        ("p", "syl", "a p0"),
        ("q0", "sdomentr", "",
         "|- ( ( A ~< ~P A /\\ ~P A ~~ ( 2o ^m A ) ) -> A ~< ( 2o ^m A ) )"),
        ("q", "syl2anc", "c p q0"),
        ("t0", "1sdom2dom", "", "|- ( 1o ~< B <-> 2o ~<_ B )"),
        ("t", "sylib", "b t0"),
        ("m0", "mapdom1", "",
         "|- ( 2o ~<_ B -> ( 2o ^m A ) ~<_ ( B ^m A ) )"),
        ("m", "syl", "t m0"),
        ("r0", "sdomdomtr", "",
         "|- ( ( A ~< ( 2o ^m A ) /\\ ( 2o ^m A ) ~<_ ( B ^m A ) ) -> "
         "A ~< ( B ^m A ) )"),
        ("qed", "syl2anc", "q m r0"),
    ],
)

M0 = "( (/) ^m A )"
map0dom1 = thm(
    "map0dom1", "Cardinal.zero__power__le", CO,
    "The set of functions into the empty set is dominated by ` 1o ` .  "
    "Compare ~ map0b and ~ map0e .",
    f"|- {M0} ~<_ 1o",
    [
        ("s1", "elmapi", "", f"|- ( x e. {M0} -> x : A --> (/) )"),
        ("s2", "f00", "",
         "|- ( x : A --> (/) <-> ( x = (/) /\\ A = (/) ) )"),
        ("s3", "sylib", "s1 s2"),
        ("s4", "simpld", "s3"),
        ("s5", "velsn", "", "|- ( x e. { (/) } <-> x = (/) )"),
        ("s6", "sylibr", "s4 s5"),
        ("s7", "df1o2", "", "|- 1o = { (/) }"),
        ("s8", "eleqtrrdi", "s6 s7"),
        ("s9", "ssriv", "s8", f"|- {M0} C_ 1o"),
        ("t0", "1oex", "", "|- 1o e. _V"),
        ("t1", "ssdomg", "",
         f"|- ( 1o e. _V -> ( {M0} C_ 1o -> {M0} ~<_ 1o ) )"),
        ("qed", "mp2", "t0 s9 t1"),
    ],
    dv=["$d x A $."],
)

PP = "( (/) ~< A /\\ B e. V )"
MA = "( A ^m B )"
sdom0map = thm(
    "0sdommap", "Cardinal.power__pos", CO,
    "A set of functions into a nonempty set is nonempty.  Compare "
    "~ map0g .",
    f"|- ( {PP} -> (/) ~< {MA} )",
    [
        ("a", "simpl", "", f"|- ( {PP} -> (/) ~< A )"),
        ("b", "simpr", "", f"|- ( {PP} -> B e. V )"),
        ("r0", "relsdom", "", "|- Rel ~<"),
        ("r1", "brrelex2i", "r0", "|- ( (/) ~< A -> A e. _V )"),
        ("v", "syl", "a r1"),
        ("n0", "0sdomg", "",
         "|- ( A e. _V -> ( (/) ~< A <-> A =/= (/) ) )"),
        ("n1", "syl", "v n0"),
        ("n", "mpbid", "a n1"),
        ("m0", "map0g", "",
         f"|- ( ( A e. _V /\\ B e. V ) -> ( {MA} = (/) <-> "
         "( A = (/) /\\ B =/= (/) ) ) )"),
        ("m1", "syl2anc", "v b m0"),
        ("m2", "biimpd", "m1"),
        ("m3", "simpl", "",
         "|- ( ( A = (/) /\\ B =/= (/) ) -> A = (/) )"),
        ("m4", "syl6", "m2 m3"),
        ("m5", "necon3d", "m4"),
        ("m", "mpd", "n m5"),
        ("o0", "ovex", "", f"|- {MA} e. _V"),
        ("o1", "0sdomg", "",
         f"|- ( {MA} e. _V -> ( (/) ~< {MA} <-> {MA} =/= (/) ) )"),
        ("o2", "ax-mp", "o0 o1"),
        ("qed", "sylibr", "m o2"),
    ],
)

ALL = [
    unindjuen, unsnendju, unsndomdju, difdjuen, djudifen, domdifdju,
    f1cnvimaen, f1ocnvimaen, f1cnvimadom, canthmap, map0dom1, sdom0map,
]
