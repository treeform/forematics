"""Lebesgue measure on the reals and measurable functions, from Mathlib."""
AUTHOR = "opus"
LEB = "Mathlib.MeasureTheory.Measure.Lebesgue.Basic"
DEFS = "Mathlib.MeasureTheory.MeasurableSpace.Defs"
NSC = "Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass"
OMB = "Mathlib.MeasureTheory.OuterMeasure.Basic"
BOR = "Mathlib.MeasureTheory.Constructions.BorelSpace.Basic"
BORO = "Mathlib.MeasureTheory.Constructions.BorelSpace.Order"
CONS = "Mathlib.MeasureTheory.MeasurableSpace.Constructions"
ARI = "Mathlib.MeasureTheory.Group.Arithmetic"

R = "( topGen ` ran (,) )"
CL = f"( Clsd ` {R} )"


def mv(s):
    """Returns the closed instance of mblvol for the set s."""
    return f"|- ( {s} e. dom vol -> ( vol ` {s} ) = ( vol* ` {s} ) )"


volre = dict(
    label="volre", lean="Real.volume__univ", module=LEB,
    text="The Lebesgue measure of the real line is infinite.  The outer "
    "measure version is ~ ovolre .",
    hyps=[],
    concl="|- ( vol ` RR ) = +oo",
    steps=[
        ("rb", "rembl", ""),
        ("m0", "mblvol", "", mv("RR")),
        ("m", "ax-mp", "rb m0"),
        ("o", "ovolre", ""),
        ("qed", "eqtri", "m o"),
    ],
)

J = "( A [,) +oo )"
volicopnf = dict(
    label="volicopnf", lean="Real.volume__Ici", module=LEB,
    text="The Lebesgue measure of a closed interval unbounded above is "
    "infinite.  The outer measure version is ~ ovolicopnf .",
    hyps=[],
    concl=f"|- ( A e. RR -> ( vol ` {J} ) = +oo )",
    steps=[
        ("b", "icombl1", "", f"|- ( A e. RR -> {J} e. dom vol )"),
        ("m0", "mblvol", "", mv(J)),
        ("m", "syl", "b m0"),
        ("o", "ovolicopnf", "", f"|- ( A e. RR -> ( vol* ` {J} ) = +oo )"),
        ("qed", "eqtrd", "m o"),
    ],
)

I = "( A (,) +oo )"
J1 = "( ( A + 1 ) [,) +oo )"
OI = f"( vol* ` {I} )"
volioopnf = dict(
    label="volioopnf", lean="Real.volume__Ioi", module=LEB,
    text="The Lebesgue measure of an open interval unbounded above is "
    "infinite.  The proof compares it with ~ ovolicopnf .",
    hyps=[],
    concl=f"|- ( A e. RR -> ( vol ` {I} ) = +oo )",
    steps=[
        ("a1", "peano2re", "", "|- ( A e. RR -> ( A + 1 ) e. RR )"),
        ("ax", "rexr", "", "|- ( A e. RR -> A e. RR* )"),
        ("p0", "pnfxr", ""),
        ("p", "a1i", "p0", "|- ( A e. RR -> +oo e. RR* )"),
        ("lt", "ltp1", "", "|- ( A e. RR -> A < ( A + 1 ) )"),
        ("pl0", "pnfge", "", "|- ( +oo e. RR* -> +oo <_ +oo )"),
        ("pl", "syl", "p pl0"),
        ("ss0", "icossioo", "",
         f"|- ( ( ( A e. RR* /\\ +oo e. RR* ) /\\ "
         f"( A < ( A + 1 ) /\\ +oo <_ +oo ) ) -> {J1} C_ {I} )"),
        ("ss", "syl22anc", "ax p lt pl ss0"),
        ("re0", "ioossre", "", f"|- {I} C_ RR"),
        ("re", "a1i", "re0", f"|- ( A e. RR -> {I} C_ RR )"),
        ("os0", "ovolss", "",
         f"|- ( ( {J1} C_ {I} /\\ {I} C_ RR ) -> "
         f"( vol* ` {J1} ) <_ {OI} )"),
        ("os", "syl2anc", "ss re os0"),
        ("oi0", "ovolicopnf", "",
         f"|- ( ( A + 1 ) e. RR -> ( vol* ` {J1} ) = +oo )"),
        ("oi", "syl", "a1 oi0"),
        ("ge", "eqbrtrrd", "oi os"),
        ("cl0", "ovolcl", "", f"|- ( {I} C_ RR -> {OI} e. RR* )"),
        ("cl", "syl", "re cl0"),
        ("xg0", "xgepnf", "",
         f"|- ( {OI} e. RR* -> ( +oo <_ {OI} <-> {OI} = +oo ) )"),
        ("xg", "syl", "cl xg0"),
        ("ov", "mpbid", "ge xg"),
        ("mb0", "ioombl1", "", f"|- ( A e. RR* -> {I} e. dom vol )"),
        ("mb", "syl", "ax mb0"),
        ("mv0", "mblvol", "", mv(I)),
        ("mv", "syl", "mb mv0"),
        ("qed", "eqtrd", "mv ov"),
    ],
)

IM = "( -oo (,) A )"
X = f"( vol* ` {IM} )"
X1 = f"( {X} + 1 )"
L = f"( A - {X1} )"
C = f"( A e. RR /\\ {X} e. RR )"
volioomnf = dict(
    label="volioomnf", lean="Real.volume__Iio", module=LEB,
    text="The Lebesgue measure of an open interval unbounded below is "
    "infinite.  If its outer measure were a real number ` X ` , it would "
    "contain an interval of length ` X + 1 ` .",
    hyps=[],
    concl=f"|- ( A e. RR -> ( vol ` {IM} ) = +oo )",
    steps=[
        ("re", "ioossre", "", f"|- {IM} C_ RR"),
        ("g0", "ovolge0", "", f"|- ( {IM} C_ RR -> 0 <_ {X} )"),
        ("g", "ax-mp", "re g0"),
        ("cl0", "ovolcl", "", f"|- ( {IM} C_ RR -> {X} e. RR* )"),
        ("cl", "ax-mp", "re cl0"),
        ("a", "simpl", "", f"|- ( {C} -> A e. RR )"),
        ("x", "simpr", "", f"|- ( {C} -> {X} e. RR )"),
        ("x10", "peano2re", "", f"|- ( {X} e. RR -> {X1} e. RR )"),
        ("x1", "syl", "x x10"),
        ("l", "resubcld", "a x1"),
        ("xl", "ltp1d", "x"),
        ("g1", "a1i", "g", f"|- ( {C} -> 0 <_ {X} )"),
        ("z", "0red", "", f"|- ( {C} -> 0 e. RR )"),
        ("p1", "lelttrd", "z x x1 g1 xl"),
        ("sp0", "ltsubposd", "x1 a"),
        ("sp", "mpbid", "p1 sp0"),
        ("la", "ltled", "l a sp"),
        ("oo0", "ovolioo", "",
         f"|- ( ( {L} e. RR /\\ A e. RR /\\ {L} <_ A ) -> "
         f"( vol* ` ( {L} (,) A ) ) = ( A - {L} ) )"),
        ("oo", "syl3anc", "l a la oo0"),
        ("ac", "recnd", "a"),
        ("xc", "recnd", "x1"),
        ("nc", "nncand", "ac xc"),
        ("ov", "eqtrd", "oo nc"),
        ("mx0", "mnfxr", ""),
        ("mx", "a1i", "mx0", f"|- ( {C} -> -oo e. RR* )"),
        ("ar", "rexrd", "a"),
        ("lr", "rexrd", "l"),
        ("ml0", "mnfle", "", f"|- ( {L} e. RR* -> -oo <_ {L} )"),
        ("ml", "syl", "lr ml0"),
        ("aa", "leidd", "a"),
        ("ss0", "ioossioo", "",
         f"|- ( ( ( -oo e. RR* /\\ A e. RR* ) /\\ "
         f"( -oo <_ {L} /\\ A <_ A ) ) -> ( {L} (,) A ) C_ {IM} )"),
        ("ss", "syl22anc", "mx ar ml aa ss0"),
        ("re1", "a1i", "re", f"|- ( {C} -> {IM} C_ RR )"),
        ("os0", "ovolss", "",
         f"|- ( ( ( {L} (,) A ) C_ {IM} /\\ {IM} C_ RR ) -> "
         f"( vol* ` ( {L} (,) A ) ) <_ {X} )"),
        ("os", "syl2anc", "ss re1 os0"),
        ("le", "eqbrtrrd", "ov os"),
        ("nl0", "ltnled", "x x1"),
        ("nl", "mpbid", "xl nl0"),
        ("nr", "pm2.65da", "le nl"),
        ("e0", "elxrge0", "",
         f"|- ( {X} e. ( 0 [,] +oo ) <-> ( {X} e. RR* /\\ 0 <_ {X} ) )"),
        ("e", "mpbir2an", "cl g e0"),
        ("e1", "a1i", "e", f"|- ( A e. RR -> {X} e. ( 0 [,] +oo ) )"),
        ("pn0", "xrge0nre", "",
         f"|- ( ( {X} e. ( 0 [,] +oo ) /\\ -. {X} e. RR ) -> {X} = +oo )"),
        ("pn", "syl2anc", "e1 nr pn0"),
        ("ib", "ioombl", "", f"|- {IM} e. dom vol"),
        ("mv0", "mblvol", "", mv(IM)),
        ("mv", "ax-mp", "ib mv0"),
        ("qed", "eqtrid", "mv pn"),
    ],
)

cldmbl = dict(
    label="cldmbl", lean="IsClosed.measurableSet", module=BOR,
    text="A closed subset of the real numbers is Lebesgue measurable.  "
    "Compare ~ opnmbl .",
    hyps=[],
    concl=f"|- ( A e. {CL} -> A e. dom vol )",
    steps=[
        ("u", "uniretop", ""),
        ("s", "cldss", "u", f"|- ( A e. {CL} -> A C_ RR )"),
        ("o", "cldopn", "u", f"|- ( A e. {CL} -> ( RR \\ A ) e. {R} )"),
        ("om0", "opnmbl", "",
         f"|- ( ( RR \\ A ) e. {R} -> ( RR \\ A ) e. dom vol )"),
        ("om", "syl", "o om0"),
        ("cm0", "cmmbl", "",
         "|- ( ( RR \\ A ) e. dom vol -> ( RR \\ ( RR \\ A ) ) e. dom vol )"),
        ("cm", "syl", "om cm0"),
        ("d0", "dfss4", "", "|- ( A C_ RR <-> ( RR \\ ( RR \\ A ) ) = A )"),
        ("d", "sylib", "s d0"),
        ("qed", "eqeltrrd", "d cm"),
    ],
)

IC = "( -oo (,] A )"
voliocmnf = dict(
    label="voliocmnf", lean="Real.volume__Iic", module=LEB,
    text="The Lebesgue measure of a closed interval unbounded below is "
    "infinite.  The proof uses ~ volioomnf .",
    hyps=[],
    concl=f"|- ( A e. RR -> ( vol ` {IC} ) = +oo )",
    steps=[
        ("cd", "iocmnfcld", "", f"|- ( A e. RR -> {IC} e. {CL} )"),
        ("km0", "cldmbl", "", f"|- ( {IC} e. {CL} -> {IC} e. dom vol )"),
        ("km", "syl", "cd km0"),
        ("ib0", "ioombl", "", f"|- {IM} e. dom vol"),
        ("ib", "a1i", "ib0", f"|- ( A e. RR -> {IM} e. dom vol )"),
        ("mx0", "mnfxr", ""),
        ("mx", "a1i", "mx0", "|- ( A e. RR -> -oo e. RR* )"),
        ("ar", "rexr", "", "|- ( A e. RR -> A e. RR* )"),
        ("du0", "iocdifub", "",
         f"|- ( ( -oo e. RR* /\\ A e. RR* ) -> ( {IC} \\ {{ A }} ) = {IM} )"),
        ("du", "syl2anc", "mx ar du0"),
        ("ds0", "difss", "", f"|- ( {IC} \\ {{ A }} ) C_ {IC}"),
        ("ds", "a1i", "ds0", f"|- ( A e. RR -> ( {IC} \\ {{ A }} ) C_ {IC} )"),
        ("sb", "eqsstrrd", "du ds"),
        ("vs0", "volss", "",
         f"|- ( ( {IM} e. dom vol /\\ {IC} e. dom vol /\\ {IM} C_ {IC} ) -> "
         f"( vol ` {IM} ) <_ ( vol ` {IC} ) )"),
        ("vs", "syl3anc", "ib km sb vs0"),
        ("vi", "volioomnf", "", f"|- ( A e. RR -> ( vol ` {IM} ) = +oo )"),
        ("ge", "eqbrtrrd", "vi vs"),
        ("ks0", "mblss", "", f"|- ( {IC} e. dom vol -> {IC} C_ RR )"),
        ("ks", "syl", "km ks0"),
        ("mv0", "mblvol", "", mv(IC)),
        ("mv", "syl", "km mv0"),
        ("oc0", "ovolcl", "", f"|- ( {IC} C_ RR -> ( vol* ` {IC} ) e. RR* )"),
        ("oc", "syl", "ks oc0"),
        ("vc", "eqeltrd", "mv oc"),
        ("xg0", "xgepnf", "",
         f"|- ( ( vol ` {IC} ) e. RR* -> ( +oo <_ ( vol ` {IC} ) <-> "
         f"( vol ` {IC} ) = +oo ) )"),
        ("xg", "syl", "vc xg0"),
        ("qed", "mpbid", "ge xg"),
    ],
)

AB = "( A e. dom vol /\\ B e. dom vol )"
symdifmbl = dict(
    label="symdifmbl", lean="MeasurableSet.symmDiff", module=DEFS,
    text="The symmetric difference of two measurable sets is measurable.",
    hyps=[],
    concl=f"|- ( {AB} -> ( A /_\\ B ) e. dom vol )",
    steps=[
        ("d1", "difmbl", "", f"|- ( {AB} -> ( A \\ B ) e. dom vol )"),
        ("d20", "difmbl", "",
         "|- ( ( B e. dom vol /\\ A e. dom vol ) -> ( B \\ A ) e. dom vol )"),
        ("d2", "ancoms", "d20"),
        ("u0", "unmbl", "",
         "|- ( ( ( A \\ B ) e. dom vol /\\ ( B \\ A ) e. dom vol ) -> "
         "( ( A \\ B ) u. ( B \\ A ) ) e. dom vol )"),
        ("u", "syl2anc", "d1 d2 u0"),
        ("df", "df-symdif", "",
         "|- ( A /_\\ B ) = ( ( A \\ B ) u. ( B \\ A ) )"),
        ("qed", "eqeltrid", "df u"),
    ],
)

PC = "( A C_ RR /\\ A ~<_ NN )"
NUL = "|- ( ( A C_ RR /\\ ( vol* ` A ) = 0 ) -> A e. dom vol )"
ctbmbl = dict(
    label="ctbmbl", lean="Set.Countable.measurableSet", module=DEFS,
    text="A countable set of real numbers is Lebesgue measurable.",
    hyps=[],
    concl=f"|- ( {PC} -> A e. dom vol )",
    steps=[
        ("s", "simpl", "", f"|- ( {PC} -> A C_ RR )"),
        ("o", "ovolctb2", "", f"|- ( {PC} -> ( vol* ` A ) = 0 )"),
        ("n", "nulmbl", "", NUL),
        ("qed", "syl2anc", "s o n"),
    ],
)

volctb = dict(
    label="volctb", lean="Set.Countable.measure__zero", module=NSC,
    text="A countable set of real numbers has Lebesgue measure zero.  The "
    "outer measure version is ~ ovolctb2 .",
    hyps=[],
    concl=f"|- ( {PC} -> ( vol ` A ) = 0 )",
    steps=[
        ("m", "ctbmbl", "", f"|- ( {PC} -> A e. dom vol )"),
        ("v0", "mblvol", "", mv("A")),
        ("v", "syl", "m v0"),
        ("o", "ovolctb2", "", f"|- ( {PC} -> ( vol* ` A ) = 0 )"),
        ("qed", "eqtrd", "v o"),
    ],
)

PF = "( A e. Fin /\\ A C_ RR )"
finmbl = dict(
    label="finmbl", lean="Set.Finite.measurableSet", module=DEFS,
    text="A finite set of real numbers is Lebesgue measurable.",
    hyps=[],
    concl=f"|- ( {PF} -> A e. dom vol )",
    steps=[
        ("s", "simpr", "", f"|- ( {PF} -> A C_ RR )"),
        ("o", "ovolfi", "", f"|- ( {PF} -> ( vol* ` A ) = 0 )"),
        ("n", "nulmbl", "", NUL),
        ("qed", "syl2anc", "s o n"),
    ],
)

volfi = dict(
    label="volfi", lean="Set.Finite.measure__zero", module=NSC,
    text="A finite set of real numbers has Lebesgue measure zero.  The "
    "outer measure version is ~ ovolfi .",
    hyps=[],
    concl=f"|- ( {PF} -> ( vol ` A ) = 0 )",
    steps=[
        ("m", "finmbl", "", f"|- ( {PF} -> A e. dom vol )"),
        ("v0", "mblvol", "", mv("A")),
        ("v", "syl", "m v0"),
        ("o", "ovolfi", "", f"|- ( {PF} -> ( vol* ` A ) = 0 )"),
        ("qed", "eqtrd", "v o"),
    ],
)

P = "( A C_ RR /\\ B C_ RR )"
U = "( A u. B )"
Z = f"( vol* ` {U} ) = 0"
ZA = "( vol* ` A ) = 0"
ZB = "( vol* ` B ) = 0"
C1 = f"( {P} /\\ {Z} )"
C2 = f"( {P} /\\ ( {ZA} /\\ {ZB} ) )"
ovolunnulb = dict(
    label="ovolunnulb", lean="measure__union__null__iff", module=OMB,
    text="The union of two sets of real numbers is a null set exactly when "
    "both are null sets.  Compare ~ ovolunnul .",
    hyps=[],
    concl=f"|- ( {P} -> ( {Z} <-> ( {ZA} /\\ {ZB} ) ) )",
    steps=[
        ("pa", "simpl", "", f"|- ( {P} -> A C_ RR )"),
        ("pb", "simpr", "", f"|- ( {P} -> B C_ RR )"),
        ("pu", "unssd", "pa pb"),
        ("cu", "adantr", "pu", f"|- ( {C1} -> {U} C_ RR )"),
        ("cz", "simpr", "", f"|- ( {C1} -> {Z} )"),
        ("s10", "ssun1", "", f"|- A C_ {U}"),
        ("s1", "a1i", "s10", f"|- ( {C1} -> A C_ {U} )"),
        ("n10", "ovolssnul", "",
         f"|- ( ( A C_ {U} /\\ {U} C_ RR /\\ {Z} ) -> {ZA} )"),
        ("n1", "syl3anc", "s1 cu cz n10"),
        ("s20", "ssun2", "", f"|- B C_ {U}"),
        ("s2", "a1i", "s20", f"|- ( {C1} -> B C_ {U} )"),
        ("n20", "ovolssnul", "",
         f"|- ( ( B C_ {U} /\\ {U} C_ RR /\\ {Z} ) -> {ZB} )"),
        ("n2", "syl3anc", "s2 cu cz n20"),
        ("fw", "jca", "n1 n2"),
        ("ba", "simpll", "", f"|- ( {C2} -> A C_ RR )"),
        ("bb", "simplr", "", f"|- ( {C2} -> B C_ RR )"),
        ("bza", "simprl", "", f"|- ( {C2} -> {ZA} )"),
        ("bzb", "simprr", "", f"|- ( {C2} -> {ZB} )"),
        ("un0", "ovolunnul", "",
         f"|- ( ( A C_ RR /\\ B C_ RR /\\ {ZB} ) -> "
         f"( vol* ` {U} ) = ( vol* ` A ) )"),
        ("un", "syl3anc", "ba bb bzb un0"),
        ("bw", "eqtrd", "un bza"),
        ("qed", "impbida", "fw bw"),
    ],
)

P3 = "( A C_ RR /\\ B C_ RR /\\ ( vol* ` B ) = 0 )"
D = "( A \\ B )"
E = f"( {D} u. B )"
ovoldifnul = dict(
    label="ovoldifnul", lean="measure__sdiff__null", module=OMB,
    text="Removing a null set does not change the outer measure of a set of "
    "real numbers.  Compare ~ ovolunnul .",
    hyps=[],
    concl=f"|- ( {P3} -> ( vol* ` {D} ) = ( vol* ` A ) )",
    steps=[
        ("pa", "simp1", "", f"|- ( {P3} -> A C_ RR )"),
        ("pb", "simp2", "", f"|- ( {P3} -> B C_ RR )"),
        ("pz", "simp3", "", f"|- ( {P3} -> ( vol* ` B ) = 0 )"),
        ("ds0", "difss", "", f"|- {D} C_ A"),
        ("ds", "a1i", "ds0", f"|- ( {P3} -> {D} C_ A )"),
        ("l10", "ovolss", "",
         f"|- ( ( {D} C_ A /\\ A C_ RR ) -> "
         f"( vol* ` {D} ) <_ ( vol* ` A ) )"),
        ("l1", "syl2anc", "ds pa l10"),
        ("dr", "ssdifssd", "pa", f"|- ( {P3} -> {D} C_ RR )"),
        ("er", "unssd", "dr pb"),
        ("ud", "undif1", "", f"|- {E} = ( A u. B )"),
        ("s1", "ssun1", "", "|- A C_ ( A u. B )"),
        ("ae0", "sseqtrri", "s1 ud"),
        ("ae", "a1i", "ae0", f"|- ( {P3} -> A C_ {E} )"),
        ("l20", "ovolss", "",
         f"|- ( ( A C_ {E} /\\ {E} C_ RR ) -> "
         f"( vol* ` A ) <_ ( vol* ` {E} ) )"),
        ("l2", "syl2anc", "ae er l20"),
        ("un0", "ovolunnul", "",
         f"|- ( ( {D} C_ RR /\\ B C_ RR /\\ ( vol* ` B ) = 0 ) -> "
         f"( vol* ` {E} ) = ( vol* ` {D} ) )"),
        ("un", "syl3anc", "dr pb pz un0"),
        ("l3", "breqtrd", "l2 un"),
        ("c10", "ovolcl", "", f"|- ( {D} C_ RR -> ( vol* ` {D} ) e. RR* )"),
        ("c1", "syl", "dr c10"),
        ("c20", "ovolcl", "", "|- ( A C_ RR -> ( vol* ` A ) e. RR* )"),
        ("c2", "syl", "pa c20"),
        ("qed", "xrletrid", "c1 c2 l1 l3"),
    ],
)

FX = "( F ` x )"
GX = "( G ` x )"
MAX = f"if ( {FX} <_ {GX} , {GX} , {FX} )"
MIN = f"if ( {FX} <_ {GX} , {FX} , {GX} )"
K = f"( x e. A |-> {MAX} )"
PX = "( ph /\\ x e. A )"
mbfmin = dict(
    label="mbfmin", lean="Measurable.min", module=BORO,
    text="The minimum of two measurable functions is measurable.  It is "
    "their sum minus their maximum, see ~ mbfmax .",
    hyps=[
        ("1", "|- ( ph -> F : A --> RR )"),
        ("2", "|- ( ph -> F e. MblFn )"),
        ("3", "|- ( ph -> G : A --> RR )"),
        ("4", "|- ( ph -> G e. MblFn )"),
        ("5", f"|- H = ( x e. A |->\n      {MIN} )"),
    ],
    concl="|- ( ph -> H e. MblFn )",
    steps=[
        ("fd", "fdmd", "1"),
        ("md0", "mbfdm", "", "|- ( F e. MblFn -> dom F e. dom vol )"),
        ("md", "syl", "2 md0"),
        ("dm", "eqeltrrd", "fd md"),
        ("fx", "ffvelcdmda", "1", f"|- ( {PX} -> {FX} e. RR )"),
        ("gx", "ffvelcdmda", "3", f"|- ( {PX} -> {GX} e. RR )"),
        ("fe", "feqmptd", "1", f"|- ( ph -> F = ( x e. A |-> {FX} ) )"),
        ("ge", "feqmptd", "3", f"|- ( ph -> G = ( x e. A |-> {GX} ) )"),
        ("ad", "mbfadd", "2 4"),
        ("ke", "eqid", "", f"|- {K} = {K}"),
        ("mx", "mbfmax", "1 2 3 4 ke"),
        ("sb", "mbfsub", "ad mx"),
        ("o1", "offval2", "dm fx gx fe ge",
         f"|- ( ph -> ( F oF + G ) = ( x e. A |-> ( {FX} + {GX} ) ) )"),
        ("sx", "readdcld", "fx gx"),
        ("mxx", "ifcld", "gx fx", f"|- ( {PX} -> {MAX} e. RR )"),
        ("kk", "eqidd", "", f"|- ( ph -> {K} = {K} )"),
        ("o2", "offval2", "dm sx mxx o1 kk",
         f"|- ( ph -> ( ( F oF + G ) oF - {K} ) = "
         f"( x e. A |-> ( ( {FX} + {GX} ) - {MAX} ) ) )"),
        ("mnx", "ifcld", "fx gx", f"|- ( {PX} -> {MIN} e. RR )"),
        ("ma", "minaddmaxd", "fx gx"),
        ("sc", "recnd", "sx"),
        ("mc", "recnd", "mxx"),
        ("nc", "recnd", "mnx"),
        ("sa", "subadd2d", "sc mc nc"),
        ("pw", "mpbird", "ma sa"),
        ("mp", "mpteq2dva", "pw"),
        ("e3", "eqtrd", "o2 mp"),
        ("e4", "eqtr4di", "e3 5"),
        ("qed", "eqeltrrd", "e4 sb"),
    ],
    dvlines=["$d x A $.", "$d x F $.", "$d x G $.", "$d x ph $."],
)

mbfdivc = dict(
    label="mbfdivc", lean="Measurable.div__const", module=ARI,
    text="A measurable function divided by a nonzero constant is "
    "measurable.  Compare ~ mbfmulc2 .",
    hyps=[
        ("1", "|- ( ph -> C e. CC )"),
        ("2", "|- ( ph -> C =/= 0 )"),
        ("3", "|- ( ( ph /\\ x e. A ) -> B e. V )"),
        ("4", "|- ( ph -> ( x e. A |-> B ) e. MblFn )"),
    ],
    concl="|- ( ph -> ( x e. A |-> ( B / C ) ) e. MblFn )",
    steps=[
        ("rc", "reccld", "1 2"),
        ("mu", "mbfmulc2", "rc 3 4"),
        ("bc", "mbfmptcl", "4 3"),
        ("c1", "adantr", "1", f"|- ( {PX} -> C e. CC )"),
        ("c2", "adantr", "2", f"|- ( {PX} -> C =/= 0 )"),
        ("dv", "divrec2d", "bc c1 c2"),
        ("mp", "mpteq2dva", "dv"),
        ("qed", "eqeltrd", "mp mu"),
    ],
    dvlines=["$d x A $.", "$d x C $.", "$d x ph $."],
)

H1 = ("1", "|- ( ( ph /\\ x e. A ) -> B e. RR )")
H2 = ("2", "|- ( ( ph /\\ x e. A ) -> C e. RR )")
H3 = ("3", "|- ( ph -> ( x e. A |-> B ) e. MblFn )")
H4 = ("4", "|- ( ph -> ( x e. A |-> C ) e. MblFn )")
MB = "( x e. A |-> B )"
MC = "( x e. A |-> C )"
MD = "( x e. A |-> ( B - C ) )"
NEG = "( -oo (,) 0 )"
DV = ["$d x A $.", "$d x ph $."]

mbfltmbl = dict(
    label="mbfltmbl", lean="measurableSet__lt", module=BORO,
    text="The set where one measurable real function is less than another "
    "is measurable.",
    hyps=[H1, H2, H3, H4],
    concl="|- ( ph -> { x e. A | B < C } e. dom vol )",
    steps=[
        ("dm", "mbfdm2", "3 1"),
        ("sb", "mbfsub", "3 4"),
        ("e1", "eqidd", "", f"|- ( ph -> {MB} = {MB} )"),
        ("e2", "eqidd", "", f"|- ( ph -> {MC} = {MC} )"),
        ("of", "offval2", "dm 1 2 e1 e2",
         f"|- ( ph -> ( {MB} oF - {MC} ) = {MD} )"),
        ("hm", "eqeltrrd", "of sb"),
        ("dx", "resubcld", "1 2"),
        ("ff", "fmpttd", "dx"),
        ("im0", "mbfima", "",
         f"|- ( ( {MD} e. MblFn /\\ {MD} : A --> RR ) -> "
         f"( `' {MD} \" {NEG} ) e. dom vol )"),
        ("im", "syl2anc", "hm ff im0"),
        ("eqm", "eqid", "", f"|- {MD} = {MD}"),
        ("pre", "mptpreima", "eqm",
         f"|- ( `' {MD} \" {NEG} ) = {{ x e. A | ( B - C ) e. {NEG} }}"),
        ("zx", "0xr", ""),
        ("el0", "elioomnf", "",
         f"|- ( 0 e. RR* -> ( ( B - C ) e. {NEG} <-> "
         "( ( B - C ) e. RR /\\ ( B - C ) < 0 ) ) )"),
        ("el", "ax-mp", "zx el0"),
        ("ba", "biantrurd", "dx",
         f"|- ( {PX} -> ( ( B - C ) < 0 <-> "
         "( ( B - C ) e. RR /\\ ( B - C ) < 0 ) ) )"),
        ("b1", "bitr4id", "el ba"),
        ("lt", "sublt0d", "1 2"),
        ("b2", "bitrd", "b1 lt"),
        ("rb", "rabbidva", "b2"),
        ("eq", "eqtrid", "pre rb"),
        ("qed", "eqeltrrd", "eq im"),
    ],
    dvlines=DV,
)

mbflembl = dict(
    label="mbflembl", lean="measurableSet__le", module=BORO,
    text="The set where one measurable real function is less than or equal "
    "to another is measurable.  It is the complement of the set in "
    "~ mbfltmbl .",
    hyps=[H1, H2, H3, H4],
    concl="|- ( ph -> { x e. A | B <_ C } e. dom vol )",
    steps=[
        ("lt", "mbfltmbl", "2 1 4 3",
         "|- ( ph -> { x e. A | C < B } e. dom vol )"),
        ("dm", "mbfdm2", "3 1"),
        ("df0", "difmbl", "",
         "|- ( ( A e. dom vol /\\ { x e. A | C < B } e. dom vol ) -> "
         "( A \\ { x e. A | C < B } ) e. dom vol )"),
        ("df", "syl2anc", "dm lt df0"),
        ("nr", "notrab", "",
         "|- ( A \\ { x e. A | C < B } ) = { x e. A | -. C < B }"),
        ("ln", "lenltd", "1 2"),
        ("rb", "rabbidva", "ln"),
        ("eq", "eqtr4di", "rb nr"),
        ("qed", "eqeltrd", "eq df"),
    ],
    dvlines=DV,
)

mbfeqmbl = dict(
    label="mbfeqmbl", lean="measurableSet__eq__fun", module=CONS,
    text="The set where two measurable real functions agree is measurable.  "
    "It is the intersection of two sets from ~ mbflembl .",
    hyps=[H1, H2, H3, H4],
    concl="|- ( ph -> { x e. A | B = C } e. dom vol )",
    steps=[
        ("l1", "mbflembl", "1 2 3 4"),
        ("l2", "mbflembl", "2 1 4 3",
         "|- ( ph -> { x e. A | C <_ B } e. dom vol )"),
        ("in0", "inmbl", "",
         "|- ( ( { x e. A | B <_ C } e. dom vol /\\ "
         "{ x e. A | C <_ B } e. dom vol ) -> "
         "( { x e. A | B <_ C } i^i { x e. A | C <_ B } ) e. dom vol )"),
        ("in", "syl2anc", "l1 l2 in0"),
        ("ir", "inrab", "",
         "|- ( { x e. A | B <_ C } i^i { x e. A | C <_ B } ) = "
         "{ x e. A | ( B <_ C /\\ C <_ B ) }"),
        ("lt3", "letri3d", "1 2"),
        ("rb", "rabbidva", "lt3"),
        ("eq", "eqtr4di", "rb ir"),
        ("qed", "eqeltrd", "eq in"),
    ],
    dvlines=DV,
)

ALL = [volre, volicopnf, volioopnf, volioomnf, cldmbl, voliocmnf, symdifmbl,
       ctbmbl, volctb, finmbl, volfi, ovolunnulb, ovoldifnul, mbfmin,
       mbfdivc, mbfltmbl, mbflembl, mbfeqmbl]
