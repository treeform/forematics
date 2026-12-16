"""Finite products of complex numbers over filtered index sets, over set
differences, and over subsets.  Uses the helpers of agent_fsum.py."""
from agent_fsum import (
    AND, DV, DVR, DVX, HA, HB, HBR, HP, KA, PROD, R, RN, sg,
)

AUTHOR = "opus"
GBASIC = "Mathlib.Algebra.BigOperators.Group.Finset.Basic"
GPIECE = "Mathlib.Algebra.BigOperators.Group.Finset.Piecewise"
OZFIN = "Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset"

P = PROD
PAB = sg(P, "A", "B")
IR = f"if ( k e. {R} , B , 1 )"
RA = f"( ph {AND} k e. {R} )"
DR = f"( A \\ {R} )"

fprodrab = dict(
    label="fprodrab", lean="Finset.prod__filter", module=GBASIC,
    text="A finite product over the indices satisfying ` ps ` is the "
    "product over all indices of the factor cut down by the corresponding "
    "condition ` ch ` .  Compare ~ fsumrab .",
    dvlines=DVR,
    hyps=[HA, HB, HP],
    concl=f"|- ( ph -> {sg(P, R, 'B')} = "
    f"{sg(P, 'A', 'if ( ch , B , 1 )')} )",
    steps=[
        ("rs", "ssrab2", "", f"|- {R} C_ A"),
        ("rs2", "a1i", "rs", f"|- ( ph -> {R} C_ A )"),
        ("kr", "sselda", "rs2", f"|- ( {RA} -> k e. A )"),
        ("br", "syldan", "kr b"),
        ("t1", "iftrue", "", f"|- ( k e. {R} -> {IR} = B )"),
        ("t2", "adantl", "t1", f"|- ( {RA} -> {IR} = B )"),
        ("p1", "prodeq2dv", "t2"),
        ("ic", "eqeltrd", "t2 br"),
        ("f1", "eldifn", "", f"|- ( k e. {DR} -> -. k e. {R} )"),
        ("f2", "adantl", "f1",
         f"|- ( ( ph {AND} k e. {DR} ) -> -. k e. {R} )"),
        ("f3", "iffalsed", "f2",
         f"|- ( ( ph {AND} k e. {DR} ) -> {IR} = 1 )"),
        ("ss", "fprodss", "rs2 ic f3 a",
         f"|- ( ph -> {sg(P, R, IR)} = {sg(P, 'A', IR)} )"),
        ("rb", "elrab", "p", f"|- ( k e. {R} <-> ( k e. A {AND} ch ) )"),
        ("rb2", "baib", "rb", f"|- ( k e. A -> ( k e. {R} <-> ch ) )"),
        ("rb3", "adantl", "rb2", f"|- ( {KA} -> ( k e. {R} <-> ch ) )"),
        ("ib", "ifbid", "rb3",
         f"|- ( {KA} -> {IR} = if ( ch , B , 1 ) )"),
        ("pa", "prodeq2dv", "ib"),
        ("e1", "eqtr3d", "p1 ss"),
        ("qed", "eqtrd", "e1 pa"),
    ],
)

fprodrabxm = dict(
    label="fprodrabxm", lean="Finset.prod__filter__mul__prod__filter__not",
    module=GBASIC,
    text="A finite product is the product over the indices satisfying "
    "` ps ` times the product over the others.  Compare ~ fsumrabxm .",
    dvlines=DVX,
    hyps=[HA, HB],
    concl=f"|- ( ph -> ( {sg(P, R, 'B')} x. {sg(P, RN, 'B')} ) = {PAB} )",
    steps=[
        ("d", "rabnc", "", f"|- ( {R} i^i {RN} ) = (/)"),
        ("d2", "a1i", "d", f"|- ( ph -> ( {R} i^i {RN} ) = (/) )"),
        ("u", "rabxm", "", f"|- A = ( {R} u. {RN} )"),
        ("u2", "a1i", "u", f"|- ( ph -> A = ( {R} u. {RN} ) )"),
        ("s", "fprodsplit", "d2 u2 a b",
         f"|- ( ph -> {PAB} = ( {sg(P, R, 'B')} x. {sg(P, RN, 'B')} ) )"),
        ("qed", "eqcomd", "s"),
    ],
)

IF = "if ( ch , B , C )"
fprodif = dict(
    label="fprodif", lean="Finset.prod__ite", module=GPIECE,
    text="A finite product of a factor defined by cases splits into a "
    "product over the indices satisfying the condition and a product over "
    "the others.  Compare ~ fsumif .",
    dvlines=DVR,
    hyps=[HA, HB, HP, ("c", f"|- ( {KA} -> C e. CC )")],
    concl=f"|- ( ph -> {sg(P, 'A', IF)} = "
    f"( {sg(P, R, 'B')} x. {sg(P, RN, 'C')} ) )",
    steps=[
        ("ic", "ifcld", "b c", f"|- ( {KA} -> {IF} e. CC )"),
        ("x", "fprodrabxm", "a ic",
         f"|- ( ph -> ( {sg(P, R, IF)} x. {sg(P, RN, IF)} ) = "
         f"{sg(P, 'A', IF)} )"),
        ("p1", "elrab", "p", f"|- ( k e. {R} <-> ( k e. A {AND} ch ) )"),
        ("p2", "simprbi", "p1"),
        ("p3", "adantl", "p2", f"|- ( ( ph {AND} k e. {R} ) -> ch )"),
        ("p4", "iftrued", "p3",
         f"|- ( ( ph {AND} k e. {R} ) -> {IF} = B )"),
        ("p5", "prodeq2dv", "p4"),
        ("np", "notbid", "p", "|- ( x = k -> ( -. ps <-> -. ch ) )"),
        ("n1", "elrab", "np", f"|- ( k e. {RN} <-> ( k e. A {AND} -. ch ) )"),
        ("n2", "simprbi", "n1"),
        ("n3", "adantl", "n2", f"|- ( ( ph {AND} k e. {RN} ) -> -. ch )"),
        ("n4", "iffalsed", "n3",
         f"|- ( ( ph {AND} k e. {RN} ) -> {IF} = C )"),
        ("n5", "prodeq2dv", "n4"),
        ("o", "oveq12d", "p5 n5",
         f"|- ( ph -> ( {sg(P, R, IF)} x. {sg(P, RN, IF)} ) = "
         f"( {sg(P, R, 'B')} x. {sg(P, RN, 'C')} ) )"),
        ("qed", "eqtr3d", "x o"),
    ],
)

D = "( B \\ A )"
PD, PB, PA = sg(P, D, "C"), sg(P, "B", "C"), sg(P, "A", "C")
fproddifdiv = dict(
    label="fproddifdiv", lean="Finset.prod__sdiff__eq__div", module=GBASIC,
    text="A finite product of nonzero factors over the complement of a "
    "subset is the quotient of the products over the set and the subset.  "
    "Compare ~ fsumdifsub .",
    dvlines=["$d k A $.", "$d k B $.", "$d k ph $."],
    hyps=[("s", "|- ( ph -> A C_ B )"), ("b", "|- ( ph -> B e. Fin )"),
          ("c", f"|- ( ( ph {AND} k e. B ) -> C e. CC )"),
          ("n", f"|- ( ( ph {AND} k e. B ) -> C =/= 0 )")],
    concl=f"|- ( ph -> {PD} = ( {PB} / {PA} ) )",
    steps=[
        ("x", "fproddif", "s b c"),
        ("sb", "fprodcl", "b c"),
        ("af", "ssfid", "b s", "|- ( ph -> A e. Fin )"),
        ("ka", "sselda", "s", f"|- ( {KA} -> k e. B )"),
        ("ca", "syldan", "ka c"),
        ("sa", "fprodcl", "af ca", f"|- ( ph -> {PA} e. CC )"),
        ("na", "syldan", "ka n"),
        ("sa0", "fprodn0", "af ca na", f"|- ( ph -> {PA} =/= 0 )"),
        ("df", "difssd", "", f"|- ( ph -> {D} C_ B )"),
        ("kd", "sselda", "df", f"|- ( ( ph {AND} k e. {D} ) -> k e. B )"),
        ("cd", "syldan", "kd c"),
        ("dfi", "diffi", "", f"|- ( B e. Fin -> {D} e. Fin )"),
        ("dfi2", "syl", "b dfi"),
        ("sd", "fprodcl", "dfi2 cd", f"|- ( ph -> {PD} e. CC )"),
        ("bi", "divmul3d", "sb sd sa sa0"),
        ("x2", "eqcomd", "x"),
        ("m", "mpbird", "x2 bi"),
        ("qed", "eqcomd", "m"),
    ],
)

E = "( A \\ C )"
PC, PE = sg(P, "C", "B"), sg(P, E, "B")
fprodless = dict(
    label="fprodless", lean="Finset.prod__le__prod__of__subset__of__one__le"
    "<HTML>&#8320;</HTML>", module=OZFIN,
    text="A finite product of nonnegative reals over a subset is at most "
    "the product over the whole set if the factors outside the subset are "
    "at least one.  Compare ~ fsumless .",
    dvlines=DV + ["$d k C $."],
    hyps=[HA, HBR, ("s", "|- ( ph -> C C_ A )"),
          ("n", f"|- ( ( ph {AND} k e. C ) -> 0 <_ B )"),
          ("o", f"|- ( ( ph {AND} k e. {E} ) -> 1 <_ B )")],
    concl=f"|- ( ph -> {PC} <_ {PAB} )",
    steps=[
        ("bc", "recnd", "b"),
        ("x", "fproddif", "s a bc"),
        ("nf", "nfv", "", "|- F/ k ph"),
        ("dfi", "diffi", "", f"|- ( A e. Fin -> {E} e. Fin )"),
        ("dfi2", "syl", "a dfi"),
        ("ds", "difssd", "", f"|- ( ph -> {E} C_ A )"),
        ("dk", "sselda", "ds", f"|- ( ( ph {AND} k e. {E} ) -> k e. A )"),
        ("bd", "syldan", "dk b"),
        ("g1", "fprodge1", "nf dfi2 bd o"),
        ("af", "ssfid", "a s"),
        ("ck", "sselda", "s", f"|- ( ( ph {AND} k e. C ) -> k e. A )"),
        ("bcr", "syldan", "ck b"),
        ("g0", "fprodge0", "nf af bcr n"),
        ("pc", "fprodrecl", "af bcr"),
        ("pe", "fprodrecl", "dfi2 bd"),
        ("l", "lemulge12d", "pc pe g0 g1"),
        ("qed", "breqtrd", "l x"),
    ],
)

ALL = [fprodrab, fprodrabxm, fprodif, fproddifdiv, fprodless]
