"""Finite products of complex numbers ` prod_ k e. A B `, from Mathlib's
Finset.prod lemmas.  The shared generators live in agent_fsum.py."""
from agent_fsum import (
    AND, DV, HA, HB, HBR, KA, PROD, dif, eqz, ifeq, point, sg, unin, zsteps,
)

AUTHOR = "opus"
GBASIC = "Mathlib.Algebra.BigOperators.Group.Finset.Basic"
GDEFS = "Mathlib.Algebra.BigOperators.Group.Finset.Defs"
GPIECE = "Mathlib.Algebra.BigOperators.Group.Finset.Piecewise"
RFIN = "Mathlib.Algebra.BigOperators.Ring.Finset"
ZFIN = "Mathlib.Algebra.BigOperators.GroupWithZero.Finset"
OZFIN = "Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset"

P = PROD
PB = sg(P, "A", "B")

fprodeq1 = eqz(
    P, "fprodeq1", "Finset.prod__eq__one", GBASIC,
    "A finite product whose factors are all one is one.  Compare ~ prod1 , "
    "where the factor is literally ` 1 ` .")

fprodpt = point(
    P, "fprodpt", "Finset.prod__eq__single__of__mem", GBASIC,
    "A finite product whose factors are one outside the index ` M ` equals "
    "the factor at ` M ` .")

fprodifeq = ifeq(
    P, "fprodifeq", "Finset.prod__ite__eq'", GPIECE,
    "A finite product of a factor cut down to the single index ` M ` is the "
    "factor at ` M ` when ` M ` is an index, and one otherwise.",
    "fprodpt", "fprodeq1")

fproddif = dif(
    P, "fproddif", "Finset.prod__sdiff", GBASIC,
    "A finite product over a set is the product over the complement of a "
    "subset times the product over the subset.")

fprodunin = unin(
    P, "fprodunin", "Finset.prod__union__inter", GBASIC,
    "The product over a union times the product over the intersection is "
    "the product of the products over the two sets.")

NEG1 = sg(P, "A", "-u 1")
fprodneg = dict(
    label="fprodneg", lean="Finset.prod__neg", module=RFIN,
    text="A finite product of negated factors is the product of the factors "
    "times ` -u 1 ` to the number of factors.",
    dvlines=DV,
    hyps=[HA, HB],
    concl=f"|- ( ph -> {sg(P, 'A', '-u B')} = "
    f"( ( -u 1 ^ ( # ` A ) ) x. {PB} ) )",
    steps=[
        ("m", "mulm1d", "b", f"|- ( {KA} -> ( -u 1 x. B ) = -u B )"),
        ("m2", "eqcomd", "m"),
        ("p", "prodeq2dv", "m2"),
        ("n1", "neg1cn", "", "|- -u 1 e. CC"),
        ("n2", "a1i", "n1", f"|- ( {KA} -> -u 1 e. CC )"),
        ("pm", "fprodmul", "a n2 b",
         f"|- ( ph -> {sg(P, 'A', '( -u 1 x. B )')} = "
         f"( {NEG1} x. {PB} ) )"),
        ("n3", "a1i", "n1", "|- ( ph -> -u 1 e. CC )"),
        ("c", "fprodconst", "",
         f"|- ( ( A e. Fin {AND} -u 1 e. CC ) -> {NEG1} = "
         "( -u 1 ^ ( # ` A ) ) )"),
        ("c2", "syl2anc", "a n3 c"),
        ("c3", "oveq1d", "c2",
         f"|- ( ph -> ( {NEG1} x. {PB} ) = "
         f"( ( -u 1 ^ ( # ` A ) ) x. {PB} ) )"),
        ("t", "eqtrd", "p pm"),
        ("qed", "eqtrd", "t c3"),
    ],
)

fprodrec = dict(
    label="fprodrec", lean="Finset.prod__inv__distrib", module=GDEFS,
    text="The finite product of reciprocals is the reciprocal of the "
    "product.  Compare ~ fproddiv .",
    dvlines=DV,
    hyps=[HA, HB, ("n", f"|- ( {KA} -> B =/= 0 )")],
    concl=f"|- ( ph -> {sg(P, 'A', '( 1 / B )')} = ( 1 / {PB} ) )",
    steps=[
        ("o", "1cnd", "", f"|- ( {KA} -> 1 e. CC )"),
        ("d", "fproddiv", "a o b n",
         f"|- ( ph -> {sg(P, 'A', '( 1 / B )')} = "
         f"( {sg(P, 'A', '1')} / {PB} ) )"),
    ] + zsteps(P, "p", "ph", "A", "a") + [
        ("p3", "oveq1d", "p",
         f"|- ( ph -> ( {sg(P, 'A', '1')} / {PB} ) = ( 1 / {PB} ) )"),
        ("qed", "eqtrd", "d p3"),
    ],
)

T = "if ( B = 0 , 1 , B )"
JB = "[_ j / k ]_ B"
X = f"( ( ph {AND} j e. A ) {AND} {JB} = 0 )"
Y1 = f"( {KA} {AND} B = 0 )"
Y2 = f"( {KA} {AND} -. B = 0 )"
W = "A. k e. A -. B = 0"
EX = "E. k e. A B = 0"
fprodeq0b = dict(
    label="fprodeq0b", lean="Finset.prod__eq__zero__iff", module=ZFIN,
    text="A finite product of complex numbers is zero exactly when one of "
    "its factors is zero.  Compare ~ fprodn0 and ~ fprodeq0g .",
    dvlines=DV + ["$d j k $.", "$d j A $.", "$d j B $.", "$d j ph $."],
    hyps=[HA, HB],
    concl=f"|- ( ph -> ( {PB} = 0 <-> {EX} ) )",
    steps=[
        ("o", "1cnd", "", f"|- ( {KA} -> 1 e. CC )"),
        ("tc", "ifcld", "o b", f"|- ( {KA} -> {T} e. CC )"),
        ("y1", "simpr", "", f"|- ( {Y1} -> B = 0 )"),
        ("y2", "iftrued", "y1", f"|- ( {Y1} -> {T} = 1 )"),
        ("one", "ax-1ne0", "", "|- 1 =/= 0"),
        ("y3", "a1i", "one", f"|- ( {Y1} -> 1 =/= 0 )"),
        ("y4", "eqnetrd", "y2 y3"),
        ("w1", "simpr", "", f"|- ( {Y2} -> -. B = 0 )"),
        ("w2", "iffalsed", "w1", f"|- ( {Y2} -> {T} = B )"),
        ("w3", "neqned", "w1"),
        ("w4", "eqnetrd", "w2 w3"),
        ("tn", "pm2.61dan", "y4 w4"),
        ("pn", "fprodn0", "a tc tn"),
        ("f1", "iffalse", "", f"|- ( -. B = 0 -> {T} = B )"),
        ("f2", "ralimi", "f1", f"|- ( {W} -> A. k e. A {T} = B )"),
        ("f3", "prodeq2", "",
         f"|- ( A. k e. A {T} = B -> {sg(P, 'A', T)} = {PB} )"),
        ("f4", "syl", "f2 f3"),
        ("g1", "adantl", "f4",
         f"|- ( ( ph {AND} {W} ) -> {sg(P, 'A', T)} = {PB} )"),
        ("g2", "adantr", "pn",
         f"|- ( ( ph {AND} {W} ) -> {sg(P, 'A', T)} =/= 0 )"),
        ("g3", "eqnetrrd", "g1 g2"),
        ("g4", "ex", "g3"),
        ("rn", "ralnex", "", f"|- ( {W} <-> -. {EX} )"),
        ("rn2", "bicomi", "rn"),
        ("g5", "biimtrid", "rn2 g4"),
        ("fw", "necon4bd", "g5"),
        ("nf1", "nfv", "", f"|- F/ k ( ph {AND} j e. A )"),
        ("nf2", "nfcsb1v", "", f"|- F/_ k {JB}"),
        ("nf3", "nfeq1", "nf2", f"|- F/ k {JB} = 0"),
        ("nf4", "nfan", "nf1 nf3"),
        ("xa", "ad2antrr", "a", f"|- ( {X} -> A e. Fin )"),
        ("xb", "ex", "b", "|- ( ph -> ( k e. A -> B e. CC ) )"),
        ("xb2", "ad2antrr", "xb",
         f"|- ( {X} -> ( k e. A -> B e. CC ) )"),
        ("xb3", "imp", "xb2"),
        ("xj", "simplr", "", f"|- ( {X} -> j e. A )"),
        ("cs", "csbeq1a", "", f"|- ( k = j -> B = {JB} )"),
        ("cs2", "adantl", "cs", f"|- ( ( {X} {AND} k = j ) -> B = {JB} )"),
        ("cs3", "simplr", "", f"|- ( ( {X} {AND} k = j ) -> {JB} = 0 )"),
        ("cs4", "eqtrd", "cs2 cs3"),
        ("pz", "fprodeq0g", "nf4 xa xb3 xj cs4",
         f"|- ( {X} -> {PB} = 0 )"),
        ("pz2", "ex", "pz"),
        ("pz3", "rexlimdva", "pz2",
         f"|- ( ph -> ( E. j e. A {JB} = 0 -> {PB} = 0 ) )"),
        ("c1", "nfv", "", "|- F/ j B = 0"),
        ("c2", "eqeq1d", "cs", f"|- ( k = j -> ( B = 0 <-> {JB} = 0 ) )"),
        ("c3", "cbvrex", "c1 nf3 c2",
         f"|- ( {EX} <-> E. j e. A {JB} = 0 )"),
        ("bw", "biimtrid", "c3 pz3"),
        ("qed", "impbid", "fw bw"),
    ],
)

fprodle1 = dict(
    label="fprodle1", lean="Finset.prod__le__one<HTML>&#8320;</HTML>",
    module=OZFIN,
    text="A finite product of real numbers between zero and one is at most "
    "one.  Compare ~ fprodge1 .",
    dvlines=DV,
    hyps=[HA, HBR, ("n", f"|- ( {KA} -> 0 <_ B )"),
          ("l", f"|- ( {KA} -> B <_ 1 )")],
    concl=f"|- ( ph -> {PB} <_ 1 )",
    steps=[
        ("nf", "nfv", "", "|- F/ k ph"),
        ("o", "1red", "", f"|- ( {KA} -> 1 e. RR )"),
        ("le", "fprodle", "nf a b n o l",
         f"|- ( ph -> {PB} <_ {sg(P, 'A', '1')} )"),
    ] + zsteps(P, "p", "ph", "A", "a") + [
        ("qed", "breqtrd", "le p"),
    ],
)

ALL = [fprodeq1, fprodpt, fprodifeq, fproddif, fprodunin, fprodneg,
       fprodrec, fprodeq0b, fprodle1]
