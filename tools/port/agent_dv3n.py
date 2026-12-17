"""Iterated derivatives and C^n functions, from Mathlib."""
AUTHOR = "opus"
ITER = "Mathlib.Analysis.Calculus.IteratedDeriv.Defs"
CDEFS = "Mathlib.Analysis.Calculus.ContDiff.Defs"
CDER = "Mathlib.Analysis.Calculus.ContDiff.Deriv"

SP = "S e. { RR , CC }"
PM = "( CC ^pm S )"
CN = "( dom F -cn-> CC )"


def cpn(n):
    """Returns the class of C^n functions of order n on S."""
    return f"( ( C^n ` S ) ` {n} )"


def dvn(k, f="F"):
    """Returns the k-th iterated derivative of f on S."""
    return f"( ( S Dn {f} ) ` {k} )"


def simps(ph, names=("s", "f", "k")):
    """Returns simp1, simp2 and simp3 steps for a triple conjunction."""
    parts = ph[2:-2].split(" /\\ ")
    return [(n, r, "", f"|- ( {ph} -> {p} )")
            for n, r, p in zip(names, ("simp1", "simp2", "simp3"), parts)]


def pmsteps(n, fstep="f"):
    """Returns steps from F e. C^n to step fp, F e. ( CC ^pm S ).

    Needs steps s (S e. { RR , CC }) and nn (n e. NN0); gives step ss.
    """
    return [
        ("ss0", "recnprss", "", f"|- ( {SP} -> S C_ CC )"),
        ("ss", "syl", "s ss0"),
        ("pe0", "elcpn", "",
         f"|- ( ( S C_ CC /\\ {n} e. NN0 ) -> ( F e. {cpn(n)} <-> "
         f"( F e. {PM} /\\ {dvn(n)} e. {CN} ) ) )"),
        ("pe1", "syl2anc", "ss nn pe0"),
        ("pe2", "mpbid", f"{fstep} pe1"),
        ("fp", "simpld", "pe2"),
    ]


PH1 = f"( {SP} /\\ F e. {PM} /\\ N e. NN0 )"
SUCC = dict(
    label="dvnp1b", lean="iteratedDeriv__succ'", module=ITER,
    text=("The ` N + 1 ` -th derivative is the ` N ` -th derivative of the "
          "derivative.  Compare ~ dvnp1 ."),
    hyps=[],
    concl=(f"|- ( {PH1} -> {dvn('( N + 1 )')} = "
           f"{dvn('N', '( S _D F )')} )"),
    steps=simps(PH1, ("s", "f", "n")) + [
        ("o0", "1nn0", ""),
        ("o", "a1i", "o0", f"|- ( {PH1} -> 1 e. NN0 )"),
        ("sf", "jca", "s f"),
        ("on", "jca", "o n"),
        ("d0", "dvnadd", "",
         f"|- ( ( ( {SP} /\\ F e. {PM} ) /\\ ( 1 e. NN0 /\\ N e. NN0 ) ) "
         f"-> {dvn('N', dvn(1))} = {dvn('( 1 + N )')} )"),
        ("d1", "syl2anc", "sf on d0"),
        ("ss0", "recnprss", "", f"|- ( {SP} -> S C_ CC )"),
        ("ss", "syl", "s ss0"),
        ("e0", "dvn1", "",
         f"|- ( ( S C_ CC /\\ F e. {PM} ) -> {dvn(1)} = ( S _D F ) )"),
        ("e1", "syl2anc", "ss f e0"),
        ("e2", "oveq2d", "e1",
         f"|- ( {PH1} -> ( S Dn {dvn(1)} ) = ( S Dn ( S _D F ) ) )"),
        ("e3", "fveq1d", "e2",
         f"|- ( {PH1} -> {dvn('N', dvn(1))} = {dvn('N', '( S _D F )')} )"),
        ("nc", "nn0cnd", "n"),
        ("oc", "1cnd", "", f"|- ( {PH1} -> 1 e. CC )"),
        ("ac", "addcomd", "oc nc"),
        ("e4", "fveq2d", "ac",
         f"|- ( {PH1} -> {dvn('( 1 + N )')} = {dvn('( N + 1 )')} )"),
        ("qed", "3eqtr3rd", "d1 e3 e4"),
    ],
)

ZERO = dict(
    label="cpn0", lean="contDiff__zero", module=CDEFS,
    text=("The functions of class ` C^n ` of order zero are the continuous "
          "functions."),
    hyps=[],
    concl=(f"|- ( S C_ CC -> ( F e. {cpn(0)} <-> "
           f"( F e. {PM} /\\ F e. {CN} ) ) )"),
    steps=[
        ("z", "0nn0", ""),
        ("e", "elcpn", "",
         f"|- ( ( S C_ CC /\\ 0 e. NN0 ) -> ( F e. {cpn(0)} <-> "
         f"( F e. {PM} /\\ {dvn(0)} e. {CN} ) ) )"),
        ("e1", "mpan2", "z e"),
        ("d", "dvn0", "",
         f"|- ( ( S C_ CC /\\ F e. {PM} ) -> {dvn(0)} = F )"),
        ("d1", "eleq1d", "d",
         f"|- ( ( S C_ CC /\\ F e. {PM} ) -> "
         f"( {dvn(0)} e. {CN} <-> F e. {CN} ) )"),
        ("d2", "pm5.32da", "d1"),
        ("qed", "bitrd", "e1 d2"),
    ],
)

PK = f"( {SP} /\\ F e. {cpn('N')} /\\ K e. ( 0 ... N ) )"
CONT = dict(
    label="cpndvncn", lean="ContDiff.continuous__iteratedDeriv", module=ITER,
    text=("The iterated derivatives of a ` C^n ` function up to order "
          "` N ` are continuous."),
    hyps=[],
    concl=f"|- ( {PK} -> {dvn('K')} e. {CN} )",
    steps=simps(PK) + [
        ("k00", "elfznn0", "", "|- ( K e. ( 0 ... N ) -> K e. NN0 )"),
        ("k0", "syl", "k k00"),
        ("ku0", "elfzuz3", "",
         "|- ( K e. ( 0 ... N ) -> N e. ( ZZ>= ` K ) )"),
        ("ku", "syl", "k ku0"),
        ("o", "cpnord", "",
         f"|- ( ( {SP} /\\ K e. NN0 /\\ N e. ( ZZ>= ` K ) ) -> "
         f"{cpn('N')} C_ {cpn('K')} )"),
        ("o1", "syl3anc", "s k0 ku o"),
        ("fk", "sseldd", "o1 f"),
        ("ss0", "recnprss", "", f"|- ( {SP} -> S C_ CC )"),
        ("ss", "syl", "s ss0"),
        ("e", "elcpn", "",
         f"|- ( ( S C_ CC /\\ K e. NN0 ) -> ( F e. {cpn('K')} <-> "
         f"( F e. {PM} /\\ {dvn('K')} e. {CN} ) ) )"),
        ("e1", "syl2anc", "ss k0 e"),
        ("e2", "mpbid", "fk e1"),
        ("qed", "simprd", "e2"),
    ],
)

DM = dict(
    label="cpndvndm", lean=None, module=ITER,
    text=("The iterated derivatives of a ` C^n ` function up to order "
          "` N ` are defined on the whole domain of the function.  Helper "
          "for ~ cpndvndv ."),
    hyps=[],
    concl=f"|- ( {PK} -> dom {dvn('K')} = dom F )",
    steps=[
        ("c", "cpndvncn", "", CONT["concl"]),
        ("ff", "cncff", "",
         f"|- ( {dvn('K')} e. {CN} -> {dvn('K')} : dom F --> CC )"),
        ("fd", "fdm", "",
         f"|- ( {dvn('K')} : dom F --> CC -> dom {dvn('K')} = dom F )"),
        ("qed", "3syl", "c ff fd"),
    ],
)

PO = f"( {SP} /\\ F e. {cpn('N')} /\\ K e. ( 0 ..^ N ) )"
DIFF = dict(
    label="cpndvndv", lean="ContDiff.differentiable__iteratedDeriv",
    module=ITER,
    text=("The iterated derivatives of a ` C^n ` function below order "
          "` N ` are differentiable on their whole domain."),
    hyps=[],
    concl=(f"|- ( {PO} -> dom ( S _D {dvn('K')} ) = dom {dvn('K')} )"),
    steps=simps(PO) + [
        ("kf0", "elfzofz", "",
         "|- ( K e. ( 0 ..^ N ) -> K e. ( 0 ... N ) )"),
        ("kf", "syl", "k kf0"),
        ("k10", "fzofzp1", "",
         "|- ( K e. ( 0 ..^ N ) -> ( K + 1 ) e. ( 0 ... N ) )"),
        ("k1", "syl", "k k10"),
        ("a0", "cpndvndm", "",
         f"|- ( ( {SP} /\\ F e. {cpn('N')} /\\ ( K + 1 ) e. ( 0 ... N ) ) "
         f"-> dom {dvn('( K + 1 )')} = dom F )"),
        ("a", "syl3anc", "s f k1 a0"),
        ("b0", "cpndvndm", "",
         f"|- ( ( {SP} /\\ F e. {cpn('N')} /\\ K e. ( 0 ... N ) ) -> "
         f"dom {dvn('K')} = dom F )"),
        ("b", "syl3anc", "s f kf b0"),
        ("nn0", "elfz3nn0", "", "|- ( K e. ( 0 ... N ) -> N e. NN0 )"),
        ("nn", "syl", "kf nn0"),
    ] + pmsteps("N") + [
        ("k00", "elfznn0", "", "|- ( K e. ( 0 ... N ) -> K e. NN0 )"),
        ("k0", "syl", "kf k00"),
        ("p0", "dvnp1", "",
         f"|- ( ( S C_ CC /\\ F e. {PM} /\\ K e. NN0 ) -> "
         f"{dvn('( K + 1 )')} = ( S _D {dvn('K')} ) )"),
        ("p", "syl3anc", "ss fp k0 p0"),
        ("p2", "dmeqd", "p"),
        ("bc", "eqcomd", "b"),
        ("qed", "3eqtr3d", "a p2 bc"),
    ],
)

PN = f"( {SP} /\\ F e. {cpn('N')} /\\ N e. NN )"
DCN = dict(
    label="cpndvcn", lean="ContDiff.continuous__deriv", module=CDER,
    text=("The derivative of a ` C^n ` function of positive order is "
          "continuous."),
    hyps=[],
    concl=f"|- ( {PN} -> ( S _D F ) e. {CN} )",
    steps=simps(PN, ("s", "f", "n")) + [
        ("o0", "1nn0", ""),
        ("o", "a1i", "o0", f"|- ( {PN} -> 1 e. NN0 )"),
        ("nu0", "elnnuz", "", "|- ( N e. NN <-> N e. ( ZZ>= ` 1 ) )"),
        ("nu1", "biimpi", "nu0"),
        ("nu", "syl", "n nu1"),
        ("c", "cpnord", "",
         f"|- ( ( {SP} /\\ 1 e. NN0 /\\ N e. ( ZZ>= ` 1 ) ) -> "
         f"{cpn('N')} C_ {cpn(1)} )"),
        ("c1", "syl3anc", "s o nu c"),
        ("f1", "sseldd", "c1 f"),
        ("ss0", "recnprss", "", f"|- ( {SP} -> S C_ CC )"),
        ("ss", "syl", "s ss0"),
        ("e", "elcpn", "",
         f"|- ( ( S C_ CC /\\ 1 e. NN0 ) -> ( F e. {cpn(1)} <-> "
         f"( F e. {PM} /\\ {dvn(1)} e. {CN} ) ) )"),
        ("e1", "syl2anc", "ss o e"),
        ("e2", "mpbid", "f1 e1"),
        ("fp", "simpld", "e2"),
        ("dc", "simprd", "e2"),
        ("d0", "dvn1", "",
         f"|- ( ( S C_ CC /\\ F e. {PM} ) -> {dvn(1)} = ( S _D F ) )"),
        ("d", "syl2anc", "ss fp d0"),
        ("qed", "eqeltrrd", "d dc"),
    ],
)

DDM = dict(
    label="cpndvdm", lean="ContDiff.differentiable", module=CDEFS,
    text=("A ` C^n ` function of positive order is differentiable on its "
          "whole domain."),
    hyps=[],
    concl=f"|- ( {PN} -> dom ( S _D F ) = dom F )",
    steps=[
        ("c", "cpndvcn", "", DCN["concl"]),
        ("ff", "cncff", "",
         f"|- ( ( S _D F ) e. {CN} -> ( S _D F ) : dom F --> CC )"),
        ("fd", "fdm", "",
         "|- ( ( S _D F ) : dom F --> CC -> dom ( S _D F ) = dom F )"),
        ("qed", "3syl", "c ff fd"),
    ],
)

G = dvn("K")
NK = "( N + K )"
ITD = dict(
    label="cpnitdv", lean="ContDiff.iterate__deriv'", module=CDER,
    text=("The ` K ` -th derivative of a function of class ` C^n ` of "
          "order ` N + K ` is of class ` C^n ` of order ` N ` ."),
    hyps=[
        ("s", f"|- ( ph -> {SP} )"),
        ("n", "|- ( ph -> N e. NN0 )"),
        ("k", "|- ( ph -> K e. NN0 )"),
        ("f", f"|- ( ph -> F e. {cpn(NK)} )"),
    ],
    concl=f"|- ( ph -> {G} e. {cpn('N')} )",
    steps=[
        ("nn", "nn0addcld", "n k"),
    ] + pmsteps(NK) + [
        ("fc", "simprd", "pe2"),
        ("kr", "nn0red", "k"),
        ("le0", "nn0addge2", "",
         f"|- ( ( K e. RR /\\ N e. NN0 ) -> K <_ {NK} )"),
        ("le", "syl2anc", "kr n le0"),
        ("kz0", "3jca", "k nn le"),
        ("kz1", "elfz2nn0", "",
         f"|- ( K e. ( 0 ... {NK} ) <-> "
         f"( K e. NN0 /\\ {NK} e. NN0 /\\ K <_ {NK} ) )"),
        ("kz", "sylibr", "kz0 kz1"),
        ("dm0", "cpndvndm", "",
         f"|- ( ( {SP} /\\ F e. {cpn(NK)} /\\ K e. ( 0 ... {NK} ) ) -> "
         f"dom {G} = dom F )"),
        ("dm", "syl3anc", "s f kz dm0"),
        ("gf0", "dvnf", "",
         f"|- ( ( {SP} /\\ F e. {PM} /\\ K e. NN0 ) -> "
         f"{G} : dom {G} --> CC )"),
        ("gf", "syl3anc", "s fp k gf0"),
        ("gb0", "dvnbss", "",
         f"|- ( ( {SP} /\\ F e. {PM} /\\ K e. NN0 ) -> "
         f"dom {G} C_ dom F )"),
        ("gb", "syl3anc", "s fp k gb0"),
        ("fs0", "elpmi", "",
         f"|- ( F e. {PM} -> ( F : dom F --> CC /\\ dom F C_ S ) )"),
        ("fs1", "syl", "fp fs0"),
        ("fs", "simprd", "fs1"),
        ("gs", "sstrd", "gb fs"),
        ("cv0", "cnex", ""),
        ("cv", "a1i", "cv0", "|- ( ph -> CC e. _V )"),
        ("sv", "elexd", "s"),
        ("vv", "jca", "cv sv"),
        ("gfs", "jca", "gf gs"),
        ("pr", "elpm2r", "",
         f"|- ( ( ( CC e. _V /\\ S e. _V ) /\\ "
         f"( {G} : dom {G} --> CC /\\ dom {G} C_ S ) ) -> {G} e. {PM} )"),
        ("gpm", "syl2anc", "vv gfs pr"),
        ("sf", "jca", "s fp"),
        ("kn", "jca", "k n"),
        ("ad0", "dvnadd", "",
         f"|- ( ( ( {SP} /\\ F e. {PM} ) /\\ ( K e. NN0 /\\ N e. NN0 ) ) "
         f"-> {dvn('N', G)} = {dvn('( K + N )')} )"),
        ("ad", "syl2anc", "sf kn ad0"),
        ("kc", "nn0cnd", "k"),
        ("nc", "nn0cnd", "n"),
        ("ac", "addcomd", "kc nc"),
        ("ac2", "fveq2d", "ac",
         f"|- ( ph -> {dvn('( K + N )')} = {dvn(NK)} )"),
        ("ad2", "eqtrd", "ad ac2"),
        ("cd", "oveq1d", "dm",
         f"|- ( ph -> ( dom {G} -cn-> CC ) = {CN} )"),
        ("gc", "3eltr4d", "fc ad2 cd"),
        ("e0", "elcpn", "",
         f"|- ( ( S C_ CC /\\ N e. NN0 ) -> ( {G} e. {cpn('N')} <-> "
         f"( {G} e. {PM} /\\ {dvn('N', G)} e. ( dom {G} -cn-> CC ) ) ) )"),
        ("e1", "syl2anc", "ss n e0"),
        ("j", "jca", "gpm gc"),
        ("qed", "mpbird", "j e1"),
    ],
)

N1 = "( N + 1 )"
PD = f"( {SP} /\\ F e. {cpn(N1)} /\\ N e. NN0 )"
DER = dict(
    label="cpndv", lean="ContDiff.deriv'", module=CDER,
    text=("The derivative of a function of class ` C^n ` of order "
          "` N + 1 ` is of class ` C^n ` of order ` N ` ."),
    hyps=[],
    concl=f"|- ( {PD} -> ( S _D F ) e. {cpn('N')} )",
    steps=simps(PD, ("s", "f", "n")) + [
        ("o0", "1nn0", ""),
        ("o", "a1i", "o0", f"|- ( {PD} -> 1 e. NN0 )"),
        ("a", "cpnitdv", "s n o f",
         f"|- ( {PD} -> {dvn(1)} e. {cpn('N')} )"),
        ("nn0", "peano2nn0", "", f"|- ( N e. NN0 -> {N1} e. NN0 )"),
        ("nn", "syl", "n nn0"),
    ] + pmsteps(N1) + [
        ("d0", "dvn1", "",
         f"|- ( ( S C_ CC /\\ F e. {PM} ) -> {dvn(1)} = ( S _D F ) )"),
        ("d", "syl2anc", "ss fp d0"),
        ("qed", "eqeltrrd", "d a"),
    ],
)

PS = f"( {SP} /\\ F e. {PM} /\\ N e. NN0 )"
RHS = f"( dom ( S _D F ) = dom F /\\ ( S _D F ) e. {cpn('N')} )"
L1 = f"( {PS} /\\ F e. {cpn(N1)} )"
L2 = f"( {PS} /\\ {RHS} )"
SUC = dict(
    label="cpnsuc", lean="contDiff__succ__iff__deriv", module=CDER,
    text=("A function is of class ` C^n ` of order ` N + 1 ` iff it is "
          "differentiable on its whole domain and its derivative is of "
          "class ` C^n ` of order ` N ` .  For natural ` N ` the analytic "
          "clause of the Mathlib statement is empty."),
    hyps=[],
    concl=f"|- ( {PS} -> ( F e. {cpn(N1)} <-> {RHS} ) )",
    steps=[
        ("s1", "simpl1", "", f"|- ( {L1} -> {SP} )"),
        ("n1", "simpl3", "", f"|- ( {L1} -> N e. NN0 )"),
        ("f1", "simpr", "", f"|- ( {L1} -> F e. {cpn(N1)} )"),
        ("nn10", "nn0p1nn", "", f"|- ( N e. NN0 -> {N1} e. NN )"),
        ("nn1", "syl", "n1 nn10"),
        ("dm0", "cpndvdm", "",
         f"|- ( ( {SP} /\\ F e. {cpn(N1)} /\\ {N1} e. NN ) -> "
         "dom ( S _D F ) = dom F )"),
        ("dm", "syl3anc", "s1 f1 nn1 dm0"),
        ("dv0", "cpndv", "",
         f"|- ( ( {SP} /\\ F e. {cpn(N1)} /\\ N e. NN0 ) -> "
         f"( S _D F ) e. {cpn('N')} )"),
        ("dv", "syl3anc", "s1 f1 n1 dv0"),
        ("fwd", "jca", "dm dv"),
        ("s2", "simpl1", "", f"|- ( {L2} -> {SP} )"),
        ("p2", "simpl2", "", f"|- ( {L2} -> F e. {PM} )"),
        ("n2", "simpl3", "", f"|- ( {L2} -> N e. NN0 )"),
        ("r2", "simpr", "", f"|- ( {L2} -> {RHS} )"),
        ("dd", "simpld", "r2"),
        ("dc", "simprd", "r2"),
        ("ss0", "recnprss", "", f"|- ( {SP} -> S C_ CC )"),
        ("ss", "syl", "s2 ss0"),
        ("e0", "elcpn", "",
         f"|- ( ( S C_ CC /\\ N e. NN0 ) -> ( ( S _D F ) e. {cpn('N')} "
         f"<-> ( ( S _D F ) e. {PM} /\\ {dvn('N', '( S _D F )')} e. "
         "( dom ( S _D F ) -cn-> CC ) ) ) )"),
        ("e1", "syl2anc", "ss n2 e0"),
        ("e2", "mpbid", "dc e1"),
        ("gc", "simprd", "e2"),
        ("b0", "dvnp1b", "",
         f"|- ( {PS} -> {dvn(N1)} = {dvn('N', '( S _D F )')} )"),
        ("b", "adantr", "b0",
         f"|- ( {L2} -> {dvn(N1)} = {dvn('N', '( S _D F )')} )"),
        ("ddc", "eqcomd", "dd"),
        ("cd", "oveq1d", "ddc",
         f"|- ( {L2} -> {CN} = ( dom ( S _D F ) -cn-> CC ) )"),
        ("fc", "3eltr4d", "gc b cd"),
        ("nn20", "peano2nn0", "", f"|- ( N e. NN0 -> {N1} e. NN0 )"),
        ("nn2", "syl", "n2 nn20"),
        ("e3", "elcpn", "",
         f"|- ( ( S C_ CC /\\ {N1} e. NN0 ) -> ( F e. {cpn(N1)} <-> "
         f"( F e. {PM} /\\ {dvn(N1)} e. {CN} ) ) )"),
        ("e4", "syl2anc", "ss nn2 e3"),
        ("j", "jca", "p2 fc"),
        ("rev", "mpbird", "j e4"),
        ("qed", "impbida", "fwd rev"),
    ],
)

ALL = [SUCC, ZERO, CONT, DM, DIFF, DCN, DDM, ITD, DER, SUC]
