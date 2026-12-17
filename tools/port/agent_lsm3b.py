"""Disjoint submodules and sums of submodules, from Mathlib's submodule
lattice and span files.  Companion of agent_lsm3.py with a later anchor."""
AUTHOR = "opus"
SLAT = "Mathlib.Algebra.Module.Submodule.Lattice"
SPAN = "Mathlib.LinearAlgebra.Span.Defs"
VW = "( Base ` W )"
PW = "( +g ` W )"
NW = "( invg ` W )"
SGW = "( SubGrp ` W )"
HV = ("v", "|- V = ( Base ` W )")
HP = ("p", "|- .+ = ( +g ` W )")
HZ = ("z", "|- .0. = ( 0g ` W )")
HSS = ("s", "|- S = ( LSubSp ` W )")
HSM = ("m", "|- .(+) = ( LSSum ` W )")
C = "( W e. LMod /\\ T e. S /\\ U e. S )"
DJ = "( T i^i U ) = { .0. }"
TIU = "( T i^i U )"
RAL = "A. x e. T ( x e. U -> x = .0. )"
TPU = "( T .(+) U )"


def eqid(name, cls):
    """Returns a step proving that a class equals itself."""
    return (name, "eqid", "", f"|- {cls} = {cls}")


def dvs(bound, names):
    """Returns distinct variable lines for bound variables."""
    out = []
    for i, b in enumerate(bound):
        for c in bound[i + 1:]:
            out.append(f"$d {b} {c} $.")
        for v in names:
            out.append(f"$d {b} {v} $.")
    return out


def base(ctx):
    """Returns the steps splitting the usual antecedent."""
    return [
        ("w", "simp1", "", f"|- ( {ctx} -> W e. LMod )"),
        ("t", "simp2", "", f"|- ( {ctx} -> T e. S )"),
        ("u", "simp3", "", f"|- ( {ctx} -> U e. S )"),
    ]


def subg(ctx):
    """Returns steps proving that both subspaces are subgroups."""
    return [
        ("tgi", "lsssubg", "s",
         f"|- ( ( W e. LMod /\\ T e. S ) -> T e. {SGW} )"),
        ("tg", "syl2anc", "w t tgi"),
        ("ugi", "lsssubg", "s",
         f"|- ( ( W e. LMod /\\ U e. S ) -> U e. {SGW} )"),
        ("ug", "syl2anc", "w u ugi"),
    ]


lssdisjral = dict(
    label="lssdisjral", lean="Submodule.disjoint__def", module=SLAT,
    text="Two subspaces meet only in zero exactly when every vector of both "
    "is zero.",
    dvlines=dvs(("x",), ("W", "S", "T", "U", ".0.")),
    hyps=[HZ, HSS],
    concl=f"|- ( {C} -> ( {DJ} <-> {RAL} ) )",
    steps=base(C) + [
        ("zti", "lss0cl", "z s", "|- ( ( W e. LMod /\\ T e. S ) -> .0. e. T )"),
        ("zt", "syl2anc", "w t zti"),
        ("zui", "lss0cl", "z s", "|- ( ( W e. LMod /\\ U e. S ) -> .0. e. U )"),
        ("zu", "syl2anc", "w u zui"),
        ("zi", "elind", "zt zu"),
        ("n", "ne0d", "zi"),
        ("ei", "eqsn", "", f"|- ( {TIU} =/= (/) -> ( {DJ} <-> "
         f"A. x e. {TIU} x = .0. ) )"),
        ("e", "syl", "n ei"),
        ("ri", "ralin", "", f"|- ( A. x e. {TIU} x = .0. <-> {RAL} )"),
        ("qed", "bitrdi", "e ri"),
    ],
)

RAL2 = "A. x e. T A. y e. U ( x = y -> x = .0. )"

lssdisjral2 = dict(
    label="lssdisjral2", lean="Submodule.disjoint__def'", module=SLAT,
    text="Two subspaces meet only in zero exactly when any two equal "
    "vectors of them are zero.",
    dvlines=dvs(("x", "y"), ("W", "S", "T", "U", ".0.")),
    hyps=[HZ, HSS],
    concl=f"|- ( {C} -> ( {DJ} <-> {RAL2} ) )",
    steps=[
        ("d", "lssdisjral", "z s", f"|- ( {C} -> ( {DJ} <-> {RAL} ) )"),
        ("c", "eqcom", "", "|- ( x = y <-> y = x )"),
        ("c1", "imbi1i", "c",
         "|- ( ( x = y -> x = .0. ) <-> ( y = x -> x = .0. ) )"),
        ("c2", "ralbii", "c1",
         "|- ( A. y e. U ( x = y -> x = .0. ) <-> "
         "A. y e. U ( y = x -> x = .0. ) )"),
        ("h", "biidd", "", "|- ( y = x -> ( x = .0. <-> x = .0. ) )"),
        ("q", "ceqsralbv", "h",
         "|- ( A. y e. U ( y = x -> x = .0. ) <-> ( x e. U -> x = .0. ) )"),
        ("c3", "bitri", "c2 q"),
        ("c4", "ralbii", "c3", f"|- ( {RAL2} <-> {RAL} )"),
        ("qed", "bitr4di", "d c4"),
    ],
)


def disjel(label, lean, mine, other, text):
    """Returns the theorem that a vector of one of two disjoint subspaces
    lies in the other exactly when it is zero."""
    a = f"( {C} /\\ ( {DJ} /\\ X e. {mine} ) )"
    both = (f"( X e. T /\\ X e. U )")
    # ibar puts the known membership on the left, iba on the right.
    ib = "ibar" if mine == "T" else "iba"
    return dict(
        label=label, lean=lean, module=SLAT, text=text,
        hyps=[HZ],
        concl=f"|- ( {a} -> ( X e. {other} <-> X = .0. ) )",
        steps=[
            ("dj", "simprl", "", f"|- ( {a} -> {DJ} )"),
            ("xm", "simprr", "", f"|- ( {a} -> X e. {mine} )"),
            ("f2", "eleq2d", "dj",
             f"|- ( {a} -> ( X e. {TIU} <-> X e. {{ .0. }} ) )"),
            ("f3", "elin", "", f"|- ( X e. {TIU} <-> {both} )"),
            ("f6", "bitr3id", "f3 f2"),
            ("f4", "elsng", "",
             f"|- ( X e. {mine} -> ( X e. {{ .0. }} <-> X = .0. ) )"),
            ("f5", "syl", "xm f4"),
            ("f7", "bitrd", "f6 f5"),
            ("ibi", ib, "", f"|- ( X e. {mine} -> ( X e. {other} <-> "
             f"{both} ) )"),
            ("ib1", "syl", "xm ibi"),
            ("qed", "bitrd", "ib1 f7"),
        ],
    )


lssdisjel = disjel(
    "lssdisjel", "Submodule.mem__right__iff__eq__zero__of__disjoint", "T",
    "U", "A vector of the first of two subspaces meeting only in zero lies "
    "in the second exactly when it is zero.")
lssdisjel2 = disjel(
    "lssdisjel2", "Submodule.mem__left__iff__eq__zero__of__disjoint", "U",
    "T", "A vector of the second of two subspaces meeting only in zero lies "
    "in the first exactly when it is zero.")

D = f"( {C} /\\ x e. T )"
E = f"( {D} /\\ y e. U )"
Q = "( x = .0. /\\ y = .0. )"
IX = f"( {NW} ` x )"
QI = f"( x = .0. /\\ {IX} = .0. )"
RAL3 = f"A. x e. T A. y e. U ( ( x .+ y ) = .0. -> {Q} )"

lssdisjadd0 = dict(
    label="lssdisjadd0", lean="Submodule.disjoint__iff__add__eq__zero",
    module=SLAT,
    text="Two subspaces meet only in zero exactly when a sum of a vector of "
    "each is zero only if both are.",
    dvlines=dvs(("x", "y"), ("W", "S", "T", "U", ".0.", ".+")),
    hyps=[HP, HZ, HSS],
    concl=f"|- ( {C} -> ( {DJ} <-> {RAL3} ) )",
    steps=[
        eqid("b", VW),
        eqid("n", NW),
        ("w", "simpl1", "", f"|- ( {D} -> W e. LMod )"),
        ("t", "simpl2", "", f"|- ( {D} -> T e. S )"),
        ("u", "simpl3", "", f"|- ( {D} -> U e. S )"),
        ("x", "simpr", "", f"|- ( {D} -> x e. T )"),
        ("gi", "lmodgrp", "", "|- ( W e. LMod -> W e. Grp )"),
        ("g", "syl", "w gi"),
        ("ssi", "lssss", "b s", f"|- ( T e. S -> T C_ {VW} )"),
        ("ss", "syl", "t ssi"),
        ("xb", "sseldd", "ss x"),
        ("tsi", "lssss", "b s", f"|- ( U e. S -> U C_ {VW} )"),
        ("ts", "syl", "u tsi"),
        ("tse", "adantr", "ts", f"|- ( {E} -> U C_ {VW} )"),
        ("ye", "simpr", "", f"|- ( {E} -> y e. U )"),
        ("yb", "sseldd", "tse ye"),
        ("ge", "adantr", "g", f"|- ( {E} -> W e. Grp )"),
        ("xbe", "adantr", "xb", f"|- ( {E} -> x e. {VW} )"),
        ("ivi", "grpinvid1", "b p z n",
         f"|- ( ( W e. Grp /\\ x e. {VW} /\\ y e. {VW} ) -> "
         f"( {IX} = y <-> ( x .+ y ) = .0. ) )"),
        ("iv", "syl3anc", "ge xbe yb ivi"),
        ("ec", "eqcom", "", f"|- ( {IX} = y <-> y = {IX} )"),
        ("iv2", "bitr3di", "iv ec"),
        ("iv3", "imbi1d", "iv2",
         f"|- ( {E} -> ( ( ( x .+ y ) = .0. -> {Q} ) <-> "
         f"( y = {IX} -> {Q} ) ) )"),
        ("a1", "ralbidva", "iv3"),
        ("h0", "eqeq1", "", f"|- ( y = {IX} -> ( y = .0. <-> {IX} = .0. ) )"),
        ("h", "anbi2d", "h0", f"|- ( y = {IX} -> ( {Q} <-> {QI} ) )"),
        ("cq", "ceqsralbv", "h",
         f"|- ( A. y e. U ( y = {IX} -> {Q} ) <-> ( {IX} e. U -> {QI} ) )"),
        ("a2", "bitrdi", "a1 cq"),
        ("ugi", "lsssubg", "s",
         f"|- ( ( W e. LMod /\\ U e. S ) -> U e. {SGW} )"),
        ("ug", "syl2anc", "w u ugi"),
        ("tii", "subginvclb", "b n",
         f"|- ( ( U e. {SGW} /\\ x e. {VW} ) -> "
         f"( {IX} e. U <-> x e. U ) )"),
        ("ti", "syl2anc", "ug xb tii"),
        ("z0i", "grpinveq0", "b z n",
         f"|- ( ( W e. Grp /\\ x e. {VW} ) -> ( {IX} = .0. <-> x = .0. ) )"),
        ("z0", "syl2anc", "g xb z0i"),
        ("an", "anbi2d", "z0",
         f"|- ( {D} -> ( {QI} <-> ( x = .0. /\\ x = .0. ) ) )"),
        ("ai", "anidm", "", "|- ( ( x = .0. /\\ x = .0. ) <-> x = .0. )"),
        ("an2", "bitrdi", "an ai"),
        ("im", "imbi12d", "ti an2"),
        ("a3", "bitrd", "a2 im"),
        ("a4", "ralbidva", "a3"),
        ("dj", "lssdisjral", "z s", f"|- ( {C} -> ( {DJ} <-> {RAL} ) )"),
        ("qed", "bitr4d", "dj a4"),
    ],
)

SUMX = "E. y e. T E. z e. U x = ( y .+ z )"

lsmeqbas = dict(
    label="lsmeqbas", lean="Submodule.sup__eq__top__iff", module=SPAN,
    text="The sum of two subspaces is the whole space exactly when every "
    "vector is a sum of a vector of each.",
    dvlines=dvs(("x", "y", "z"), ("W", "S", "T", "U", "V", ".+", ".(+)")),
    hyps=[HV, HP, HSS, HSM],
    concl=f"|- ( {C} -> ( {TPU} = V <-> A. x e. V {SUMX} ) )",
    steps=base(C) + subg(C) + [
        ("tvi", "lssss", "v s", "|- ( T e. S -> T C_ V )"),
        ("tv", "syl", "t tvi"),
        ("uvi", "lssss", "v s", "|- ( U e. S -> U C_ V )"),
        ("uv", "syl", "u uvi"),
        ("gi", "lmodgrp", "", "|- ( W e. LMod -> W e. Grp )"),
        ("g", "syl", "w gi"),
        ("mdi", "grpmnd", "", "|- ( W e. Grp -> W e. Mnd )"),
        ("md", "syl", "g mdi"),
        ("svi", "lsmssv", "v m",
         f"|- ( ( W e. Mnd /\\ T C_ V /\\ U C_ V ) -> {TPU} C_ V )"),
        ("sv", "syl3anc", "md tv uv svi"),
        ("ibi", "ibar", "",
         f"|- ( {TPU} C_ V -> ( V C_ {TPU} <-> "
         f"( {TPU} C_ V /\\ V C_ {TPU} ) ) )"),
        ("ib", "syl", "sv ibi"),
        ("eq", "eqss", "",
         f"|- ( {TPU} = V <-> ( {TPU} C_ V /\\ V C_ {TPU} ) )"),
        ("e1", "bitr4di", "ib eq"),
        ("d", "dfss3", "", f"|- ( V C_ {TPU} <-> A. x e. V x e. {TPU} )"),
        ("eli", "lsmelval", "p m",
         f"|- ( ( T e. {SGW} /\\ U e. {SGW} ) -> "
         f"( x e. {TPU} <-> {SUMX} ) )"),
        ("el", "syl2anc", "tg ug eli"),
        ("r", "ralbidv", "el",
         f"|- ( {C} -> ( A. x e. V x e. {TPU} <-> A. x e. V {SUMX} ) )"),
        ("e2", "bitrid", "d r"),
        ("qed", "bitr3d", "e1 e2"),
    ],
)

MPO = "( y e. T , z e. U |-> ( y .+ z ) )"
HPH = ("h", "|- ( x = ( y .+ z ) -> ( ph <-> ps ) )")
DVQ = (dvs(("x", "y", "z"), ("W", "S", "T", "U", ".+", ".(+)"))
       + ["$d x ps $.", "$d y ph $.", "$d z ph $."])


def quant(label, lean, q, rnthm, eqthm, text):
    """Returns the theorem moving a quantifier over a sum of subspaces to
    the two summands."""
    return dict(
        label=label, lean=lean, module=SPAN, text=text,
        dvlines=DVQ,
        hyps=[HP, HSS, HSM, HPH],
        concl=f"|- ( {C} -> ( {q} x e. {TPU} ph <-> "
        f"{q} y e. T {q} z e. U ps ) )",
        steps=base(C) + subg(C) + [
            eqid("b", VW),
            ("vi", "lsmval", "b p m",
             f"|- ( ( T e. {SGW} /\\ U e. {SGW} ) -> {TPU} = ran {MPO} )"),
            ("v", "syl2anc", "tg ug vi"),
            ("r1", eqthm, "v",
             f"|- ( {C} -> ( {q} x e. {TPU} ph <-> {q} x e. ran {MPO} ph ) )"),
            ("o", "ovex", "", "|- ( y .+ z ) e. _V"),
            ("o1", "a1i", "o", "|- ( ( y e. T /\\ z e. U ) -> "
             "( y .+ z ) e. _V )"),
            ("o2", "rgen2", "o1",
             "|- A. y e. T A. z e. U ( y .+ z ) e. _V"),
            eqid("mp", MPO),
            ("rr", rnthm, "mp h",
             "|- ( A. y e. T A. z e. U ( y .+ z ) e. _V -> "
             f"( {q} x e. ran {MPO} ph <-> {q} y e. T {q} z e. U ps ) )"),
            ("r2", "ax-mp", "o2 rr"),
            ("qed", "bitrdi", "r1 r2"),
        ],
    )


lsmral = quant(
    "lsmral", "Submodule.forall__mem__sup", "A.", "ralrnmpo", "raleqdv",
    "A property holds for every vector of the sum of two subspaces exactly "
    "when it holds for every sum of a vector of each.")
lsmrex = quant(
    "lsmrex", "Submodule.exists__mem__sup", "E.", "rexrnmpo", "rexeqdv",
    "A property holds for some vector of the sum of two subspaces exactly "
    "when it holds for some sum of a vector of each.")

ALL = [lssdisjral, lssdisjral2, lssdisjel, lssdisjel2, lssdisjadd0, lsmeqbas,
       lsmral, lsmrex]
