"""Membership cancellation laws for subgroups from Mathlib."""
AUTHOR = "opus"
SDEFS = "Mathlib.Algebra.Group.Subgroup.Defs"
SBASIC = "Mathlib.Algebra.Group.Subgroup.Basic"
HB = "|- B = ( Base ` G )"
HP = "|- .+ = ( +g ` G )"
HI = "|- I = ( invg ` G )"
HM = "|- .- = ( -g ` G )"
SG = "S e. ( SubGrp ` G )"
NG = "( invg ` G )"
NEQ = ("n", "eqid", "", f"|- {NG} = {NG}")


def inv(a, n="I"):
    """Returns the inverse of an expression."""
    return f"( {n} ` {a} )"


def add(a, b):
    """Returns the sum of two expressions."""
    return f"( {a} .+ {b} )"


A2 = f"( {SG} /\\ X e. B )"
subginvclb = dict(
    label="subginvclb", lean="inv__mem__iff", module=SDEFS,
    text="An element of a group is in a subgroup iff its inverse is.  "
    "Biconditional form of ~ subginvcl .",
    hyps=[("b", HB), ("i", HI)],
    concl=f"|- ( {A2} -> ( {inv('X')} e. S <-> X e. S ) )",
    steps=[
        ("s", "simpl", "", f"|- ( {A2} -> {SG} )"),
        ("x", "simpr", "", f"|- ( {A2} -> X e. B )"),
        ("gi", "subgrcl", "", f"|- ( {SG} -> G e. Grp )"),
        ("g", "syl", "s gi"),
        ("ei", "grpinvinv", "b i",
         f"|- ( ( G e. Grp /\\ X e. B ) -> {inv(inv('X'))} = X )"),
        ("e", "syl2anc", "g x ei"),
        ("e2", "adantr", "e",
         f"|- ( ( {A2} /\\ {inv('X')} e. S ) -> "
         f"{inv(inv('X'))} = X )"),
        ("ci", "subginvcl", "i",
         f"|- ( ( {SG} /\\ {inv('X')} e. S ) -> {inv(inv('X'))} e. S )"),
        ("c", "adantlr", "ci",
         f"|- ( ( {A2} /\\ {inv('X')} e. S ) -> {inv(inv('X'))} e. S )"),
        ("d1", "eqeltrrd", "e2 c"),
        ("di", "subginvcl", "i",
         f"|- ( ( {SG} /\\ X e. S ) -> {inv('X')} e. S )"),
        ("d2", "adantlr", "di",
         f"|- ( ( {A2} /\\ X e. S ) -> {inv('X')} e. S )"),
        ("qed", "impbida", "d1 d2"),
    ],
)

A3 = f"( {SG} /\\ X e. S /\\ Y e. B )"


def cancel(label, lean, text, xy, undo, canl):
    """Packs a cancellation law: with X in S, a sum is in S iff Y is."""
    hx = f"( {A3} /\\ {xy} e. S )"
    hy = f"( {A3} /\\ Y e. S )"
    nx = inv("X", NG)
    first, second = ("X", "Y") if canl else ("Y", "X")
    if canl:
        cl = f"( ( {SG} /\\ {nx} e. S /\\ {xy} e. S ) -> {undo} e. S )"
    else:
        cl = f"( ( {SG} /\\ {xy} e. S /\\ {nx} e. S ) -> {undo} e. S )"
    return dict(
        label=label, lean=lean, module=SDEFS, text=text,
        hyps=[("b", HB), ("p", HP)],
        concl=f"|- ( {A3} -> ( {xy} e. S <-> Y e. S ) )",
        steps=[
            NEQ,
            ("s", "simpl1", "", f"|- ( {hx} -> {SG} )"),
            ("x", "simpl2", "", f"|- ( {hx} -> X e. S )"),
            ("y", "simpl3", "", f"|- ( {hx} -> Y e. B )"),
            ("xy", "simpr", "", f"|- ( {hx} -> {xy} e. S )"),
            ("ixi", "subginvcl", "n",
             f"|- ( ( {SG} /\\ X e. S ) -> {nx} e. S )"),
            ("ix", "syl2anc", "s x ixi"),
            ("ci", "subgcl", "p", f"|- {cl}"),
            ("c", "syl3anc", "s ix xy ci" if canl else "s xy ix ci"),
            ("gi", "subgrcl", "", f"|- ( {SG} -> G e. Grp )"),
            ("g", "syl", "s gi"),
            ("ssi", "subgss", "b", f"|- ( {SG} -> S C_ B )"),
            ("ss", "syl", "s ssi"),
            ("xb", "sseldd", "ss x"),
            ("ei", "grpinvmulcanl" if canl else "grpmulinvcanr", "b p n",
             f"|- ( ( G e. Grp /\\ {first} e. B /\\ {second} e. B ) -> "
             f"{undo} = Y )"),
            ("e", "syl3anc", "g xb y ei" if canl else "g y xb ei"),
            ("d1", "eqeltrrd", "e c"),
            ("s2", "simpl1", "", f"|- ( {hy} -> {SG} )"),
            ("x2", "simpl2", "", f"|- ( {hy} -> X e. S )"),
            ("y2", "simpr", "", f"|- ( {hy} -> Y e. S )"),
            ("ri", "subgcl", "p",
             f"|- ( ( {SG} /\\ {first} e. S /\\ {second} e. S ) -> "
             f"{xy} e. S )"),
            ("d2", "syl3anc", "s2 x2 y2 ri" if canl else "s2 y2 x2 ri"),
            ("qed", "impbida", "d1 d2"),
        ],
    )


subgaddclb1 = cancel(
    "subgaddclb1", "mul__mem__cancel__left",
    "Adding an element of a subgroup on the left does not change "
    "membership in the subgroup.  Compare ~ subgcl .",
    add("X", "Y"), add(inv("X", NG), add("X", "Y")), True,
)

subgaddclb2 = cancel(
    "subgaddclb2", "mul__mem__cancel__right",
    "Adding an element of a subgroup on the right does not change "
    "membership in the subgroup.  Compare ~ subgcl .",
    add("Y", "X"), add(add("Y", "X"), inv("X", NG)), False,
)

A3B = f"( {SG} /\\ X e. B /\\ Y e. B )"
XY = "( X .- Y )"
YX = "( Y .- X )"
subgsubcomb = dict(
    label="subgsubcomb", lean="div__mem__comm__iff", module=SBASIC,
    text="The difference of two group elements is in a subgroup iff the "
    "difference taken the other way round is.",
    hyps=[("b", HB), ("m", HM)],
    concl=f"|- ( {A3B} -> ( {XY} e. S <-> {YX} e. S ) )",
    steps=[
        NEQ,
        ("s", "simp1", "", f"|- ( {A3B} -> {SG} )"),
        ("x", "simp2", "", f"|- ( {A3B} -> X e. B )"),
        ("y", "simp3", "", f"|- ( {A3B} -> Y e. B )"),
        ("gi", "subgrcl", "", f"|- ( {SG} -> G e. Grp )"),
        ("g", "syl", "s gi"),
        ("ci", "grpsubcl", "b m",
         f"|- ( ( G e. Grp /\\ X e. B /\\ Y e. B ) -> {XY} e. B )"),
        ("c", "syl3anc", "g x y ci"),
        ("ei", "grpinvsub", "b m n",
         f"|- ( ( G e. Grp /\\ X e. B /\\ Y e. B ) -> "
         f"{inv(XY, NG)} = {YX} )"),
        ("e", "syl3anc", "g x y ei"),
        ("ii", "subginvclb", "b n",
         f"|- ( ( {SG} /\\ {XY} e. B ) -> "
         f"( {inv(XY, NG)} e. S <-> {XY} e. S ) )"),
        ("i", "syl2anc", "s c ii"),
        ("el", "eleq1d", "e", f"|- ( {A3B} -> "
         f"( {inv(XY, NG)} e. S <-> {YX} e. S ) )"),
        ("qed", "bitr3d", "i el"),
    ],
)

C1 = f"( ( {SG} /\\ y e. S ) /\\ ps )"
C2 = f"( ( {SG} /\\ x e. S ) /\\ ph )"
IY = inv("y")
IX = inv("x")
subgrexinv = dict(
    label="subgrexinv", lean="exists__inv__mem__iff__exists__mem",
    module=SDEFS,
    text="A property holds for some element of a subgroup iff it holds "
    "for the inverse of some element of the subgroup.",
    dvlines=["$d x y $.", "$d x G $.", "$d x I $.", "$d x S $.",
             "$d x ps $.", "$d y G $.", "$d y I $.", "$d y S $.",
             "$d y ph $."],
    hyps=[("i", HI), ("s", f"|- ( x = {IY} -> ( ph <-> ps ) )")],
    concl=f"|- ( {SG} -> ( E. y e. S ps <-> E. x e. S ph ) )",
    steps=[
        ("a1", "simpll", "", f"|- ( {C1} -> {SG} )"),
        ("a2", "simplr", "", f"|- ( {C1} -> y e. S )"),
        ("a3i", "subginvcl", "i",
         f"|- ( ( {SG} /\\ y e. S ) -> {IY} e. S )"),
        ("a3", "syl2anc", "a1 a2 a3i"),
        ("a4", "adantl", "s",
         f"|- ( ( {C1} /\\ x = {IY} ) -> ( ph <-> ps ) )"),
        ("a5", "simpr", "", f"|- ( {C1} -> ps )"),
        ("a6", "rspcedvd", "a3 a4 a5",
         f"|- ( {C1} -> E. x e. S ph )"),
        ("a7", "ex", "a6"),
        ("a", "rexlimdva", "a7",
         f"|- ( {SG} -> ( E. y e. S ps -> E. x e. S ph ) )"),
        ("b1", "simpll", "", f"|- ( {C2} -> {SG} )"),
        ("b2", "simplr", "", f"|- ( {C2} -> x e. S )"),
        ("b3i", "subginvcl", "i",
         f"|- ( ( {SG} /\\ x e. S ) -> {IX} e. S )"),
        ("b3", "syl2anc", "b1 b2 b3i"),
        ("gi", "subgrcl", "", f"|- ( {SG} -> G e. Grp )"),
        ("g", "syl", "b1 gi"),
        ("ssi", "subgss", "bb", f"|- ( {SG} -> S C_ ( Base ` G ) )"),
        ("ss", "syl", "b1 ssi"),
        ("xb", "sseldd", "ss b2"),
        ("e1i", "grpinvinv", "bb i",
         f"|- ( ( G e. Grp /\\ x e. ( Base ` G ) ) -> "
         f"{inv(IX)} = x )"),
        ("e1", "syl2anc", "g xb e1i"),
        ("e2", "fveq2", "",
         f"|- ( y = {IX} -> {IY} = {inv(IX)} )"),
        ("e3", "sylan9eqr", "e2 e1",
         f"|- ( ( {C2} /\\ y = {IX} ) -> {IY} = x )"),
        ("e4", "eqcomd", "e3"),
        ("e5", "syl", "e4 s"),
        ("e6", "bicomd", "e5"),
        ("b5", "simpr", "", f"|- ( {C2} -> ph )"),
        ("b6", "rspcedvd", "b3 e6 b5",
         f"|- ( {C2} -> E. y e. S ps )"),
        ("b7", "ex", "b6"),
        ("b", "rexlimdva", "b7",
         f"|- ( {SG} -> ( E. x e. S ph -> E. y e. S ps ) )"),
        ("qed", "impbid", "a b"),
    ],
)
subgrexinv["steps"].insert(
    0, ("bb", "eqid", "", "|- ( Base ` G ) = ( Base ` G )"))

ALL = [subginvclb, subgaddclb1, subgaddclb2, subgsubcomb, subgrexinv]
