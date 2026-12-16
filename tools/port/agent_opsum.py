"""Adding an index whose term may vanish, from Mathlib."""
AUTHOR = "opus"
FBASIC = "Mathlib.Algebra.BigOperators.Group.Finset.Basic"
U = "( A u. { M } )"
F = "( k e. A |-> X )"
FU = f"( k e. {U} |-> X )"
SUM = f"( G gsum {F} )"
SUMU = f"( G gsum {FU} )"
C1 = "( ph /\\ M e. A )"
C2 = "( ph /\\ -. M e. A )"

gsummptunz2 = dict(
    label="gsummptunz2", lean="Finset.sum__insert__of__eq__zero__if__notMem",
    module=FBASIC,
    text="Adding an index to a finite sum in a commutative monoid does not "
    "change the sum if the index is already there or its term vanishes.  "
    "Compare ~ gsummptunz .",
    dvlines=[f"$d k {v} $." for v in ["A", "B", "G", "M", "Y", "ph",
                                      ".0."]],
    hyps=[
        ("b", "|- B = ( Base ` G )"),
        ("z", "|- .0. = ( 0g ` G )"),
        ("g", "|- ( ph -> G e. CMnd )"),
        ("a", "|- ( ph -> A e. Fin )"),
        ("e", f"|- ( ( ph /\\ k e. {U} ) -> X e. B )"),
        ("s", "|- ( ( ph /\\ k = M ) -> X = Y )"),
        ("h", f"|- ( {C2} -> Y = .0. )"),
    ],
    concl=f"|- ( ph -> {SUMU} = {SUM} )",
    steps=[
        ("i1", "snssi", "", "|- ( M e. A -> { M } C_ A )"),
        ("i2", "ssequn2", "", f"|- ( {{ M }} C_ A <-> {U} = A )"),
        ("i3", "sylib", "i1 i2"),
        ("i4", "mpteq1d", "i3", f"|- ( M e. A -> {FU} = {F} )"),
        ("i5", "oveq2d", "i4", f"|- ( M e. A -> {SUMU} = {SUM} )"),
        ("c1", "adantl", "i5", f"|- ( {C1} -> {SUMU} = {SUM} )"),
        ("g2", "adantr", "g", f"|- ( {C2} -> G e. CMnd )"),
        ("a2", "adantr", "a", f"|- ( {C2} -> A e. Fin )"),
        ("e2", "adantlr", "e", f"|- ( ( {C2} /\\ k e. {U} ) -> X e. B )"),
        ("s2", "adantlr", "s", f"|- ( ( {C2} /\\ k = M ) -> X = Y )"),
        ("c2", "gsummptunz", "b z g2 a2 e2 s2 h",
         f"|- ( {C2} -> {SUMU} = {SUM} )"),
        ("qed", "pm2.61dan", "c1 c2"),
    ],
)

ALL = [gsummptunz2]
