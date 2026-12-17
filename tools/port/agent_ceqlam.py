"""Equivalence of lambda definability and partial recursiveness."""
AUTHOR = "fable"

ALL = [
    dict(
        label="partrecsslamdef",
        lean=None,
        text=(
            "Every partial recursive function is lambda definable.  It "
            "follows from the Kleene normal form theorem ~ partrecssklnf "
            "and ~ klnfsslamdef .  The converse is ~ lamdefsspartrec ."
        ),
        hyps=[],
        concl="|- PartRec C_ LamDef",
        steps=[
            ("a", "partrecssklnf", ""),
            ("b", "klnfsslamdef", ""),
            ("c", "sstri", "a b", "|- PartRec C_ LamDef"),
        ],
    ),
    dict(
        label="lamdefeq",
        lean=None,
        text=(
            "Church's side of the Church-Turing equivalence:  a partial "
            "function on the nonnegative integers is lambda definable if "
            "and only if it is partial recursive.  See ~ lamdefsspartrec "
            "and ~ partrecsslamdef ."
        ),
        hyps=[],
        concl="|- LamDef = PartRec",
        steps=[
            ("a", "lamdefsspartrec", ""),
            ("b", "partrecsslamdef", ""),
            ("c", "eqssi", "a b", "|- LamDef = PartRec"),
        ],
    ),
]
