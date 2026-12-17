"""Bijections between subsets, from Mathlib's Data.Set.Function."""
AUTHOR = "opus"
FUN = "Mathlib.Data.Set.Function"
FA, GB = "( F |` A )", "( G |` B )"
GF = "( ( G o. F ) |` A )"
T1 = f"( {GB} : B -1-1-onto-> C /\\ {FA} : A -1-1-onto-> B )"
f1oresco = dict(
    label="f1oresco", lean="Set.BijOn.comp", module=FUN,
    text="If ` F ` maps ` A ` bijectively onto ` B ` and ` G ` maps ` B ` "
    "bijectively onto ` C ` , then ` ( G o. F ) ` maps ` A ` bijectively "
    "onto ` C ` .  Compare ~ f1oco and ~ funcnvresco .",
    hyps=[],
    concl=f"|- ( {T1} -> {GF} : A -1-1-onto-> C )",
    steps=[
        ("co", "f1oco", "",
         f"|- ( {T1} -> ( {GB} o. {FA} ) : A -1-1-onto-> C )"),
        ("r", "simpr", "", f"|- ( {T1} -> {FA} : A -1-1-onto-> B )"),
        ("r1", "f1ofo", "", f"|- ( {FA} : A -1-1-onto-> B -> "
         f"{FA} : A -onto-> B )"),
        ("r2", "syl", "r r1"),
        ("r3", "forn", "", f"|- ( {FA} : A -onto-> B -> ran {FA} = B )"),
        ("r4", "syl", "r2 r3"),
        ("ss", "eqimssd", "r4"),
        ("c0", "cores", "", f"|- ( ran {FA} C_ B -> ( {GB} o. {FA} ) = "
         f"( G o. {FA} ) )"),
        ("c", "syl", "ss c0"),
        ("a", "resco", "", f"|- {GF} = ( G o. {FA} )"),
        ("d", "eqtr4id", "a c"),
        ("e", "f1oeq1d", "d", f"|- ( {T1} -> ( {GF} : A -1-1-onto-> C <-> "
         f"( {GB} o. {FA} ) : A -1-1-onto-> C ) )"),
        ("qed", "mpbird", "co e"),
    ],
)

ALL = [f1oresco]
