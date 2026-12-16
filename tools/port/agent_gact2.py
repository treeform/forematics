"""Orbits of the action restricted to a subgroup, from Mathlib."""
AUTHOR = "opus"
GDEFS = "Mathlib.GroupTheory.GroupAction.Defs"
HB = ("b", "|- X = ( Base ` G )")
# The newlines keep the hypothesis lines under 80 characters, as in gaorb.
HO = ("o", "|- .~ = { <. x , y >. |\n      "
      "( { x , y } C_ Y /\\ E. g e. X ( g .(+) x ) = y ) }")
T = "( .(+) |` ( S X. Y ) )"
BH = "( Base ` H )"
HR = ("r", "|- R = { <. x , y >. | ( { x , y } C_ Y /\\\n      "
      f"E. g e. {BH} ( g {T} x ) = y ) }}")
HH = ("h", "|- H = ( G |`s S )")
GA = ".(+) e. ( G GrpAct Y )"
SG = "S e. ( SubGrp ` G )"
C = f"( {GA} /\\ {SG} /\\ A e. Y )"
CH = f"( {C} /\\ h e. {BH} )"
VARS = ("A", "B", "G", "H", "R", "S", "X", "Y", ".(+)", ".~")
DV = [f"$d g h x y {v} $." for v in VARS] + ["$d g h x y $."]
OR = "[ A ] R"
OA = "[ A ] .~"
EH = f"E. h e. {BH} ( h {T} A ) = B"
EG = f"E. h e. {BH} ( h .(+) A ) = B"
EX = "E. h e. X ( h .(+) A ) = B"

gaorbsubg = dict(
    label="gaorbsubg", lean="MulAction.mem__orbit__of__mem__orbit__subgroup",
    module=GDEFS,
    text="A point in the orbit for the action restricted to a subgroup, as "
    "in ~ gasubg , lies in the orbit for the whole group.",
    dvlines=DV,
    hyps=[HO, HR, HB, HH],
    concl=f"|- ( ( {C} /\\ B e. {OR} ) -> B e. {OA} )",
    steps=[
        ("ga", "simp1", "", f"|- ( {C} -> {GA} )"),
        ("sg", "simp2", "", f"|- ( {C} -> {SG} )"),
        ("ay", "simp3", "", f"|- ( {C} -> A e. Y )"),
        ("t1", "gasubg", "h",
         f"|- ( ( {GA} /\\ {SG} ) -> {T} e. ( H GrpAct Y ) )"),
        ("t2", "syl2anc", "ga sg t1"),
        ("eb", "eqid", "", f"|- {BH} = {BH}"),
        ("o1", "gaorbel", "r eb",
         f"|- ( ( {T} e. ( H GrpAct Y ) /\\ A e. Y ) -> "
         f"( B e. {OR} <-> {EH} ) )"),
        ("o2", "syl2anc", "t2 ay o1"),
        ("o3", "biimpd", "o2"),
        ("sbi", "subgbas", "h", f"|- ( {SG} -> S = {BH} )"),
        ("sb", "syl", "sg sbi"),
        ("hb", "simpr", "", f"|- ( {CH} -> h e. {BH} )"),
        ("sbh", "adantr", "sb", f"|- ( {CH} -> S = {BH} )"),
        ("hs", "eleqtrrd", "hb sbh"),
        ("ayh", "adantr", "ay", f"|- ( {CH} -> A e. Y )"),
        ("ovi", "ovres", "",
         f"|- ( ( h e. S /\\ A e. Y ) -> ( h {T} A ) = ( h .(+) A ) )"),
        ("ov", "syl2anc", "hs ayh ovi"),
        ("eq", "eqeq1d", "ov",
         f"|- ( {CH} -> ( ( h {T} A ) = B <-> ( h .(+) A ) = B ) )"),
        ("eq2", "biimpd", "eq"),
        ("r1", "reximdva", "eq2", f"|- ( {C} -> ( {EH} -> {EG} ) )"),
        ("ssi", "subgss", "b", f"|- ( {SG} -> S C_ X )"),
        ("ss", "syl", "sg ssi"),
        ("ss2", "eqsstrrd", "sb ss"),
        ("r2", "ssrexv", "", f"|- ( {BH} C_ X -> ( {EG} -> {EX} ) )"),
        ("r3", "syl", "ss2 r2"),
        ("g1", "gaorbel", "o b",
         f"|- ( ( {GA} /\\ A e. Y ) -> ( B e. {OA} <-> {EX} ) )"),
        ("g2", "syl2anc", "ga ay g1"),
        ("g3", "biimprd", "g2"),
        ("s1", "syld", "o3 r1"),
        ("s2", "syld", "s1 r3"),
        ("s3", "syld", "s2 g3"),
        ("qed", "imp", "s3"),
    ],
)

gaorbsubgss = dict(
    label="gaorbsubgss", lean="MulAction.orbit__subgroup__subset",
    module=GDEFS,
    text="The orbit for the action restricted to a subgroup, as in "
    "~ gasubg , is contained in the orbit for the whole group.",
    dvlines=DV + [f"$d z {v} $." for v in VARS] + ["$d g h x y z $."],
    hyps=[HO, HR, HB, HH],
    concl=f"|- ( {C} -> {OR} C_ {OA} )",
    steps=[
        ("a", "gaorbsubg", "o r b h",
         f"|- ( ( {C} /\\ z e. {OR} ) -> z e. {OA} )"),
        ("b0", "ex", "a"),
        ("qed", "ssrdv", "b0"),
    ],
)

ALL = [gaorbsubg, gaorbsubgss]
