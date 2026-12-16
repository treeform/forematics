"""Order of an element of a finite group against the group order."""
AUTHOR = "opus"
OOE = "Mathlib.GroupTheory.OrderOfElement"
HB = ("b", "|- X = ( Base ` G )")
HO = ("o", "|- O = ( od ` G )")
HT = ("t", "|- .x. = ( .g ` G )")
HZ = ("z", "|- .0. = ( 0g ` G )")
C = "( G e. Grp /\\ X e. Fin /\\ A e. X )"
OA, HX = "( O ` A )", "( # ` X )"
OG = "( od ` G )"

odlehash = dict(
    label="odlehash", lean="orderOf__le__card", module=OOE,
    text="The order of an element of a finite group is at most the order "
    "of the group.  Compare ~ oddvds2 .",
    hyps=[HB, HO],
    concl=f"|- ( {C} -> {OA} <_ {HX} )",
    steps=[
        ("d", "oddvds2", "b o", f"|- ( {C} -> {OA} || {HX} )"),
        ("n", "odcl2", "b o", f"|- ( {C} -> {OA} e. NN )"),
        ("nz", "nnzd", "n"),
        ("f", "simp2", "", f"|- ( {C} -> X e. Fin )"),
        ("a", "simp3", "", f"|- ( {C} -> A e. X )"),
        ("n0", "ne0d", "a", f"|- ( {C} -> X =/= (/) )"),
        ("hn0", "hashnncl", "",
         f"|- ( X e. Fin -> ( {HX} e. NN <-> X =/= (/) ) )"),
        ("hn1", "syl", "f hn0"),
        ("hn", "mpbird", "n0 hn1"),
        ("le0", "dvdsle", "", f"|- ( ( {OA} e. ZZ /\\ {HX} e. NN ) -> "
         f"( {OA} || {HX} -> {OA} <_ {HX} ) )"),
        ("le", "syl2anc", "nz hn le0"),
        ("qed", "mpd", "d le"),
    ],
)

odfiid = dict(
    label="odfiid", lean="pow__card__eq__one'", module=OOE,
    text="The order of a finite group, as a multiple, annihilates every "
    "element of the group.  Compare ~ oddvds2 and ~ odid .",
    hyps=[HB, HT, HZ],
    concl=f"|- ( {C} -> ( {HX} .x. A ) = .0. )",
    steps=[
        ("oe", "eqid", "", f"|- {OG} = {OG}"),
        ("d", "oddvds2", "b oe",
         f"|- ( {C} -> ( {OG} ` A ) || {HX} )"),
        ("g", "simp1", "", f"|- ( {C} -> G e. Grp )"),
        ("f", "simp2", "", f"|- ( {C} -> X e. Fin )"),
        ("a", "simp3", "", f"|- ( {C} -> A e. X )"),
        ("h0", "hashcl", "", f"|- ( X e. Fin -> {HX} e. NN0 )"),
        ("h", "syl", "f h0"),
        ("hz", "nn0zd", "h"),
        ("b0", "oddvds", "b oe t z", f"|- ( ( G e. Grp /\\ A e. X /\\ "
         f"{HX} e. ZZ ) -> ( ( {OG} ` A ) || {HX} <-> "
         f"( {HX} .x. A ) = .0. ) )"),
        ("bi", "syl3anc", "g a hz b0"),
        ("qed", "mpbid", "d bi"),
    ],
)

SS = "S e. ( SubGrp ` G )"
CS = f"( {SS} /\\ S e. Fin /\\ A e. S )"
HS = "( # ` S )"
odsuble = dict(
    label="odsuble", lean="Subgroup.orderOf__le__card", module=OOE,
    text="The order of an element of a finite subgroup is at most the "
    "order of the subgroup.  Compare ~ odsubdvds .",
    hyps=[HO],
    concl=f"|- ( {CS} -> {OA} <_ {HS} )",
    steps=[
        ("d", "odsubdvds", "o", f"|- ( {CS} -> {OA} || {HS} )"),
        ("s", "simp1", "", f"|- ( {CS} -> {SS} )"),
        ("f", "simp2", "", f"|- ( {CS} -> S e. Fin )"),
        ("a", "simp3", "", f"|- ( {CS} -> A e. S )"),
        ("be", "eqid", "", "|- ( Base ` G ) = ( Base ` G )"),
        ("ss0", "subgss", "be", f"|- ( {SS} -> S C_ ( Base ` G ) )"),
        ("ss", "syl", "s ss0"),
        ("ab", "sseldd", "ss a", f"|- ( {CS} -> A e. ( Base ` G ) )"),
        ("c0", "odcl", "be o", f"|- ( A e. ( Base ` G ) -> {OA} e. NN0 )"),
        ("c", "syl", "ab c0"),
        ("cz", "nn0zd", "c"),
        ("n0", "ne0d", "a", f"|- ( {CS} -> S =/= (/) )"),
        ("hn0", "hashnncl", "",
         f"|- ( S e. Fin -> ( {HS} e. NN <-> S =/= (/) ) )"),
        ("hn1", "syl", "f hn0"),
        ("hn", "mpbird", "n0 hn1"),
        ("le0", "dvdsle", "", f"|- ( ( {OA} e. ZZ /\\ {HS} e. NN ) -> "
         f"( {OA} || {HS} -> {OA} <_ {HS} ) )"),
        ("le", "syl2anc", "cz hn le0"),
        ("qed", "mpd", "d le"),
    ],
)

ALL = [odlehash, odfiid, odsuble]
