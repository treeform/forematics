"""Complete lattices: strict order and characterizations of sSup and sInf."""
AUTHOR = "opus"
CLD = "Mathlib.Order.CompleteLattice.Defs"
CLB = "Mathlib.Order.CompleteLattice.Basic"
NAMES = {
    "b": "|- B = ( Base ` K )",
    "l": "|- .<_ = ( le ` K )",
    "s": "|- .< = ( lt ` K )",
    "u": "|- U = ( lub ` K )",
    "g": "|- G = ( glb ` K )",
    "t": "|- .1. = ( 1. ` K )",
}


def thm(label, lean, module, text, hyps, ante, concl, steps, dv=None):
    """Packs one closed order theorem."""
    d = dict(
        label=label, lean=lean, module=module, text=text,
        hyps=[(c, NAMES[c]) for c in hyps],
        concl=f"|- ( {ante} -> {concl} )", steps=steps,
    )
    if dv:
        d["dvlines"] = dv
    return d


def dvs(bound, others):
    """Returns distinct variable lines for bound variables."""
    lines = [f"$d {' '.join(bound)} $."] if len(bound) > 1 else []
    return lines + [f"$d {' '.join(bound)} {v} $." for v in others]


A = "( K e. CLat /\\ S C_ B /\\ X e. B )"
US = "( U ` S )"
GS = "( G ` S )"
BASE = [
    ("ak", "simp1", "", f"|- ( {A} -> K e. CLat )"),
    ("as", "simp2", "", f"|- ( {A} -> S C_ B )"),
    ("ax", "simp3", "", f"|- ( {A} -> X e. B )"),
]
KP = ("kp0", "clatpos", "", "|- ( K e. CLat -> K e. Poset )")

# sSup_lt_iff.
PU = "( z .< X /\\ A. y e. S y .<_ z )"
CU = f"( ( {A} /\\ z e. B ) /\\ {PU} )"
EU = f"( {A} /\\ {US} .< X )"
clatlublt = thm(
    "clatlublt", "sSup__lt__iff", CLD,
    "The supremum of a set is strictly less than an element iff some upper "
    "bound of the set is strictly less than that element.  Compare "
    "~ clatluble .",
    "blsu", A, f"( {US} .< X <-> E. z e. B {PU} )",
    BASE + [
        ("ac0", "clatlubcl", "b u", f"|- ( ( K e. CLat /\\ S C_ B ) -> "
         f"{US} e. B )"),
        ("ac", "syl2anc", "ak as ac0"),
        ("u0", "lubub", "b l u", f"|- ( ( K e. CLat /\\ S C_ B /\\ "
         f"y e. S ) -> y .<_ {US} )"),
        ("uk", "simpl1", "", f"|- ( ( {A} /\\ y e. S ) -> K e. CLat )"),
        ("us", "simpl2", "", f"|- ( ( {A} /\\ y e. S ) -> S C_ B )"),
        ("uy", "simpr", "", f"|- ( ( {A} /\\ y e. S ) -> y e. S )"),
        ("u1", "syl3anc", "uk us uy u0"),
        ("u2", "ralrimiva", "u1"),
        ("eo", "simpr", "", f"|- ( {EU} -> {US} .< X )"),
        ("ea", "adantr", "u2", f"|- ( {EU} -> A. y e. S y .<_ {US} )"),
        ("ec", "adantr", "ac", f"|- ( {EU} -> {US} e. B )"),
        ("ej", "jca", "eo ea"),
        ("q1", "breq1", "", f"|- ( z = {US} -> ( z .< X <-> {US} .< X ) )"),
        ("q2", "breq2", "", f"|- ( z = {US} -> ( y .<_ z <-> "
         f"y .<_ {US} ) )"),
        ("q3", "ralbidv", "q2", f"|- ( z = {US} -> ( A. y e. S y .<_ z "
         f"<-> A. y e. S y .<_ {US} ) )"),
        ("q4", "anbi12d", "q1 q3"),
        ("rs", "rspcev", "q4", f"|- ( ( {US} e. B /\\ ( {US} .< X /\\ "
         f"A. y e. S y .<_ {US} ) ) -> E. z e. B {PU} )"),
        ("e1", "syl2anc", "ec ej rs"),
        ("a", "ex", "e1"),
        ("dk", "ad2antrr", "ak", f"|- ( {CU} -> K e. CLat )"),
        ("ds", "ad2antrr", "as", f"|- ( {CU} -> S C_ B )"),
        ("dx", "ad2antrr", "ax", f"|- ( {CU} -> X e. B )"),
        ("dz", "simplr", "", f"|- ( {CU} -> z e. B )"),
        ("dl", "simprl", "", f"|- ( {CU} -> z .< X )"),
        ("dr", "simprr", "", f"|- ( {CU} -> A. y e. S y .<_ z )"),
        ("l0", "clatluble", "b l u", f"|- ( ( K e. CLat /\\ S C_ B /\\ "
         f"z e. B ) -> ( {US} .<_ z <-> A. y e. S y .<_ z ) )"),
        ("l1", "syl3anc", "dk ds dz l0"),
        ("l2", "mpbird", "dr l1"),
        KP,
        ("dp", "syl", "dk kp0"),
        ("dc", "syl2anc", "dk ds ac0"),
        ("d3", "3jca", "dc dz dx"),
        ("t0", "plelttr", "b l s", f"|- ( ( K e. Poset /\\ ( {US} e. B /\\ "
         f"z e. B /\\ X e. B ) ) -> ( ( {US} .<_ z /\\ z .< X ) -> "
         f"{US} .< X ) )"),
        ("t1", "syl2anc", "dp d3 t0"),
        ("t2", "mp2and", "l2 dl t1"),
        ("t3", "ex", "t2"),
        ("b", "rexlimdva", "t3"),
        ("qed", "impbid", "a b"),
    ],
    dv=dvs(["y", "z"], ["B", "K", "S", "U", "X", ".<_", ".<"]),
)

# lt_sInf_iff.
PG = "( X .< z /\\ A. y e. S z .<_ y )"
CG = f"( ( {A} /\\ z e. B ) /\\ {PG} )"
EG = f"( {A} /\\ X .< {GS} )"
clatltglb = thm(
    "clatltglb", "lt__sInf__iff", CLD,
    "An element is strictly less than the infimum of a set iff it is "
    "strictly less than some lower bound of the set.  This is the dual of "
    "~ clatlublt .",
    "blsg", A, f"( X .< {GS} <-> E. z e. B {PG} )",
    BASE + [
        ("ac0", "clatglbcl", "b g", f"|- ( ( K e. CLat /\\ S C_ B ) -> "
         f"{GS} e. B )"),
        ("ac", "syl2anc", "ak as ac0"),
        ("u0", "clatglble", "b l g", f"|- ( ( K e. CLat /\\ S C_ B /\\ "
         f"y e. S ) -> {GS} .<_ y )"),
        ("uk", "simpl1", "", f"|- ( ( {A} /\\ y e. S ) -> K e. CLat )"),
        ("us", "simpl2", "", f"|- ( ( {A} /\\ y e. S ) -> S C_ B )"),
        ("uy", "simpr", "", f"|- ( ( {A} /\\ y e. S ) -> y e. S )"),
        ("u1", "syl3anc", "uk us uy u0"),
        ("u2", "ralrimiva", "u1"),
        ("eo", "simpr", "", f"|- ( {EG} -> X .< {GS} )"),
        ("ea", "adantr", "u2", f"|- ( {EG} -> A. y e. S {GS} .<_ y )"),
        ("ec", "adantr", "ac", f"|- ( {EG} -> {GS} e. B )"),
        ("ej", "jca", "eo ea"),
        ("q1", "breq2", "", f"|- ( z = {GS} -> ( X .< z <-> X .< {GS} ) )"),
        ("q2", "breq1", "", f"|- ( z = {GS} -> ( z .<_ y <-> "
         f"{GS} .<_ y ) )"),
        ("q3", "ralbidv", "q2", f"|- ( z = {GS} -> ( A. y e. S z .<_ y "
         f"<-> A. y e. S {GS} .<_ y ) )"),
        ("q4", "anbi12d", "q1 q3"),
        ("rs", "rspcev", "q4", f"|- ( ( {GS} e. B /\\ ( X .< {GS} /\\ "
         f"A. y e. S {GS} .<_ y ) ) -> E. z e. B {PG} )"),
        ("e1", "syl2anc", "ec ej rs"),
        ("a", "ex", "e1"),
        ("dk", "ad2antrr", "ak", f"|- ( {CG} -> K e. CLat )"),
        ("ds", "ad2antrr", "as", f"|- ( {CG} -> S C_ B )"),
        ("dx", "ad2antrr", "ax", f"|- ( {CG} -> X e. B )"),
        ("dz", "simplr", "", f"|- ( {CG} -> z e. B )"),
        ("dl", "simprl", "", f"|- ( {CG} -> X .< z )"),
        ("dr", "simprr", "", f"|- ( {CG} -> A. y e. S z .<_ y )"),
        ("l0", "clatleglb", "b l g", f"|- ( ( K e. CLat /\\ z e. B /\\ "
         f"S C_ B ) -> ( z .<_ {GS} <-> A. y e. S z .<_ y ) )"),
        ("l1", "syl3anc", "dk dz ds l0"),
        ("l2", "mpbird", "dr l1"),
        KP,
        ("dp", "syl", "dk kp0"),
        ("dc", "syl2anc", "dk ds ac0"),
        ("d3", "3jca", "dx dz dc"),
        ("t0", "pltletr", "b l s", f"|- ( ( K e. Poset /\\ ( X e. B /\\ "
         f"z e. B /\\ {GS} e. B ) ) -> ( ( X .< z /\\ z .<_ {GS} ) -> "
         f"X .< {GS} ) )"),
        ("t1", "syl2anc", "dp d3 t0"),
        ("t2", "mp2and", "dl l2 t1"),
        ("t3", "ex", "t2"),
        ("b", "rexlimdva", "t3"),
        ("qed", "impbid", "a b"),
    ],
    dv=dvs(["y", "z"], ["B", "K", "S", "G", "X", ".<_", ".<"]),
)

# sSup_eq_of_forall_le_of_forall_lt_exists_gt.
P1U = "A. y e. S y .<_ X"
P2U = "A. z e. B ( z .< X -> E. y e. S z .< y )"
HU = f"( {A} /\\ ( {P1U} /\\ {P2U} ) )"
YU = f"( {HU} /\\ v e. S )"
clatlubeqlt = thm(
    "clatlubeqlt", "sSup__eq__of__forall__le__of__forall__lt__exists__gt",
    CLB,
    "An upper bound of a set such that every element strictly below it is "
    "strictly below some member of the set is the supremum of the set.  "
    "Compare ~ clatlubeqb .",
    "blsu", A, f"( ( {P1U} /\\ {P2U} ) -> {US} = X )",
    BASE + [
        ("hk", "adantr", "ak", f"|- ( {HU} -> K e. CLat )"),
        ("hs", "adantr", "as", f"|- ( {HU} -> S C_ B )"),
        ("hx", "adantr", "ax", f"|- ( {HU} -> X e. B )"),
        ("h1", "simprl", "", f"|- ( {HU} -> {P1U} )"),
        ("h2", "simprr", "", f"|- ( {HU} -> {P2U} )"),
        ("w0", "clatlubcl", "b u", f"|- ( ( K e. CLat /\\ S C_ B ) -> "
         f"{US} e. B )"),
        ("hw", "syl2anc", "hk hs w0"),
        KP,
        ("hp", "syl", "hk kp0"),
        ("l0", "clatluble", "b l u", f"|- ( ( K e. CLat /\\ S C_ B /\\ "
         f"X e. B ) -> ( {US} .<_ X <-> {P1U} ) )"),
        ("l1", "syl3anc", "hk hs hx l0"),
        ("le", "mpbird", "h1 l1"),
        ("yk", "adantr", "hk", f"|- ( {YU} -> K e. CLat )"),
        ("ys", "adantr", "hs", f"|- ( {YU} -> S C_ B )"),
        ("yy", "simpr", "", f"|- ( {YU} -> v e. S )"),
        ("yp", "adantr", "hp", f"|- ( {YU} -> K e. Poset )"),
        ("yw", "adantr", "hw", f"|- ( {YU} -> {US} e. B )"),
        ("yb", "sselda", "hs", f"|- ( {YU} -> v e. B )"),
        ("u0", "lubub", "b l u", f"|- ( ( K e. CLat /\\ S C_ B /\\ "
         f"v e. S ) -> v .<_ {US} )"),
        ("u1", "syl3anc", "yk ys yy u0"),
        ("n0", "pltnle", "b l s", f"|- ( ( ( K e. Poset /\\ {US} e. B /\\ "
         f"v e. B ) /\\ {US} .< v ) -> -. v .<_ {US} )"),
        ("n1", "ex", "n0"),
        ("n2", "con2d", "n1"),
        ("n3", "syl3anc", "yp yw yb n2"),
        ("n4", "mpd", "u1 n3"),
        ("n5", "ralrimiva", "n4"),
        ("rn", "ralnex", "", f"|- ( A. v e. S -. {US} .< v <-> "
         f"-. E. v e. S {US} .< v )"),
        ("n6", "sylib", "n5 rn"),
        ("c0", "breq2", "", f"|- ( v = y -> ( {US} .< v <-> {US} .< y ) )"),
        ("c1", "cbvrexvw", "c0", f"|- ( E. v e. S {US} .< v <-> "
         f"E. y e. S {US} .< y )"),
        ("n7", "sylnib", "n6 c1"),
        ("q1", "breq1", "", f"|- ( z = {US} -> ( z .< X <-> {US} .< X ) )"),
        ("q2", "breq1", "", f"|- ( z = {US} -> ( z .< y <-> "
         f"{US} .< y ) )"),
        ("q3", "rexbidv", "q2", f"|- ( z = {US} -> ( E. y e. S z .< y "
         f"<-> E. y e. S {US} .< y ) )"),
        ("q4", "imbi12d", "q1 q3"),
        ("rs", "rspcv", "q4", f"|- ( {US} e. B -> ( {P2U} -> ( {US} .< X "
         f"-> E. y e. S {US} .< y ) ) )"),
        ("m1", "sylc", "hw h2 rs"),
        ("m2", "mtod", "n7 m1"),
        ("o0", "pleval2", "b l s", f"|- ( ( K e. Poset /\\ {US} e. B /\\ "
         f"X e. B ) -> ( {US} .<_ X <-> ( {US} .< X \\/ {US} = X ) ) )"),
        ("o1", "syl3anc", "hp hw hx o0"),
        ("o2", "mpbid", "le o1"),
        ("o3", "ord", "o2"),
        ("o4", "mpd", "m2 o3"),
        ("qed", "ex", "o4"),
    ],
    dv=dvs(["v", "y", "z"], ["B", "K", "S", "U", "X", ".<_", ".<"]),
)

# sInf_eq_of_forall_ge_of_forall_gt_exists_lt.
P1G = "A. y e. S X .<_ y"
P2G = "A. z e. B ( X .< z -> E. y e. S y .< z )"
HG = f"( {A} /\\ ( {P1G} /\\ {P2G} ) )"
YG = f"( {HG} /\\ v e. S )"
clatglbeqlt = thm(
    "clatglbeqlt", "sInf__eq__of__forall__ge__of__forall__gt__exists__lt",
    CLB,
    "A lower bound of a set such that every element strictly above it is "
    "strictly above some member of the set is the infimum of the set.  This "
    "is the dual of ~ clatlubeqlt .",
    "blsg", A, f"( ( {P1G} /\\ {P2G} ) -> {GS} = X )",
    BASE + [
        ("hk", "adantr", "ak", f"|- ( {HG} -> K e. CLat )"),
        ("hs", "adantr", "as", f"|- ( {HG} -> S C_ B )"),
        ("hx", "adantr", "ax", f"|- ( {HG} -> X e. B )"),
        ("h1", "simprl", "", f"|- ( {HG} -> {P1G} )"),
        ("h2", "simprr", "", f"|- ( {HG} -> {P2G} )"),
        ("w0", "clatglbcl", "b g", f"|- ( ( K e. CLat /\\ S C_ B ) -> "
         f"{GS} e. B )"),
        ("hw", "syl2anc", "hk hs w0"),
        KP,
        ("hp", "syl", "hk kp0"),
        ("l0", "clatleglb", "b l g", f"|- ( ( K e. CLat /\\ X e. B /\\ "
         f"S C_ B ) -> ( X .<_ {GS} <-> {P1G} ) )"),
        ("l1", "syl3anc", "hk hx hs l0"),
        ("le", "mpbird", "h1 l1"),
        ("yk", "adantr", "hk", f"|- ( {YG} -> K e. CLat )"),
        ("ys", "adantr", "hs", f"|- ( {YG} -> S C_ B )"),
        ("yy", "simpr", "", f"|- ( {YG} -> v e. S )"),
        ("yp", "adantr", "hp", f"|- ( {YG} -> K e. Poset )"),
        ("yw", "adantr", "hw", f"|- ( {YG} -> {GS} e. B )"),
        ("yb", "sselda", "hs", f"|- ( {YG} -> v e. B )"),
        ("u0", "clatglble", "b l g", f"|- ( ( K e. CLat /\\ S C_ B /\\ "
         f"v e. S ) -> {GS} .<_ v )"),
        ("u1", "syl3anc", "yk ys yy u0"),
        ("n0", "pltnle", "b l s", f"|- ( ( ( K e. Poset /\\ v e. B /\\ "
         f"{GS} e. B ) /\\ v .< {GS} ) -> -. {GS} .<_ v )"),
        ("n1", "ex", "n0"),
        ("n2", "con2d", "n1"),
        ("n3", "syl3anc", "yp yb yw n2"),
        ("n4", "mpd", "u1 n3"),
        ("n5", "ralrimiva", "n4"),
        ("rn", "ralnex", "", f"|- ( A. v e. S -. v .< {GS} <-> "
         f"-. E. v e. S v .< {GS} )"),
        ("n6", "sylib", "n5 rn"),
        ("c0", "breq1", "", f"|- ( v = y -> ( v .< {GS} <-> y .< {GS} ) )"),
        ("c1", "cbvrexvw", "c0", f"|- ( E. v e. S v .< {GS} <-> "
         f"E. y e. S y .< {GS} )"),
        ("n7", "sylnib", "n6 c1"),
        ("q1", "breq2", "", f"|- ( z = {GS} -> ( X .< z <-> X .< {GS} ) )"),
        ("q2", "breq2", "", f"|- ( z = {GS} -> ( y .< z <-> "
         f"y .< {GS} ) )"),
        ("q3", "rexbidv", "q2", f"|- ( z = {GS} -> ( E. y e. S y .< z "
         f"<-> E. y e. S y .< {GS} ) )"),
        ("q4", "imbi12d", "q1 q3"),
        ("rs", "rspcv", "q4", f"|- ( {GS} e. B -> ( {P2G} -> ( X .< {GS} "
         f"-> E. y e. S y .< {GS} ) ) )"),
        ("m1", "sylc", "hw h2 rs"),
        ("m2", "mtod", "n7 m1"),
        ("o0", "pleval2", "b l s", f"|- ( ( K e. Poset /\\ X e. B /\\ "
         f"{GS} e. B ) -> ( X .<_ {GS} <-> ( X .< {GS} \\/ X = {GS} ) ) )"),
        ("o1", "syl3anc", "hp hx hw o0"),
        ("o2", "mpbid", "le o1"),
        ("o3", "ord", "o2"),
        ("o4", "mpd", "m2 o3"),
        ("o5", "eqcomd", "o4"),
        ("qed", "ex", "o5"),
    ],
    dv=dvs(["v", "y", "z"], ["B", "K", "S", "G", "X", ".<_", ".<"]),
)

A4 = "( K e. CLat /\\ S C_ B /\\ ( S =/= (/) /\\ ( G ` S ) = .1. ) )"
clatglbeq1sn = thm(
    "clatglbeq1sn", None, None,
    "A nonempty set whose infimum is the greatest element is the singleton "
    "of the greatest element.  This is the dual of ~ clatlubeq0sn , which "
    "ports eq__singleton__bot__of__sSup__eq__bot__of__nonempty; Mathlib "
    "generates this dual without writing its name.",
    "bgt", A4, "S = { .1. }",
    [
        ("k", "simp1", "", f"|- ( {A4} -> K e. CLat )"),
        ("s", "simp2", "", f"|- ( {A4} -> S C_ B )"),
        ("n", "simp3l", "", f"|- ( {A4} -> S =/= (/) )"),
        ("e", "simp3r", "", f"|- ( {A4} -> {GS} = .1. )"),
        ("a0", "clatglbeq1", "b g t", f"|- ( ( K e. CLat /\\ S C_ B ) -> "
         f"( {GS} = .1. <-> A. y e. S y = .1. ) )"),
        ("a", "syl2anc", "k s a0"),
        ("a1", "mpbid", "e a"),
        ("b0", "eqsn", "", "|- ( S =/= (/) -> ( S = { .1. } <-> "
         "A. y e. S y = .1. ) )"),
        ("b", "syl", "n b0"),
        ("qed", "mpbird", "a1 b"),
    ],
    dv=dvs(["y"], ["B", "K", "S", "G", ".1."]),
)

ALL = [clatlublt, clatltglb, clatlubeqlt, clatglbeqlt, clatglbeq1sn]
