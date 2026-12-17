"""Compact sets of real numbers, from Mathlib.Topology.Order.Compact.

A compact set of reals is a set ` S C_ RR ` with `( K |`t S ) e. Comp` for
the standard topology ` K `.  The proofs apply ~ evth , ~ evth2 and ~ bndth
to the identity function on ` S `.
"""
AUTHOR = "opus"
OCMP = "Mathlib.Topology.Order.Compact"
HK = ("1", "|- K = ( topGen ` ran (,) )")
KS = "( K |`t S )"
US = f"U. {KS}"
IS = "( _I |` S )"
FX = f"( {IS} ` x )"
FY = f"( {IS} ` y )"


def thm(label, lean, text, ante, concl, steps, dv=True):
    """Packs one closed theorem with the hypothesis on ` K `."""
    t = dict(
        label=label, lean=lean, module=OCMP, text=text, hyps=[HK],
        concl=f"|- ( {ante} -> {concl} )", steps=steps,
    )
    if dv:
        t["dvlines"] = ["$d x y K $.", "$d x y S $."]
    return t


def common(ph, s, c):
    """Steps giving the subspace facts and the continuity of the identity.

    `s` and `c` are the selection rules for ` S C_ RR ` and compactness.
    """
    return [
        ("s", s, "", f"|- ( {ph} -> S C_ RR )"),
        ("c", c, "", f"|- ( {ph} -> {KS} e. Comp )"),
        ("kt0", "retopon", ""),
        ("kt", "eqeltri", "1 kt0", "|- K e. ( TopOn ` RR )"),
        ("kta", "a1i", "kt", f"|- ( {ph} -> K e. ( TopOn ` RR ) )"),
        ("sti", "resttopon", "", "|- ( ( K e. ( TopOn ` RR ) /\\ S C_ RR ) "
         f"-> {KS} e. ( TopOn ` S ) )"),
        ("st", "syl2anc", "kta s sti"),
        ("ui", "toponuni", "", f"|- ( {KS} e. ( TopOn ` S ) -> S = {US} )"),
        ("u", "syl", "st ui"),
        ("uc", "eqcomd", "u"),
        ("ii", "idcn", "", "|- ( K e. ( TopOn ` RR ) -> ( _I |` RR ) e. "
         "( K Cn K ) )"),
        ("ia", "syl", "kta ii"),
        ("ru0", "toponuni", "", "|- ( K e. ( TopOn ` RR ) -> RR = U. K )"),
        ("ru", "ax-mp", "kt ru0"),
        ("cri", "cnrest", "ru", "|- ( ( ( _I |` RR ) e. ( K Cn K ) /\\ "
         f"S C_ RR ) -> ( ( _I |` RR ) |` S ) e. ( {KS} Cn K ) )"),
        ("cr", "syl2anc", "ia s cri"),
        ("rai", "resabs1", "", "|- ( S C_ RR -> ( ( _I |` RR ) |` S ) = "
         f"{IS} )"),
        ("ra", "syl", "s rai"),
        ("f", "eqeltrrd", "ra cr"),
        ("eu", "eqid", "", f"|- {US} = {US}"),
    ]


def fvsteps(ph, rel_old, rel_new, swap):
    """Steps rewriting the identity values inside the two quantifiers."""
    cx = f"( {ph} /\\ x e. S )"
    a, b = (FX, FY) if swap else (FY, FX)
    return [
        ("fyi", "fvresi", "", f"|- ( y e. S -> {FY} = y )"),
        ("fy", "adantl", "fyi", f"|- ( ( {cx} /\\ y e. S ) -> {FY} = y )"),
        ("fxi", "fvresi", "", f"|- ( x e. S -> {FX} = x )"),
        ("fx0", "adantl", "fxi", f"|- ( {cx} -> {FX} = x )"),
        ("fx", "adantr", "fx0", f"|- ( ( {cx} /\\ y e. S ) -> {FX} = x )"),
        ("b", "breq12d", "fx fy" if swap else "fy fx",
         f"|- ( ( {cx} /\\ y e. S ) -> ( {a} <_ {b} <-> {rel_new} ) )"),
        ("rb", "ralbidva", "b", f"|- ( {cx} -> ( A. y e. S {rel_old} <-> "
         f"A. y e. S {rel_new} ) )"),
        ("xb", "rexbidva", "rb", f"|- ( {ph} -> ( E. x e. S A. y e. S "
         f"{rel_old} <-> E. x e. S A. y e. S {rel_new} ) )"),
        ("d1", "raleqdv", "uc", f"|- ( {ph} -> ( A. y e. {US} {rel_old} <-> "
         f"A. y e. S {rel_old} ) )"),
        ("d2", "rexeqbidv", "uc d1", f"|- ( {ph} -> ( E. x e. {US} A. y e. "
         f"{US} {rel_old} <-> E. x e. S A. y e. S {rel_old} ) )"),
    ]


PH = f"( S C_ RR /\\ S =/= (/) /\\ {KS} e. Comp )"


def extreme(label, lean, text, ref, swap):
    """The maximum (`swap` false) or the minimum (`swap` true)."""
    old = f"{FX} <_ {FY}" if swap else f"{FY} <_ {FX}"
    new = "x <_ y" if swap else "y <_ x"
    steps = common(PH, "simp1", "simp3") + [
        ("n", "simp2", "", f"|- ( {PH} -> S =/= (/) )"),
        ("nu0", "neeq1d", "u", f"|- ( {PH} -> ( S =/= (/) <-> "
         f"{US} =/= (/) ) )"),
        ("nu", "mpbid", "n nu0"),
        ("ev", ref, "eu 1 c f nu", f"|- ( {PH} -> E. x e. {US} A. y e. "
         f"{US} {old} )"),
    ] + fvsteps(PH, old, new, swap) + [
        ("e1", "mpbid", "ev d2"),
        ("qed", "mpbid", "e1 xb"),
    ]
    return thm(label, lean, text, PH, f"E. x e. S A. y e. S {new}", steps)


recmpmax = extreme(
    "recmpmax", "IsCompact.exists__isGreatest",
    "A nonempty compact set of reals has a greatest element.  Compare "
    "~ evth .", "evth", False,
)
recmpmin = extreme(
    "recmpmin", "IsCompact.exists__isLeast",
    "A nonempty compact set of reals has a least element.  Compare "
    "~ evth2 .", "evth2", True,
)

P2 = f"( S C_ RR /\\ {KS} e. Comp )"
OLD = f"{FY} <_ x"
recmpbnd = thm(
    "recmpbnd", "IsCompact.bddAbove",
    "A compact set of reals is bounded above.  Compare ~ bndth .",
    P2, "E. x e. RR A. y e. S y <_ x",
    common(P2, "simpl", "simpr") + [
        ("ev", "bndth", "eu 1 c f", f"|- ( {P2} -> E. x e. RR A. y e. {US} "
         f"{OLD} )"),
        ("d1", "raleqdv", "uc", f"|- ( {P2} -> ( A. y e. {US} {OLD} <-> "
         f"A. y e. S {OLD} ) )"),
        ("d2", "rexbidv", "d1", f"|- ( {P2} -> ( E. x e. RR A. y e. {US} "
         f"{OLD} <-> E. x e. RR A. y e. S {OLD} ) )"),
        ("e1", "mpbid", "ev d2"),
        ("fyi", "fvresi", "", f"|- ( y e. S -> {FY} = y )"),
        ("fy", "adantl", "fyi", f"|- ( ( {P2} /\\ y e. S ) -> {FY} = y )"),
        ("b", "breq1d", "fy", f"|- ( ( {P2} /\\ y e. S ) -> ( {OLD} <-> "
         "y <_ x ) )"),
        ("rb", "ralbidva", "b", f"|- ( {P2} -> ( A. y e. S {OLD} <-> "
         "A. y e. S y <_ x ) )"),
        ("xb", "rexbidv", "rb", f"|- ( {P2} -> ( E. x e. RR A. y e. S {OLD} "
         "<-> E. x e. RR A. y e. S y <_ x ) )"),
        ("qed", "mpbid", "e1 xb"),
    ],
)

LB = "E. x e. RR A. y e. S x <_ y"
recmpbnd2 = thm(
    "recmpbnd2", "IsCompact.bddBelow",
    "A compact set of reals is bounded below.  Compare ~ recmpmin .",
    P2, LB,
    [
        ("z1", "raleq", "", "|- ( S = (/) -> ( A. y e. S 0 <_ y <-> "
         "A. y e. (/) 0 <_ y ) )"),
        ("z2", "ral0", "", "|- A. y e. (/) 0 <_ y"),
        ("z3", "mpbiri", "z2 z1"),
        ("z4", "0re", ""),
        ("e1", "breq1", "", "|- ( x = 0 -> ( x <_ y <-> 0 <_ y ) )"),
        ("e2", "ralbidv", "e1", "|- ( x = 0 -> ( A. y e. S x <_ y <-> "
         "A. y e. S 0 <_ y ) )"),
        ("rs", "rspcev", "e2", "|- ( ( 0 e. RR /\\ A. y e. S 0 <_ y ) -> "
         f"{LB} )"),
        ("z5", "sylancr", "z4 z3 rs"),
        ("z6", "a1i", "z5", f"|- ( {P2} -> ( S = (/) -> {LB} ) )"),
        ("m", "recmpmin", "1", f"|- ( {PH} -> E. x e. S A. y e. S x <_ y )"),
        ("sr", "ssrexv", "", "|- ( S C_ RR -> ( E. x e. S A. y e. S x <_ y "
         f"-> {LB} ) )"),
        ("s1", "simp1", "", f"|- ( {PH} -> S C_ RR )"),
        ("sr1", "syl", "s1 sr"),
        ("m3", "mpd", "m sr1"),
        ("m4", "3com23", "m3"),
        ("m5", "3expa", "m4"),
        ("m6", "ex", "m5"),
        ("qed", "pm2.61dne", "z6 m6"),
    ],
)


def supinf(label, lean, text, op, ref, mref, rel):
    """The supremum (`op` sup) or the infimum (`op` inf) is attained.

    The order lemmas forbid ` y ` in the context, so ` z ` is used there.
    """
    val = f"{op} ( S , RR , < )"
    cc = f"( ( {PH} /\\ x e. S ) /\\ A. y e. S {rel} )"
    cz = f"( {cc} /\\ z e. S )"
    if op == "sup":
        relz, nlt, eq = "z <_ x", "-. x < z", "breq1"
        lt = "( ( z e. RR /\\ x e. RR ) -> ( z <_ x <-> -. x < z ) )"
        order = "zr xra"
    else:
        relz, nlt, eq = "x <_ z", "-. z < x", "breq2"
        lt = "( ( x e. RR /\\ z e. RR ) -> ( x <_ z <-> -. z < x ) )"
        order = "xra zr"
    t = thm(label, lean, text, PH, f"{val} e. S", [
        ("mx", mref, "1", f"|- ( {PH} -> E. x e. S A. y e. S {rel} )"),
        ("o0", "ltso", ""),
        ("o", "a1i", "o0", f"|- ( {cc} -> < Or RR )"),
        ("xs", "simplr", "", f"|- ( {cc} -> x e. S )"),
        ("s0", "simp1", "", f"|- ( {PH} -> S C_ RR )"),
        ("s", "ad2antrr", "s0", f"|- ( {cc} -> S C_ RR )"),
        ("xr", "sseldd", "s xs"),
        ("al", "simpr", "", f"|- ( {cc} -> A. y e. S {rel} )"),
        ("ala", "adantr", "al", f"|- ( {cz} -> A. y e. S {rel} )"),
        ("zs", "simpr", "", f"|- ( {cz} -> z e. S )"),
        ("rq", eq, "", f"|- ( y = z -> ( {rel} <-> {relz} ) )"),
        ("rv", "rspcv", "rq", f"|- ( z e. S -> ( A. y e. S {rel} -> "
         f"{relz} ) )"),
        ("rz", "syl", "zs rv"),
        ("za", "mpd", "ala rz"),
        ("sa", "adantr", "s", f"|- ( {cz} -> S C_ RR )"),
        ("zr", "sseldd", "sa zs"),
        ("xra", "adantr", "xr", f"|- ( {cz} -> x e. RR )"),
        ("li", "lenlt", "", f"|- {lt}"),
        ("l", "syl2anc", order + " li"),
        ("nl", "mpbid", "za l", f"|- ( {cz} -> {nlt} )"),
        ("sm", ref, "o xr xs nl", f"|- ( {cc} -> {val} = x )"),
        ("e", "eqeltrd", "sm xs"),
        ("ex", "ex", "e"),
        ("rl", "rexlimdva", "ex", f"|- ( {PH} -> ( E. x e. S A. y e. S {rel}"
         f" -> {val} e. S ) )"),
        ("qed", "mpd", "mx rl"),
    ])
    t["dvlines"] = ["$d x y z K $.", "$d x y z S $."]
    return t


recmpsup = supinf(
    "recmpsup", "IsCompact.sSup__mem",
    "The supremum of a nonempty compact set of reals belongs to the set.  "
    "Compare ~ recmpmax .", "sup", "supmax", "recmpmax", "y <_ x",
)
recmpinf = supinf(
    "recmpinf", "IsCompact.sInf__mem",
    "The infimum of a nonempty compact set of reals belongs to the set.  "
    "Compare ~ recmpmin .", "inf", "infmin", "recmpmin", "x <_ y",
)

ALL = [recmpmax, recmpmin, recmpbnd, recmpbnd2, recmpsup, recmpinf]
