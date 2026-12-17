"""A real compared with the supremum or infimum of a bounded set of reals,
through a small positive or negative change ` e ` ."""
AUTHOR = "opus"
ARB = "Mathlib.Algebra.Order.Archimedean.Real.Basic"

TS = "( A C_ RR /\\ A =/= (/) /\\ E. x e. RR A. y e. A y <_ x )"
TI = "( A C_ RR /\\ A =/= (/) /\\ E. x e. RR A. y e. A x <_ y )"
DV = ["$d e x y z $.", "$d e x y z A $.", "$d e x y z B $."]


def epsthm(label, lean, text, sup):
    """Builds ` B <_ sup ` or ` inf <_ B ` as a statement about ` B + e `
    for ` e ` of one sign."""
    t = TS if sup else TI
    h = f"( {t} /\\ B e. RR )"
    s = "sup ( A , RR , < )" if sup else "inf ( A , RR , < )"
    be = "( B + e )"
    sign = "e < 0" if sup else "0 < e"
    near = f"{be} < {s}" if sup else f"{s} < {be}"
    wit = f"( {s} - B )"
    bw = f"( B + {wit} )"
    wsign = f"{wit} < 0" if sup else f"0 < {wit}"
    wnear = f"{bw} < {s}" if sup else f"{s} < {bw}"
    ex = (f"E. z e. A {be} < z" if sup else f"E. z e. A z < {be}")
    q = f"A. e e. RR ( {sign} -> {ex} )"
    qn = f"A. e e. RR ( {sign} -> {near} )"
    le = f"B <_ {s}" if sup else f"{s} <_ B"
    he = f"( {h} /\\ e e. RR )"
    f = f"( ( {h} /\\ {le} ) /\\ e e. RR )"
    g = f"( {f} /\\ {sign} )"
    k = f"( {h} /\\ {qn} )"
    steps = [
        ("sc", "suprcl" if sup else "infrecl", "", f"|- ( {t} -> {s} e. RR )"),
        ("hs", "simpl", "", f"|- ( {h} -> {t} )"),
        ("hc", "syl", "hs sc"),
        ("hb", "simpr", "", f"|- ( {h} -> B e. RR )"),
        # Rewrite the near condition as an existence.
        ("r1", "simpll", "", f"|- ( {he} -> {t} )"),
        ("r2", "simplr", "", f"|- ( {he} -> B e. RR )"),
        ("r3", "simpr", "", f"|- ( {he} -> e e. RR )"),
        ("r4", "readdcld", "r2 r3"),
    ]
    if sup:
        steps += [
            ("r5", "suprlub", "", f"|- ( ( {t} /\\ {be} e. RR ) -> "
             f"( {near} <-> {ex} ) )"),
            ("r6", "syl2anc", "r1 r4 r5"),
        ]
    else:
        steps += [
            ("i1", "infregelb", "", f"|- ( ( {t} /\\ {be} e. RR ) -> "
             f"( {be} <_ {s} <-> A. z e. A {be} <_ z ) )"),
            ("i2", "syl2anc", "r1 r4 i1"),
            ("i3", "notbid", "i2"),
            ("i4", "adantr", "hc", f"|- ( {he} -> {s} e. RR )"),
            ("i5", "ltnled", "i4 r4"),
            ("i6", "bitrd", "i5 i3"),
            ("i7", "rexnal", "", f"|- ( E. z e. A -. {be} <_ z <-> "
             f"-. A. z e. A {be} <_ z )"),
            ("i8", "bitr4di", "i6 i7"),
            ("j1", "simp1", "", f"|- ( {t} -> A C_ RR )"),
            ("j2", "syl", "r1 j1"),
            ("j3", "sselda", "j2", f"|- ( ( {he} /\\ z e. A ) -> z e. RR )"),
            ("j4", "adantr", "r4",
             f"|- ( ( {he} /\\ z e. A ) -> {be} e. RR )"),
            ("j5", "ltnled", "j3 j4"),
            ("j6", "rexbidva", "j5"),
            ("r6", "bitr4d", "i8 j6"),
        ]
    steps += [
        ("r7", "imbi2d", "r6",
         f"|- ( {he} -> ( ( {sign} -> {near} ) <-> ( {sign} -> {ex} ) ) )"),
        ("r8", "ralbidva", "r7"),
        # Forward direction.
        ("f1", "simpr", "", f"|- ( {f} -> e e. RR )"),
        ("f2", "simpllr", "", f"|- ( {f} -> B e. RR )"),
        ("f3", "ltaddneg" if sup else "ltaddpos", "",
         f"|- ( ( e e. RR /\\ B e. RR ) -> ( {sign} <-> "
         + (f"{be} < B ) )" if sup else f"B < {be} ) )")),
        ("f4", "syl2anc", "f1 f2 f3"),
        ("f5", "simpll", "", f"|- ( {f} -> {h} )"),
        ("f6", "syl", "f5 hc"),
        ("f7", "simplr", "", f"|- ( {f} -> {le} )"),
        ("g1", "simpr", "", f"|- ( {g} -> {sign} )"),
        ("g2", "adantr", "f4", f"|- ( {g} -> ( {sign} <-> "
         + (f"{be} < B ) )" if sup else f"B < {be} ) )")),
        ("g3", "mpbid", "g1 g2"),
        ("g4", "adantr", "f1", f"|- ( {g} -> e e. RR )"),
        ("g5", "adantr", "f2", f"|- ( {g} -> B e. RR )"),
        ("g6", "readdcld", "g5 g4"),
        ("g7", "adantr", "f6", f"|- ( {g} -> {s} e. RR )"),
        ("g8", "adantr", "f7", f"|- ( {g} -> {le} )"),
    ]
    if sup:
        steps += [("g9", "ltletrd", "g6 g5 g7 g3 g8")]
    else:
        steps += [("g9", "lelttrd", "g7 g5 g6 g8 g3")]
    steps += [
        ("h1", "ex", "g9"),
        ("h2", "ralrimiva", "h1"),
        ("h3", "ex", "h2"),
        # Backward direction, with ` e ` the difference of ` B ` and the
        # bound.
        ("k1", "simpr", "", f"|- ( {k} -> {qn} )"),
        ("k2", "simpl", "", f"|- ( {k} -> {h} )"),
        ("k3", "syl", "k2 hc"),
        ("k4", "syl", "k2 hb"),
        ("k5", "resubcld", "k3 k4"),
        ("s1", "breq1" if sup else "breq2", "",
         f"|- ( e = {wit} -> ( {sign} <-> {wsign} ) )"),
        ("s2", "oveq2", "", f"|- ( e = {wit} -> {be} = {bw} )"),
        ("s3", "breq1d" if sup else "breq2d", "s2",
         f"|- ( e = {wit} -> ( {near} <-> {wnear} ) )"),
        ("s4", "imbi12d", "s1 s3"),
        ("s5", "rspcv", "s4", f"|- ( {wit} e. RR -> ( {qn} -> "
         f"( {wsign} -> {wnear} ) ) )"),
        ("k6", "sylc", "k5 k1 s5"),
        ("k7", "recnd", "k4"),
        ("k8", "recnd", "k3"),
        ("k9", "pncan3", "", f"|- ( ( B e. CC /\\ {s} e. CC ) -> "
         f"{bw} = {s} )"),
        ("l1", "syl2anc", "k7 k8 k9"),
        ("l2", "breq1d" if sup else "breq2d", "l1",
         f"|- ( {k} -> ( {wnear} <-> {s} < {s} ) )"),
    ]
    if sup:
        steps += [("l3", "sublt0d", "k3 k4")]
        lt = f"{s} < B"
    else:
        steps += [
            ("l0", "posdifd", "k4 k3",
             f"|- ( {k} -> ( B < {s} <-> 0 < {wit} ) )"),
            ("l3", "bicomd", "l0"),
        ]
        lt = f"B < {s}"
    steps += [
        ("l4", "imbi12d", "l3 l2",
         f"|- ( {k} -> ( ( {wsign} -> {wnear} ) <-> "
         f"( {lt} -> {s} < {s} ) ) )"),
        ("l5", "mpbid", "k6 l4"),
        ("l6", "ltnrd", "k3"),
        ("l7", "mtod", "l6 l5"),
        ("l8", "lenltd", "k4 k3" if sup else "k3 k4"),
        ("l9", "mpbird", "l7 l8"),
        ("m1", "ex", "l9"),
        ("m2", "impbid", "h3 m1"),
        ("m3", "bitrd", "m2 r8"),
    ]
    return dict(
        label=label, lean=lean, module=ARB, text=text, hyps=[],
        concl=f"|- ( {h} -> ( {le} <-> {q} ) )", steps=steps,
        dvlines=DV,
    )


lesupreps = epsthm(
    "lesupreps", "Real.le__sSup__iff",
    "A real is at most the supremum of a nonempty bounded set of reals iff "
    "the set has an element greater than the real plus any negative real.  "
    "Compare ~ suprlub .",
    True,
)

infrleeps = epsthm(
    "infrleeps", "Real.sInf__le__iff",
    "The infimum of a nonempty set of reals bounded below is at most a real "
    "iff the set has an element less than the real plus any positive real.  "
    "Compare ~ infregelb .",
    False,
)

ALL = [lesupreps, infrleeps]
