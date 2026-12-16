"""Finite integer ranges: subsets, intersections, differences, images and
upper sets of integers, from Mathlib's interval files."""
AUTHOR = "opus"
FB = "Mathlib.Order.Interval.Finset.Basic"
SB = "Mathlib.Order.Interval.Set.Basic"
SL = "Mathlib.Order.Interval.Set.LinearOrder"
SD = "Mathlib.Order.Interval.Set.Disjoint"
AB = "Mathlib.Algebra.Order.Interval.Finset.Basic"
RG = "Mathlib.Data.Finset.Range"


def U(x):
    """Returns the upper set of integers starting at ` x `."""
    return f"( ZZ>= ` {x} )"


def thm(label, lean, module, text, ante, concl, steps, dv=None):
    """Packs one closed theorem ` ( ante -> concl ) `."""
    t = dict(
        label=label, lean=lean, module=module, text=text, hyps=[],
        concl=f"|- ( {ante} -> {concl} )", steps=steps,
    )
    if dv:
        t["dvlines"] = dv
    return t


def uz(tag, ante, m, n, zm, zn, le):
    """Returns a step ` ( ante -> n e. ( ZZ>= ` m ) ) ` from steps giving
    ` m e. ZZ `, ` n e. ZZ ` and ` m <_ n `."""
    return [
        (tag + "e", "eluz2", "", f"|- ( {n} e. {U(m)} <-> ( {m} e. ZZ /\\ "
         f"{n} e. ZZ /\\ {m} <_ {n} ) )"),
        (tag, "syl3anbrc", f"{zm} {zn} {le} {tag}e"),
    ]


# Icc_subset_Icc_iff
A1 = ("( ( K e. ZZ /\\ L e. ZZ ) /\\ ( M e. ZZ /\\ N e. ZZ ) /\\ "
      "K <_ L )")
S1 = "( K ... L ) C_ ( M ... N )"
B1 = f"( {A1} /\\ ( M <_ K /\\ L <_ N ) )"
C1 = f"( {A1} /\\ {S1} )"
ssfz12bi = thm(
    "ssfz12bi", "Finset.Icc__subset__Icc__iff", FB,
    "A nonempty finite set of sequential integers is a subset of another one "
    "if and only if its endpoints lie between the endpoints of the other.  "
    "Biconditional form of ~ fzss1 and ~ fzss2 , compare ~ ssfzo12bi .",
    A1, f"( {S1} <-> ( M <_ K /\\ L <_ N ) )",
    [
        ("k", "simp1l", "", f"|- ( {A1} -> K e. ZZ )"),
        ("l", "simp1r", "", f"|- ( {A1} -> L e. ZZ )"),
        ("m", "simp2l", "", f"|- ( {A1} -> M e. ZZ )"),
        ("n", "simp2r", "", f"|- ( {A1} -> N e. ZZ )"),
        ("kl", "simp3", "", f"|- ( {A1} -> K <_ L )"),
    ] + uz("u", A1, "K", "L", "k", "l", "kl") + [
        ("e1", "eluzfz1", "", f"|- ( L e. {U('K')} -> K e. ( K ... L ) )"),
        ("k1", "syl", "u e1"),
        ("e2", "eluzfz2", "", f"|- ( L e. {U('K')} -> L e. ( K ... L ) )"),
        ("l1", "syl", "u e2"),
        ("f1", "simpr", "", f"|- ( {C1} -> {S1} )"),
        ("f2", "adantr", "k1", f"|- ( {C1} -> K e. ( K ... L ) )"),
        ("f3", "sseldd", "f1 f2", f"|- ( {C1} -> K e. ( M ... N ) )"),
        ("f4", "elfzle1", "", "|- ( K e. ( M ... N ) -> M <_ K )"),
        ("f5", "syl", "f3 f4"),
        ("f6", "adantr", "l1", f"|- ( {C1} -> L e. ( K ... L ) )"),
        ("f7", "sseldd", "f1 f6", f"|- ( {C1} -> L e. ( M ... N ) )"),
        ("f8", "elfzle2", "", "|- ( L e. ( M ... N ) -> L <_ N )"),
        ("f9", "syl", "f7 f8"),
        ("f10", "jca", "f5 f9"),
        ("fw", "ex", "f10"),
        ("b1", "adantr", "k", f"|- ( {B1} -> K e. ZZ )"),
        ("b2", "adantr", "l", f"|- ( {B1} -> L e. ZZ )"),
        ("b3", "adantr", "m", f"|- ( {B1} -> M e. ZZ )"),
        ("b4", "adantr", "n", f"|- ( {B1} -> N e. ZZ )"),
        ("b5", "simprl", "", f"|- ( {B1} -> M <_ K )"),
        ("b6", "simprr", "", f"|- ( {B1} -> L <_ N )"),
    ] + uz("v", B1, "M", "K", "b3", "b1", "b5")
    + uz("w", B1, "L", "N", "b2", "b4", "b6") + [
        ("g1", "fzss1", "", f"|- ( K e. {U('M')} -> ( K ... L ) C_ "
         "( M ... L ) )"),
        ("g2", "syl", "v g1"),
        ("g3", "fzss2", "", f"|- ( N e. {U('L')} -> ( M ... L ) C_ "
         "( M ... N ) )"),
        ("g4", "syl", "w g3"),
        ("g5", "sstrd", "g2 g4"),
        ("bw", "ex", "g5"),
        ("qed", "impbid", "fw bw"),
    ],
)

# Icc_subset_Ico_iff
A1N = ("( ( K e. ZZ /\\ L e. ZZ ) /\\ ( M e. ZZ /\\ ( N - 1 ) e. ZZ ) /\\ "
       "K <_ L )")
ssfzfzobi = thm(
    "ssfzfzobi", "Finset.Icc__subset__Ico__iff", FB,
    "A nonempty finite set of sequential integers is a subset of a half-open "
    "range of integers if and only if its endpoints lie in that range.  "
    "Compare ~ ssfz12bi and ~ ssfzo12bi .",
    A1, "( ( K ... L ) C_ ( M ..^ N ) <-> ( M <_ K /\\ L < N ) )",
    [
        ("k", "simp1", "", f"|- ( {A1} -> ( K e. ZZ /\\ L e. ZZ ) )"),
        ("l", "simp1r", "", f"|- ( {A1} -> L e. ZZ )"),
        ("m", "simp2l", "", f"|- ( {A1} -> M e. ZZ )"),
        ("n", "simp2r", "", f"|- ( {A1} -> N e. ZZ )"),
        ("kl", "simp3", "", f"|- ( {A1} -> K <_ L )"),
        ("n1a", "peano2zm", "", "|- ( N e. ZZ -> ( N - 1 ) e. ZZ )"),
        ("n1", "syl", "n n1a"),
        ("mn", "jca", "m n1"),
        ("a", "3jca", "k mn kl", f"|- ( {A1} -> {A1N} )"),
        ("s0", "fzoval", "", "|- ( N e. ZZ -> ( M ..^ N ) = "
         "( M ... ( N - 1 ) ) )"),
        ("s0a", "syl", "n s0"),
        ("s1", "sseq2d", "s0a", f"|- ( {A1} -> ( ( K ... L ) C_ ( M ..^ N ) "
         "<-> ( K ... L ) C_ ( M ... ( N - 1 ) ) ) )"),
        ("s2a", "ssfz12bi", "", f"|- ( {A1N} -> ( ( K ... L ) C_ "
         "( M ... ( N - 1 ) ) <-> ( M <_ K /\\ L <_ ( N - 1 ) ) ) )"),
        ("s2", "syl", "a s2a"),
        ("s3a", "zltlem1", "", "|- ( ( L e. ZZ /\\ N e. ZZ ) -> ( L < N <-> "
         "L <_ ( N - 1 ) ) )"),
        ("s3", "syl2anc", "l n s3a"),
        ("s4", "anbi2d", "s3", f"|- ( {A1} -> ( ( M <_ K /\\ L < N ) <-> "
         "( M <_ K /\\ L <_ ( N - 1 ) ) ) )"),
        ("s5", "bitrd", "s1 s2"),
        ("qed", "bitr4d", "s5 s4"),
    ],
)

# Icc_eq_singleton_iff
F1 = "( K e. ZZ /\\ ( M ... N ) = { K } )"
F2 = "( K e. ZZ /\\ ( M = K /\\ N = K ) )"
fzeqsn = thm(
    "fzeqsn", "Finset.Icc__eq__singleton__iff", FB,
    "A finite set of sequential integers is a singleton if and only if both "
    "endpoints are equal to its element.  Compare ~ fzsn .",
    "K e. ZZ", "( ( M ... N ) = { K } <-> ( M = K /\\ N = K ) )",
    [
        ("h", "simpr", "", f"|- ( {F1} -> ( M ... N ) = {{ K }} )"),
        ("z0", "snnzg", "", "|- ( K e. ZZ -> { K } =/= (/) )"),
        ("z", "adantr", "z0", f"|- ( {F1} -> {{ K }} =/= (/) )"),
        ("ne1", "neeq1d", "h", f"|- ( {F1} -> ( ( M ... N ) =/= (/) <-> "
         "{ K } =/= (/) ) )"),
        ("ne", "mpbird", "z ne1"),
        ("u0", "fzn0", "", f"|- ( ( M ... N ) =/= (/) <-> N e. {U('M')} )"),
        ("u", "sylib", "ne u0"),
        ("m0", "eluzfz1", "", f"|- ( N e. {U('M')} -> M e. ( M ... N ) )"),
        ("m1", "syl", "u m0"),
        ("m2", "eleqtrd", "m1 h"),
        ("m3", "elsni", "", "|- ( M e. { K } -> M = K )"),
        ("m4", "syl", "m2 m3"),
        ("n0", "eluzfz2", "", f"|- ( N e. {U('M')} -> N e. ( M ... N ) )"),
        ("n1", "syl", "u n0"),
        ("n2", "eleqtrd", "n1 h"),
        ("n3", "elsni", "", "|- ( N e. { K } -> N = K )"),
        ("n4", "syl", "n2 n3"),
        ("fw0", "jca", "m4 n4"),
        ("fw", "ex", "fw0"),
        ("b1", "simprl", "", f"|- ( {F2} -> M = K )"),
        ("b2", "simprr", "", f"|- ( {F2} -> N = K )"),
        ("b3", "oveq12d", "b1 b2", f"|- ( {F2} -> ( M ... N ) = "
         "( K ... K ) )"),
        ("b4", "fzsn", "", "|- ( K e. ZZ -> ( K ... K ) = { K } )"),
        ("b5", "adantr", "b4", f"|- ( {F2} -> ( K ... K ) = {{ K }} )"),
        ("b6", "eqtrd", "b3 b5"),
        ("bw", "ex", "b6"),
        ("qed", "impbid", "fw bw"),
    ],
)


def pss(label, lean, text, rel1, rel2, wit):
    """Returns ` ( M ... N ) C. ( K ... L ) ` with witness ` wit `."""
    a = ("( ( K e. ZZ /\\ L e. ZZ ) /\\ ( M e. ZZ /\\ N e. ZZ ) /\\ "
         f"( K <_ L /\\ K {rel1} M /\\ N {rel2} L ) )")
    if rel1 == "<":
        km = [("km0", "simp32", "", f"|- ( {a} -> K < M )"),
              ("km", "ltled", "kr mr km0")]
        nl = [("nl", "simp33", "", f"|- ( {a} -> N <_ L )")]
        neg = [
            ("x1", "ltnled", "kr mr", f"|- ( {a} -> ( K < M <-> "
             "-. M <_ K ) )"),
            ("x2", "mpbid", "km0 x1"),
            ("x3", "elfzle1", "", "|- ( K e. ( M ... N ) -> M <_ K )"),
        ]
        mem = [("y1", "eluzfz1", "", f"|- ( L e. {U('K')} -> "
                "K e. ( K ... L ) )")]
    else:
        km = [("km", "simp32", "", f"|- ( {a} -> K <_ M )")]
        nl = [("nl0", "simp33", "", f"|- ( {a} -> N < L )"),
              ("nl", "ltled", "nr lr nl0")]
        neg = [
            ("x1", "ltnled", "nr lr", f"|- ( {a} -> ( N < L <-> "
             "-. L <_ N ) )"),
            ("x2", "mpbid", "nl0 x1"),
            ("x3", "elfzle2", "", "|- ( L e. ( M ... N ) -> L <_ N )"),
        ]
        mem = [("y1", "eluzfz2", "", f"|- ( L e. {U('K')} -> "
                "L e. ( K ... L ) )")]
    return thm(
        label, lean, FB, text, a, "( M ... N ) C. ( K ... L )",
        [
            ("k", "simp1l", "", f"|- ( {a} -> K e. ZZ )"),
            ("l", "simp1r", "", f"|- ( {a} -> L e. ZZ )"),
            ("m", "simp2l", "", f"|- ( {a} -> M e. ZZ )"),
            ("n", "simp2r", "", f"|- ( {a} -> N e. ZZ )"),
            ("kr", "zred", "k"), ("lr", "zred", "l"),
            ("mr", "zred", "m"), ("nr", "zred", "n"),
            ("kl", "simp31", "", f"|- ( {a} -> K <_ L )"),
        ] + km + nl + uz("u1", a, "K", "M", "k", "m", "km")
        + uz("u2", a, "N", "L", "n", "l", "nl")
        + uz("u3", a, "K", "L", "k", "l", "kl") + [
            ("s1", "fzss1", "", f"|- ( M e. {U('K')} -> ( M ... N ) C_ "
             "( K ... N ) )"),
            ("s2", "syl", "u1 s1"),
            ("s3", "fzss2", "", f"|- ( L e. {U('N')} -> ( K ... N ) C_ "
             "( K ... L ) )"),
            ("s4", "syl", "u2 s3"),
            ("s5", "sstrd", "s2 s4"),
        ] + mem + neg + [
            ("y2", "syl", "u3 y1"),
            ("x4", "nsyl", "x2 x3"),
            ("c", "jca", "y2 x4"),
            ("p", "ssnelpss", "", f"|- ( ( M ... N ) C_ ( K ... L ) -> "
             f"( ( {wit} e. ( K ... L ) /\\ -. {wit} e. ( M ... N ) ) -> "
             "( M ... N ) C. ( K ... L ) ) )"),
            ("qed", "sylc", "s5 c p"),
        ],
    )


fzpss1 = pss(
    "fzpss1", "Finset.Icc__ssubset__Icc__left",
    "A finite set of sequential integers is a proper subset of a nonempty "
    "one which starts strictly earlier and ends no earlier.  Compare "
    "~ fzss1 .", "<", "<_", "K")
fzpss2 = pss(
    "fzpss2", "Finset.Icc__ssubset__Icc__right",
    "A finite set of sequential integers is a proper subset of a nonempty "
    "one which starts no later and ends strictly later.  Compare "
    "~ fzss2 .", "<_", "<", "L")

# Icc_inter_Icc
A2 = "( ( K e. ZZ /\\ L e. ZZ ) /\\ ( M e. ZZ /\\ N e. ZZ ) )"
X = "if ( K <_ M , M , K )"
Y = "if ( L <_ N , L , N )"
P1 = "( K <_ k /\\ k <_ L )"
P2 = "( M <_ k /\\ k <_ N )"
C2 = f"( {A2} /\\ k e. ZZ )"
fzin = thm(
    "fzin", "Set.Icc__inter__Icc", SB,
    "The intersection of two finite sets of sequential integers.  Compare "
    "~ uzin .",
    A2, f"( ( K ... L ) i^i ( M ... N ) ) = ( {X} ... {Y} )",
    [
        ("k", "simpll", "", f"|- ( {A2} -> K e. ZZ )"),
        ("l", "simplr", "", f"|- ( {A2} -> L e. ZZ )"),
        ("m", "simprl", "", f"|- ( {A2} -> M e. ZZ )"),
        ("n", "simprr", "", f"|- ( {A2} -> N e. ZZ )"),
        ("f1a", "fzval", "", f"|- ( ( K e. ZZ /\\ L e. ZZ ) -> ( K ... L ) = "
         f"{{ k e. ZZ | {P1} }} )"),
        ("f1", "syl2anc", "k l f1a"),
        ("f2a", "fzval", "", f"|- ( ( M e. ZZ /\\ N e. ZZ ) -> ( M ... N ) = "
         f"{{ k e. ZZ | {P2} }} )"),
        ("f2", "syl2anc", "m n f2a"),
        ("f3", "ineq12d", "f1 f2"),
        ("f4", "inrab", "", f"|- ( {{ k e. ZZ | {P1} }} i^i "
         f"{{ k e. ZZ | {P2} }} ) = {{ k e. ZZ | ( {P1} /\\ {P2} ) }}"),
        ("f5", "eqtrdi", "f3 f4"),
        ("x0", "ifcl", "", f"|- ( ( M e. ZZ /\\ K e. ZZ ) -> {X} e. ZZ )"),
        ("x", "syl2anc", "m k x0"),
        ("y0", "ifcl", "", f"|- ( ( L e. ZZ /\\ N e. ZZ ) -> {Y} e. ZZ )"),
        ("y", "syl2anc", "l n y0"),
        ("g0", "fzval", "", f"|- ( ( {X} e. ZZ /\\ {Y} e. ZZ ) -> "
         f"( {X} ... {Y} ) = {{ k e. ZZ | ( {X} <_ k /\\ k <_ {Y} ) }} )"),
        ("g", "syl2anc", "x y g0"),
        ("r1", "adantr", "k", f"|- ( {C2} -> K e. ZZ )"),
        ("r2", "adantr", "l", f"|- ( {C2} -> L e. ZZ )"),
        ("r3", "adantr", "m", f"|- ( {C2} -> M e. ZZ )"),
        ("r4", "adantr", "n", f"|- ( {C2} -> N e. ZZ )"),
        ("r5", "simpr", "", f"|- ( {C2} -> k e. ZZ )"),
        ("q1", "zred", "r1"), ("q2", "zred", "r2"), ("q3", "zred", "r3"),
        ("q4", "zred", "r4"), ("q5", "zred", "r5"),
        ("t1", "maxle", "", f"|- ( ( K e. RR /\\ M e. RR /\\ k e. RR ) -> "
         f"( {X} <_ k <-> ( K <_ k /\\ M <_ k ) ) )"),
        ("t2", "syl3anc", "q1 q3 q5 t1"),
        ("t3", "lemin", "", f"|- ( ( k e. RR /\\ L e. RR /\\ N e. RR ) -> "
         f"( k <_ {Y} <-> ( k <_ L /\\ k <_ N ) ) )"),
        ("t4", "syl3anc", "q5 q2 q4 t3"),
        ("t5", "anbi12d", "t2 t4"),
        ("t6", "an4", "", f"|- ( ( {P1} /\\ {P2} ) <-> ( ( K <_ k /\\ "
         "M <_ k ) /\\ ( k <_ L /\\ k <_ N ) ) )"),
        ("t7", "bitr4id", "t6 t5"),
        ("t8", "rabbidva", "t7"),
        ("t9", "eqtrd", "f5 t8"),
        ("qed", "eqtr4d", "t9 g"),
    ],
    dv=["$d k K $.", "$d k L $.", "$d k M $.", "$d k N $."],
)

# Ico_inter_Ico
A2N = "( ( K e. ZZ /\\ ( L - 1 ) e. ZZ ) /\\ ( M e. ZZ /\\ ( N - 1 ) e. ZZ ) )"
Y1 = "if ( ( L - 1 ) <_ ( N - 1 ) , ( L - 1 ) , ( N - 1 ) )"
fzoin = thm(
    "fzoin", "Finset.Ico__inter__Ico", FB,
    "The intersection of two half-open ranges of integers.  Compare ~ fzin "
    "and ~ fzodisj .",
    A2, f"( ( K ..^ L ) i^i ( M ..^ N ) ) = ( {X} ..^ {Y} )",
    [
        ("k", "simpll", "", f"|- ( {A2} -> K e. ZZ )"),
        ("l", "simplr", "", f"|- ( {A2} -> L e. ZZ )"),
        ("m", "simprl", "", f"|- ( {A2} -> M e. ZZ )"),
        ("n", "simprr", "", f"|- ( {A2} -> N e. ZZ )"),
        ("pz", "peano2zm", "", "|- ( L e. ZZ -> ( L - 1 ) e. ZZ )"),
        ("l1", "syl", "l pz"),
        ("pz2", "peano2zm", "", "|- ( N e. ZZ -> ( N - 1 ) e. ZZ )"),
        ("n1", "syl", "n pz2"),
        ("j1", "jca", "k l1"), ("j2", "jca", "m n1"),
        ("j", "jca", "j1 j2"),
        ("v1a", "fzoval", "", "|- ( L e. ZZ -> ( K ..^ L ) = "
         "( K ... ( L - 1 ) ) )"),
        ("v1", "syl", "l v1a"),
        ("v2a", "fzoval", "", "|- ( N e. ZZ -> ( M ..^ N ) = "
         "( M ... ( N - 1 ) ) )"),
        ("v2", "syl", "n v2a"),
        ("v3", "ineq12d", "v1 v2"),
        ("v4a", "fzin", "", f"|- ( {A2N} -> ( ( K ... ( L - 1 ) ) i^i "
         f"( M ... ( N - 1 ) ) ) = ( {X} ... {Y1} ) )"),
        ("v4", "syl", "j v4a"),
        ("v5", "eqtrd", "v3 v4"),
        ("y0", "ifcl", "", f"|- ( ( L e. ZZ /\\ N e. ZZ ) -> {Y} e. ZZ )"),
        ("y", "syl2anc", "l n y0"),
        ("w1a", "fzoval", "", f"|- ( {Y} e. ZZ -> ( {X} ..^ {Y} ) = "
         f"( {X} ... ( {Y} - 1 ) ) )"),
        ("w1", "syl", "y w1a"),
        ("lr", "zred", "l"), ("nr", "zred", "n"),
        ("one", "1red", "", f"|- ( {A2} -> 1 e. RR )"),
        ("w2a", "lesub1", "", "|- ( ( L e. RR /\\ N e. RR /\\ 1 e. RR ) -> "
         "( L <_ N <-> ( L - 1 ) <_ ( N - 1 ) ) )"),
        ("w2", "syl3anc", "lr nr one w2a"),
        ("w3", "ifbid", "w2", f"|- ( {A2} -> if ( L <_ N , ( L - 1 ) , "
         f"( N - 1 ) ) = {Y1} )"),
        ("w4", "ovif", "", f"|- ( {Y} - 1 ) = if ( L <_ N , ( L - 1 ) , "
         "( N - 1 ) )"),
        ("w5", "eqtrid", "w4 w3"),
        ("w6", "oveq2d", "w5", f"|- ( {A2} -> ( {X} ... ( {Y} - 1 ) ) = "
         f"( {X} ... {Y1} ) )"),
        ("w7", "eqtrd", "w1 w6"),
        ("qed", "eqtr4d", "v5 w7"),
    ],
)

A3 = "( M e. ZZ /\\ N e. ZZ )"
D1 = f"( {A3} /\\ M < N )"
D2 = f"( {A3} /\\ -. M < N )"
O1 = "( ( M + 1 ) ..^ N )"


def base(c):
    """Returns steps for ` M e. ZZ `, ` N e. ZZ ` and their reals under the
    context ` c ` of the form ` ( ( M e. ZZ /\\ N e. ZZ ) /\\ ph ) `."""
    return [
        ("m", "simpll", "", f"|- ( {c} -> M e. ZZ )"),
        ("n", "simplr", "", f"|- ( {c} -> N e. ZZ )"),
        ("mr", "zred", "m"), ("nr", "zred", "n"),
    ]


def empty(c, tag):
    """Returns step ` tag ` proving ` ( c -> ( ( M + 1 ) ..^ N ) = (/) ) `
    from step ` nm ` proving ` N <_ M `."""
    return [
        (tag + "1", "peano2zd", "m"),
        (tag + "2", "fzon", "", f"|- ( ( ( M + 1 ) e. ZZ /\\ N e. ZZ ) -> "
         f"( N <_ ( M + 1 ) <-> {O1} = (/) ) )"),
        (tag + "3", "syl2anc", f"{tag}1 n {tag}2"),
        (tag + "4", "letrp1", "", "|- ( ( N e. RR /\\ M e. RR /\\ N <_ M ) "
         "-> N <_ ( M + 1 ) )"),
        (tag + "5", "syl3anc", f"nr mr nm {tag}4"),
        (tag, "mpbid", f"{tag}5 {tag}3"),
    ]


def notlt(c):
    """Returns step ` nm ` proving ` N <_ M ` under ` c ` ending in
    ` -. M < N `."""
    return [
        ("nm0", "simpr", "", f"|- ( {c} -> -. M < N )"),
        ("nm1", "lenltd", "nr mr", f"|- ( {c} -> ( N <_ M <-> "
         "-. M < N ) )"),
        ("nm", "mpbird", "nm0 nm1"),
    ]


# Icc_sdiff_both
fzdifpr = thm(
    "fzdifpr", "Finset.Icc__sdiff__both", FB,
    "Removing both endpoints from a finite set of sequential integers leaves "
    "the open range between them.  Compare ~ fzdif1 and ~ iccdifprioo .",
    A3, f"( ( M ... N ) \\ {{ M , N }} ) = {O1}",
    base(D1) + [
        ("mn", "simpr", "", f"|- ( {D1} -> M < N )"),
        ("le", "ltled", "mr nr mn"),
    ] + uz("u", D1, "M", "N", "m", "n", "le") + [
        ("m1", "peano2zd", "m"),
        ("z1", "zltp1le", "", "|- ( ( M e. ZZ /\\ N e. ZZ ) -> ( M < N <-> "
         "( M + 1 ) <_ N ) )"),
        ("z2", "syl2anc", "m n z1"),
        ("z", "mpbid", "mn z2"),
    ] + uz("v", D1, "( M + 1 )", "N", "m1", "n", "z") + [
        ("d1", "difpr", "", "|- ( ( M ... N ) \\ { M , N } ) = "
         "( ( ( M ... N ) \\ { M } ) \\ { N } )"),
        ("c1a", "fzdif1", "", f"|- ( N e. {U('M')} -> ( ( M ... N ) \\ "
         "{ M } ) = ( ( M + 1 ) ... N ) )"),
        ("c1", "syl", "u c1a"),
        ("c2", "difeq1d", "c1", f"|- ( {D1} -> ( ( ( M ... N ) \\ {{ M }} ) "
         "\\ { N } ) = ( ( ( M + 1 ) ... N ) \\ { N } ) )"),
        ("c3", "eqtrid", "d1 c2"),
        ("c4a", "fzisfzounsn", "", f"|- ( N e. {U('( M + 1 )')} -> "
         f"( ( M + 1 ) ... N ) = ( {O1} u. {{ N }} ) )"),
        ("c4", "syl", "v c4a"),
        ("c5", "difeq1d", "c4", f"|- ( {D1} -> ( ( ( M + 1 ) ... N ) \\ "
         f"{{ N }} ) = ( ( {O1} u. {{ N }} ) \\ {{ N }} ) )"),
        ("c6", "eqtrd", "c3 c5"),
        ("c7", "difun2", "", f"|- ( ( {O1} u. {{ N }} ) \\ {{ N }} ) = "
         f"( {O1} \\ {{ N }} )"),
        ("c8", "eqtrdi", "c6 c7"),
        ("o1", "fzonel", "", f"|- -. N e. {O1}"),
        ("o2", "difsn", "", f"|- ( -. N e. {O1} -> ( {O1} \\ {{ N }} ) = "
         f"{O1} )"),
        ("o3", "ax-mp", "o1 o2"),
        ("lt", "eqtrdi", "c8 o3"),
    ] + base(D2) + notlt(D2) + uz("w", D2, "N", "M", "n", "m", "nm") + [
        ("s1a", "fzss2", "", f"|- ( M e. {U('N')} -> ( M ... N ) C_ "
         "( M ... M ) )"),
        ("s1", "syl", "w s1a"),
        ("s2a", "fzsn", "", "|- ( M e. ZZ -> ( M ... M ) = { M } )"),
        ("s2", "syl", "m s2a"),
        ("s3", "sseqtrd", "s1 s2"),
        ("s4", "snsspr1", "", "|- { M } C_ { M , N }"),
        ("s5", "sstrdi", "s3 s4"),
        ("s6", "ssdif0", "", "|- ( ( M ... N ) C_ { M , N } <-> "
         "( ( M ... N ) \\ { M , N } ) = (/) )"),
        ("s7", "sylib", "s5 s6"),
    ] + empty(D2, "r") + [
        ("ge", "eqtr4d", "s7 r"),
        ("qed", "pm2.61dan", "lt ge"),
    ],
)

# Ico_erase_left
fzodifsn = thm(
    "fzodifsn", "Finset.Ico__erase__left", FB,
    "Removing the lower endpoint from a half-open range of integers.  "
    "Compare ~ fzdif1 and ~ fzodif2 .",
    A3, f"( ( M ..^ N ) \\ {{ M }} ) = {O1}",
    base(D1) + [
        ("mn", "simpr", "", f"|- ( {D1} -> M < N )"),
        ("n1a", "peano2zm", "", "|- ( N e. ZZ -> ( N - 1 ) e. ZZ )"),
        ("n1", "syl", "n n1a"),
        ("z1", "zltlem1", "", "|- ( ( M e. ZZ /\\ N e. ZZ ) -> ( M < N <-> "
         "M <_ ( N - 1 ) ) )"),
        ("z2", "syl2anc", "m n z1"),
        ("z", "mpbid", "mn z2"),
    ] + uz("u", D1, "M", "( N - 1 )", "m", "n1", "z") + [
        ("a1a", "fzoval", "", "|- ( N e. ZZ -> ( M ..^ N ) = "
         "( M ... ( N - 1 ) ) )"),
        ("a1", "syl", "n a1a"),
        ("a2", "difeq1d", "a1", f"|- ( {D1} -> ( ( M ..^ N ) \\ {{ M }} ) = "
         "( ( M ... ( N - 1 ) ) \\ { M } ) )"),
        ("a3a", "fzdif1", "", f"|- ( ( N - 1 ) e. {U('M')} -> "
         "( ( M ... ( N - 1 ) ) \\ { M } ) = ( ( M + 1 ) ... ( N - 1 ) ) )"),
        ("a3", "syl", "u a3a"),
        ("a4", "eqtrd", "a2 a3"),
        ("a5a", "fzoval", "", f"|- ( N e. ZZ -> {O1} = "
         "( ( M + 1 ) ... ( N - 1 ) ) )"),
        ("a5", "syl", "n a5a"),
        ("lt", "eqtr4d", "a4 a5"),
    ] + base(D2) + notlt(D2) + [
        ("e1", "fzon", "", "|- ( ( M e. ZZ /\\ N e. ZZ ) -> ( N <_ M <-> "
         "( M ..^ N ) = (/) ) )"),
        ("e2", "syl2anc", "m n e1"),
        ("e3", "mpbid", "nm e2"),
        ("e4", "difeq1d", "e3", f"|- ( {D2} -> ( ( M ..^ N ) \\ {{ M }} ) = "
         "( (/) \\ { M } ) )"),
        ("e5", "0dif", "", "|- ( (/) \\ { M } ) = (/)"),
        ("e6", "eqtrdi", "e4 e5"),
    ] + empty(D2, "r") + [
        ("ge", "eqtr4d", "e6 r"),
        ("qed", "pm2.61dan", "lt ge"),
    ],
)

# Ico_sdiff_Ioo_self
A4 = "( M e. ZZ /\\ N e. ZZ /\\ M < N )"
fzodiffzo = thm(
    "fzodiffzo", "Finset.Ico__sdiff__Ioo__self", FB,
    "Removing the interior from a nonempty half-open range of integers "
    "leaves its lower endpoint.  Compare ~ fzodifsn .",
    A4, f"( ( M ..^ N ) \\ {O1} ) = {{ M }}",
    [
        ("a", "3simpa", "", f"|- ( {A4} -> {A3} )"),
        ("b0", "fzodifsn", "", f"|- ( {A3} -> ( ( M ..^ N ) \\ {{ M }} ) = "
         f"{O1} )"),
        ("b", "syl", "a b0"),
        ("c", "difeq2d", "b", f"|- ( {A4} -> ( ( M ..^ N ) \\ ( ( M ..^ N ) "
         f"\\ {{ M }} ) ) = ( ( M ..^ N ) \\ {O1} ) )"),
        ("d0", "fzolb", "", f"|- ( M e. ( M ..^ N ) <-> {A4} )"),
        ("d", "biimpri", "d0"),
        ("e0", "snssi", "", "|- ( M e. ( M ..^ N ) -> { M } C_ "
         "( M ..^ N ) )"),
        ("e", "syl", "d e0"),
        ("f0", "dfss4", "", "|- ( { M } C_ ( M ..^ N ) <-> ( ( M ..^ N ) \\ "
         "( ( M ..^ N ) \\ { M } ) ) = { M } )"),
        ("f", "sylib", "e f0"),
        ("qed", "eqtr3d", "c f"),
    ],
)

# Icc_sdiff_Ico_self
H5 = f"N e. {U('M')}"
fzdiffzo = thm(
    "fzdiffzo", "Finset.Icc__sdiff__Ico__self", FB,
    "Removing the half-open range from a nonempty finite set of sequential "
    "integers leaves its upper endpoint.  Compare ~ fzisfzounsn .",
    H5, "( ( M ... N ) \\ ( M ..^ N ) ) = { N }",
    [
        ("a0", "fzisfzounsn", "", f"|- ( {H5} -> ( M ... N ) = "
         "( ( M ..^ N ) u. { N } ) )"),
        ("a1", "difeq1d", "a0", f"|- ( {H5} -> ( ( M ... N ) \\ {{ N }} ) = "
         "( ( ( M ..^ N ) u. { N } ) \\ { N } ) )"),
        ("a2", "difun2", "", "|- ( ( ( M ..^ N ) u. { N } ) \\ { N } ) = "
         "( ( M ..^ N ) \\ { N } )"),
        ("a3", "eqtrdi", "a1 a2"),
        ("o1", "fzonel", "", "|- -. N e. ( M ..^ N )"),
        ("o2", "difsn", "", "|- ( -. N e. ( M ..^ N ) -> ( ( M ..^ N ) \\ "
         "{ N } ) = ( M ..^ N ) )"),
        ("o3", "ax-mp", "o1 o2"),
        ("a4", "eqtrdi", "a3 o3"),
        ("c", "difeq2d", "a4", f"|- ( {H5} -> ( ( M ... N ) \\ ( ( M ... N ) "
         "\\ { N } ) ) = ( ( M ... N ) \\ ( M ..^ N ) ) )"),
        ("d0", "eluzfz2", "", f"|- ( {H5} -> N e. ( M ... N ) )"),
        ("e0", "snssi", "", "|- ( N e. ( M ... N ) -> { N } C_ "
         "( M ... N ) )"),
        ("e", "syl", "d0 e0"),
        ("f0", "dfss4", "", "|- ( { N } C_ ( M ... N ) <-> ( ( M ... N ) \\ "
         "( ( M ... N ) \\ { N } ) ) = { N } )"),
        ("f", "sylib", "e f0"),
        ("qed", "eqtr3d", "c f"),
    ],
)

# Icc_sdiff_Ioo_self
fzdiffzo2 = thm(
    "fzdiffzo2", "Finset.Icc__sdiff__Ioo__self", FB,
    "Removing the interior from a nonempty finite set of sequential integers "
    "leaves its endpoints.  Compare ~ fzdifpr .",
    H5, f"( ( M ... N ) \\ {O1} ) = {{ M , N }}",
    [
        ("m", "eluzel2", "", f"|- ( {H5} -> M e. ZZ )"),
        ("n", "eluzelz", "", f"|- ( {H5} -> N e. ZZ )"),
        ("mn", "jca", "m n"),
        ("b0", "fzdifpr", "", f"|- ( {A3} -> ( ( M ... N ) \\ {{ M , N }} ) "
         f"= {O1} )"),
        ("b", "syl", "mn b0"),
        ("c", "difeq2d", "b", f"|- ( {H5} -> ( ( M ... N ) \\ ( ( M ... N ) "
         f"\\ {{ M , N }} ) ) = ( ( M ... N ) \\ {O1} ) )"),
        ("d1", "eluzfz1", "", f"|- ( {H5} -> M e. ( M ... N ) )"),
        ("d2", "eluzfz2", "", f"|- ( {H5} -> N e. ( M ... N ) )"),
        ("e0", "prssi", "", "|- ( ( M e. ( M ... N ) /\\ N e. ( M ... N ) ) "
         "-> { M , N } C_ ( M ... N ) )"),
        ("e", "syl2anc", "d1 d2 e0"),
        ("f0", "dfss4", "", "|- ( { M , N } C_ ( M ... N ) <-> "
         "( ( M ... N ) \\ ( ( M ... N ) \\ { M , N } ) ) = { M , N } )"),
        ("f", "sylib", "e f0"),
        ("qed", "eqtr3d", "c f"),
    ],
)

# Ico_sdiff_Ico_right
H6 = "K e. ( M ... N )"
fzodif3 = thm(
    "fzodif3", "Finset.Ico__sdiff__Ico__right", FB,
    "Removing an upper part from a half-open range of integers.  This is "
    "the special case of the Mathlib theorem where the cut point lies in "
    "the range.  Compare ~ fzosplit .",
    H6, "( ( M ..^ N ) \\ ( K ..^ N ) ) = ( M ..^ K )",
    [
        ("a0", "fzosplit", "", f"|- ( {H6} -> ( M ..^ N ) = ( ( M ..^ K ) "
         "u. ( K ..^ N ) ) )"),
        ("a1", "difeq1d", "a0", f"|- ( {H6} -> ( ( M ..^ N ) \\ "
         "( K ..^ N ) ) = ( ( ( M ..^ K ) u. ( K ..^ N ) ) \\ "
         "( K ..^ N ) ) )"),
        ("a2", "difun2", "", "|- ( ( ( M ..^ K ) u. ( K ..^ N ) ) \\ "
         "( K ..^ N ) ) = ( ( M ..^ K ) \\ ( K ..^ N ) )"),
        ("a3", "eqtrdi", "a1 a2"),
        ("d", "fzodisj", "", "|- ( ( M ..^ K ) i^i ( K ..^ N ) ) = (/)"),
        ("e", "disjdif2", "", "|- ( ( ( M ..^ K ) i^i ( K ..^ N ) ) = (/) -> "
         "( ( M ..^ K ) \\ ( K ..^ N ) ) = ( M ..^ K ) )"),
        ("f", "ax-mp", "d e"),
        ("qed", "eqtrdi", "a3 f"),
    ],
)

# range_subset_range
A7 = "( M e. NN0 /\\ N e. NN0 )"
S7 = "( 0 ..^ M ) C_ ( 0 ..^ N )"
E7 = f"( {A7} /\\ M <_ N )"
F7 = f"( {A7} /\\ {S7} )"
G1 = f"( {F7} /\\ 0 < M )"
G2 = f"( {F7} /\\ -. 0 < M )"
Z7 = ("( ( 0 e. ZZ /\\ M e. ZZ ) /\\ ( 0 e. ZZ /\\ N e. ZZ ) /\\ "
      "0 < M )")
fzo0ssbi = thm(
    "fzo0ssbi", "Finset.range__subset__range", RG,
    "A half-open range of nonnegative integers starting at zero is a subset "
    "of another one if and only if its length is at most the length of the "
    "other.  Compare ~ ssfzo12bi and ~ fzoss2 .",
    A7, f"( {S7} <-> M <_ N )",
    [
        ("a1", "simpl", "", f"|- ( {A7} -> M e. NN0 )"),
        ("a2", "simpr", "", f"|- ( {A7} -> N e. NN0 )"),
        ("zm", "nn0zd", "a1"), ("zn", "nn0zd", "a2"),
        ("f1", "adantr", "zm", f"|- ( {F7} -> M e. ZZ )"),
        ("f2", "adantr", "zn", f"|- ( {F7} -> N e. ZZ )"),
        ("g1", "adantr", "f1", f"|- ( {G1} -> M e. ZZ )"),
        ("g2", "adantr", "f2", f"|- ( {G1} -> N e. ZZ )"),
        ("g3", "0zd", "", f"|- ( {G1} -> 0 e. ZZ )"),
        ("g4", "jca", "g3 g1"), ("g5", "jca", "g3 g2"),
        ("g6", "simpr", "", f"|- ( {G1} -> 0 < M )"),
        ("g7", "3jca", "g4 g5 g6"),
        ("g8", "ssfzo12bi", "", f"|- ( {Z7} -> ( {S7} <-> ( 0 <_ 0 /\\ "
         "M <_ N ) ) )"),
        ("g9", "syl", "g7 g8"),
        ("g10", "simplr", "", f"|- ( {G1} -> {S7} )"),
        ("g11", "mpbid", "g10 g9"),
        ("pos", "simprd", "g11"),
        ("h1", "adantr", "f1", f"|- ( {G2} -> M e. ZZ )"),
        ("h2", "adantr", "f2", f"|- ( {G2} -> N e. ZZ )"),
        ("h3", "zred", "h1"), ("h4", "zred", "h2"),
        ("h5", "0red", "", f"|- ( {G2} -> 0 e. RR )"),
        ("h6", "simpr", "", f"|- ( {G2} -> -. 0 < M )"),
        ("h7", "lenltd", "h3 h5", f"|- ( {G2} -> ( M <_ 0 <-> -. 0 < M ) )"),
        ("h8", "mpbird", "h6 h7"),
        ("h9", "simpllr", "", f"|- ( {G2} -> N e. NN0 )"),
        ("h10", "nn0ge0d", "h9"),
        ("npos", "letrd", "h3 h5 h4 h8 h10"),
        ("fw0", "pm2.61dan", "pos npos"),
        ("fw", "ex", "fw0"),
        ("e1", "adantr", "zm", f"|- ( {E7} -> M e. ZZ )"),
        ("e2", "adantr", "zn", f"|- ( {E7} -> N e. ZZ )"),
        ("e3", "simpr", "", f"|- ( {E7} -> M <_ N )"),
    ] + uz("u", E7, "M", "N", "e1", "e2", "e3") + [
        ("e4", "fzoss2", "", f"|- ( N e. {U('M')} -> {S7} )"),
        ("e5", "syl", "u e4"),
        ("bw", "ex", "e5"),
        ("qed", "impbid", "fw bw"),
    ],
)

# image_add_right_Icc
A8 = "( M e. ZZ /\\ N e. ZZ /\\ K e. ZZ )"
FX = "( x e. ZZ |-> ( x + K ) )"
R8 = "( ( M + K ) ... ( N + K ) )"
AB8 = "{ y | E. x e. ( M ... N ) y = ( x + K ) }"
E8 = f"( {A8} /\\ y e. {R8} )"
G8 = f"( {A8} /\\ x e. ( M ... N ) )"
DV8 = ["$d x y K $.", "$d x y M $.", "$d x y N $."]
fzimaadd = thm(
    "fzimaadd", "Finset.image__add__right__Icc", AB,
    "The image of a finite set of sequential integers under a translation.  "
    "Image form of ~ fzaddel , compare ~ mptfzshft .",
    A8, f"( {FX} \" ( M ... N ) ) = {R8}",
    [
        ("i1", "mptima", "", f"|- ( {FX} \" ( M ... N ) ) = "
         "ran ( x e. ( ZZ i^i ( M ... N ) ) |-> ( x + K ) )"),
        ("i2a", "fzssz", "", "|- ( M ... N ) C_ ZZ"),
        ("i2b", "sseqin2", "", "|- ( ( M ... N ) C_ ZZ <-> "
         "( ZZ i^i ( M ... N ) ) = ( M ... N ) )"),
        ("i2", "mpbi", "i2a i2b"),
        ("i3", "mpteq1", "", "|- ( ( ZZ i^i ( M ... N ) ) = ( M ... N ) -> "
         "( x e. ( ZZ i^i ( M ... N ) ) |-> ( x + K ) ) = "
         "( x e. ( M ... N ) |-> ( x + K ) ) )"),
        ("i4", "ax-mp", "i2 i3"),
        ("i5", "rneqi", "i4"),
        ("i6", "eqtri", "i1 i5"),
        ("i7", "eqid", "", "|- ( x e. ( M ... N ) |-> ( x + K ) ) = "
         "( x e. ( M ... N ) |-> ( x + K ) )"),
        ("i8", "rnmpt", "i7", f"|- ran ( x e. ( M ... N ) |-> ( x + K ) ) "
         f"= {AB8}"),
        ("i9", "eqtri", "i6 i8"),
        ("m", "simpl1", "", f"|- ( {E8} -> M e. ZZ )"),
        ("n", "simpl2", "", f"|- ( {E8} -> N e. ZZ )"),
        ("k", "simpl3", "", f"|- ( {E8} -> K e. ZZ )"),
        ("y", "simpr", "", f"|- ( {E8} -> y e. {R8} )"),
        ("yz0", "elfzelz", "", f"|- ( y e. {R8} -> y e. ZZ )"),
        ("yz", "syl", "y yz0"),
        ("d", "zsubcld", "yz k"),
        ("fa0", "fzaddel", "", "|- ( ( ( M e. ZZ /\\ N e. ZZ ) /\\ "
         "( ( y - K ) e. ZZ /\\ K e. ZZ ) ) -> ( ( y - K ) e. ( M ... N ) "
         f"<-> ( ( y - K ) + K ) e. {R8} ) )"),
        ("fa", "syl22anc", "m n d k fa0"),
        ("yc", "zcnd", "yz"), ("kc", "zcnd", "k"),
        ("np", "npcand", "yc kc"),
        ("el", "eleq1d", "np", f"|- ( {E8} -> ( ( ( y - K ) + K ) e. {R8} "
         f"<-> y e. {R8} ) )"),
        ("b", "bitrd", "fa el"),
        ("w", "mpbird", "y b"),
        ("eqc", "eqcomd", "np"),
        ("r1", "oveq1", "", "|- ( x = ( y - K ) -> ( x + K ) = "
         "( ( y - K ) + K ) )"),
        ("r2", "eqeq2d", "r1", "|- ( x = ( y - K ) -> ( y = ( x + K ) <-> "
         "y = ( ( y - K ) + K ) ) )"),
        ("r3", "rspcev", "r2", "|- ( ( ( y - K ) e. ( M ... N ) /\\ "
         "y = ( ( y - K ) + K ) ) -> E. x e. ( M ... N ) y = ( x + K ) )"),
        ("r4", "syl2anc", "w eqc r3"),
        ("fw", "ex", "r4"),
        ("gm", "simpl1", "", f"|- ( {G8} -> M e. ZZ )"),
        ("gn", "simpl2", "", f"|- ( {G8} -> N e. ZZ )"),
        ("gk", "simpl3", "", f"|- ( {G8} -> K e. ZZ )"),
        ("gx", "simpr", "", f"|- ( {G8} -> x e. ( M ... N ) )"),
        ("gz0", "elfzelz", "", "|- ( x e. ( M ... N ) -> x e. ZZ )"),
        ("gz", "syl", "gx gz0"),
        ("ga0", "fzaddel", "", "|- ( ( ( M e. ZZ /\\ N e. ZZ ) /\\ "
         "( x e. ZZ /\\ K e. ZZ ) ) -> ( x e. ( M ... N ) <-> "
         f"( x + K ) e. {R8} ) )"),
        ("ga1", "syl22anc", "gm gn gz gk ga0"),
        ("ga", "mpbid", "gx ga1"),
        ("gb0", "eleq1a", "", f"|- ( ( x + K ) e. {R8} -> ( y = ( x + K ) "
         f"-> y e. {R8} ) )"),
        ("gb", "syl", "ga gb0"),
        ("bw", "rexlimdva", "gb"),
        ("ib", "impbid", "fw bw"),
        ("ab", "eqabdv", "ib"),
        ("qed", "eqtr4id", "i9 ab"),
    ],
    dv=DV8,
)

# image_add_right_Ico
fzoimaadd = thm(
    "fzoimaadd", "Finset.image__add__right__Ico", AB,
    "The image of a half-open range of integers under a translation.  Image "
    "form of ~ fzoaddel , compare ~ fzimaadd .",
    A8, f"( {FX} \" ( M ..^ N ) ) = ( ( M + K ) ..^ ( N + K ) )",
    [
        ("m", "simp1", "", f"|- ( {A8} -> M e. ZZ )"),
        ("n", "simp2", "", f"|- ( {A8} -> N e. ZZ )"),
        ("k", "simp3", "", f"|- ( {A8} -> K e. ZZ )"),
        ("n1a", "peano2zm", "", "|- ( N e. ZZ -> ( N - 1 ) e. ZZ )"),
        ("n1", "syl", "n n1a"),
        ("a1a", "fzoval", "", "|- ( N e. ZZ -> ( M ..^ N ) = "
         "( M ... ( N - 1 ) ) )"),
        ("a1", "syl", "n a1a"),
        ("a2", "imaeq2d", "a1", f"|- ( {A8} -> ( {FX} \" ( M ..^ N ) ) = "
         f"( {FX} \" ( M ... ( N - 1 ) ) ) )"),
        ("a3a", "fzimaadd", "", "|- ( ( M e. ZZ /\\ ( N - 1 ) e. ZZ /\\ "
         f"K e. ZZ ) -> ( {FX} \" ( M ... ( N - 1 ) ) ) = "
         "( ( M + K ) ... ( ( N - 1 ) + K ) ) )"),
        ("a3", "syl3anc", "m n1 k a3a"),
        ("a4", "eqtrd", "a2 a3"),
        ("b1", "zaddcld", "n k"),
        ("b2a", "fzoval", "", "|- ( ( N + K ) e. ZZ -> ( ( M + K ) ..^ "
         "( N + K ) ) = ( ( M + K ) ... ( ( N + K ) - 1 ) ) )"),
        ("b2", "syl", "b1 b2a"),
        ("nc", "zcnd", "n"), ("kc", "zcnd", "k"),
        ("one", "1cnd", "", f"|- ( {A8} -> 1 e. CC )"),
        ("b3a", "addsub", "", "|- ( ( N e. CC /\\ K e. CC /\\ 1 e. CC ) -> "
         "( ( N + K ) - 1 ) = ( ( N - 1 ) + K ) )"),
        ("b3", "syl3anc", "nc kc one b3a"),
        ("b4", "oveq2d", "b3", f"|- ( {A8} -> ( ( M + K ) ... ( ( N + K ) - "
         "1 ) ) = ( ( M + K ) ... ( ( N - 1 ) + K ) ) )"),
        ("b5", "eqtrd", "b2 b4"),
        ("qed", "eqtr4d", "a4 b5"),
    ],
    dv=["$d x K $.", "$d x M $.", "$d x N $."],
)

# Set.Ici_subset_Ici
S9 = f"{U('N')} C_ {U('M')}"
F9 = f"( {A3} /\\ {S9} )"
E9 = f"( {A3} /\\ M <_ N )"
uzssbi = thm(
    "uzssbi", "Set.Ici__subset__Ici", SB,
    "An upper set of integers is a subset of another one if and only if its "
    "lower bound is at least the other one.  Biconditional form of ~ uzss .",
    A3, f"( {S9} <-> M <_ N )",
    [
        ("f1", "simpr", "", f"|- ( {F9} -> {S9} )"),
        ("f2", "simplr", "", f"|- ( {F9} -> N e. ZZ )"),
        ("f3a", "uzid", "", f"|- ( N e. ZZ -> N e. {U('N')} )"),
        ("f3", "syl", "f2 f3a"),
        ("f4", "sseldd", "f1 f3"),
        ("f5", "eluzle", "", f"|- ( N e. {U('M')} -> M <_ N )"),
        ("f6", "syl", "f4 f5"),
        ("fw", "ex", "f6"),
        ("e1", "simpll", "", f"|- ( {E9} -> M e. ZZ )"),
        ("e2", "simplr", "", f"|- ( {E9} -> N e. ZZ )"),
        ("e3", "simpr", "", f"|- ( {E9} -> M <_ N )"),
    ] + uz("u", E9, "M", "N", "e1", "e2", "e3") + [
        ("e4", "uzss", "", f"|- ( N e. {U('M')} -> {S9} )"),
        ("e5", "syl", "u e4"),
        ("bw", "ex", "e5"),
        ("qed", "impbid", "fw bw"),
    ],
)

# Set.Ici_ssubset_Ici
uzpssbi = thm(
    "uzpssbi", "Set.Ici__ssubset__Ici", SB,
    "An upper set of integers is a proper subset of another one if and only "
    "if its lower bound is strictly greater.  Compare ~ uzssbi .",
    A3, f"( {U('N')} C. {U('M')} <-> M < N )",
    [
        ("p", "df-pss", "", f"|- ( {U('N')} C. {U('M')} <-> ( {S9} /\\ "
         f"{U('N')} =/= {U('M')} ) )"),
        ("s", "uzssbi", "", f"|- ( {A3} -> ( {S9} <-> M <_ N ) )"),
        ("e0", "uz11", "", f"|- ( N e. ZZ -> ( {U('N')} = {U('M')} <-> "
         "N = M ) )"),
        ("e1", "simpr", "", f"|- ( {A3} -> N e. ZZ )"),
        ("e2", "syl", "e1 e0"),
        ("e3", "necon3bid", "e2", f"|- ( {A3} -> ( {U('N')} =/= {U('M')} "
         "<-> N =/= M ) )"),
        ("a", "anbi12d", "s e3"),
        ("b", "bitrid", "p a"),
        ("m", "simpl", "", f"|- ( {A3} -> M e. ZZ )"),
        ("mr", "zred", "m"), ("nr", "zred", "e1"),
        ("l0", "ltlen", "", "|- ( ( M e. RR /\\ N e. RR ) -> ( M < N <-> "
         "( M <_ N /\\ N =/= M ) ) )"),
        ("l", "syl2anc", "mr nr l0"),
        ("qed", "bitr4d", "b l"),
    ],
)

# Set.insert_Ioi
U1 = U("( M + 1 )")
uzunsn = thm(
    "uzunsn", "Set.insert__Ioi", SB,
    "An upper set of integers is its lower bound together with the upper "
    "set starting one later.  Compare ~ uzp1 and ~ uzsplit .",
    "M e. ZZ", f"( {{ M }} u. {U1} ) = {U('M')}",
    [
        ("a", "uzid", "", f"|- ( M e. ZZ -> M e. {U('M')} )"),
        ("b", "peano2uz", "", f"|- ( M e. {U('M')} -> ( M + 1 ) e. "
         f"{U('M')} )"),
        ("c", "syl", "a b"),
        ("d", "uzsplit", "", f"|- ( ( M + 1 ) e. {U('M')} -> {U('M')} = "
         f"( ( M ... ( ( M + 1 ) - 1 ) ) u. {U1} ) )"),
        ("e", "syl", "c d"),
        ("f", "zcn", "", "|- ( M e. ZZ -> M e. CC )"),
        ("g", "pncan1", "", "|- ( M e. CC -> ( ( M + 1 ) - 1 ) = M )"),
        ("h", "syl", "f g"),
        ("i", "oveq2d", "h", "|- ( M e. ZZ -> ( M ... ( ( M + 1 ) - 1 ) ) = "
         "( M ... M ) )"),
        ("j", "fzsn", "", "|- ( M e. ZZ -> ( M ... M ) = { M } )"),
        ("k", "eqtrd", "i j"),
        ("l", "uneq1d", "k", f"|- ( M e. ZZ -> ( ( M ... ( ( M + 1 ) - 1 ) ) "
         f"u. {U1} ) = ( {{ M }} u. {U1} ) )"),
        ("o", "eqtrd", "e l"),
        ("qed", "eqcomd", "o"),
    ],
)

# Set.Ici_sdiff_left
uzdifsn = thm(
    "uzdifsn", "Set.Ici__sdiff__left", SB,
    "Removing the lower bound from an upper set of integers.  Compare "
    "~ uzunsn and ~ fzdif1 .",
    "M e. ZZ", f"( {U('M')} \\ {{ M }} ) = {U1}",
    [
        ("a", "uzunsn", "", f"|- ( M e. ZZ -> ( {{ M }} u. {U1} ) = "
         f"{U('M')} )"),
        ("b", "difeq1d", "a", f"|- ( M e. ZZ -> ( ( {{ M }} u. {U1} ) \\ "
         f"{{ M }} ) = ( {U('M')} \\ {{ M }} ) )"),
        ("c", "uncom", "", f"|- ( {{ M }} u. {U1} ) = ( {U1} u. {{ M }} )"),
        ("d", "difeq1i", "c", f"|- ( ( {{ M }} u. {U1} ) \\ {{ M }} ) = "
         f"( ( {U1} u. {{ M }} ) \\ {{ M }} )"),
        ("e", "difun2", "", f"|- ( ( {U1} u. {{ M }} ) \\ {{ M }} ) = "
         f"( {U1} \\ {{ M }} )"),
        ("f", "eqtri", "d e"),
        ("f1", "a1i", "f", f"|- ( M e. ZZ -> ( ( {{ M }} u. {U1} ) \\ "
         f"{{ M }} ) = ( {U1} \\ {{ M }} ) )"),
        ("g", "eqtr3d", "f1 b"),
        ("z", "id", "", "|- ( M e. ZZ -> M e. ZZ )"),
        ("mr", "zred", "z"),
        ("m1", "peano2zd", "z"), ("m1r", "zred", "m1"),
        ("lt", "ltp1d", "mr"),
        ("nl", "ltnled", "mr m1r", "|- ( M e. ZZ -> ( M < ( M + 1 ) <-> "
         "-. ( M + 1 ) <_ M ) )"),
        ("nl2", "mpbid", "lt nl"),
        ("h", "eluzle", "", f"|- ( M e. {U1} -> ( M + 1 ) <_ M )"),
        ("i", "nsyl", "nl2 h"),
        ("j0", "difsn", "", f"|- ( -. M e. {U1} -> ( {U1} \\ {{ M }} ) = "
         f"{U1} )"),
        ("j", "syl", "i j0"),
        ("qed", "eqtr3d", "g j"),
    ],
)

# Set.Icc_union_Ici_eq_Ici
fzunuz = thm(
    "fzunuz", "Set.Icc__union__Ici__eq__Ici", SL,
    "A finite set of sequential integers together with the upper set "
    "starting at its upper endpoint.  Compare ~ uzsplit and ~ fzouzsplit .",
    H5, f"( ( M ... N ) u. {U('N')} ) = {U('M')}",
    [
        ("a0", "fzisfzounsn", "", f"|- ( {H5} -> ( M ... N ) = "
         "( ( M ..^ N ) u. { N } ) )"),
        ("a1", "uneq1d", "a0", f"|- ( {H5} -> ( ( M ... N ) u. {U('N')} ) "
         f"= ( ( ( M ..^ N ) u. {{ N }} ) u. {U('N')} ) )"),
        ("a2", "unass", "", f"|- ( ( ( M ..^ N ) u. {{ N }} ) u. {U('N')} ) "
         f"= ( ( M ..^ N ) u. ( {{ N }} u. {U('N')} ) )"),
        ("a3", "eqtrdi", "a1 a2"),
        ("b1", "eluzelz", "", f"|- ( {H5} -> N e. ZZ )"),
        ("b2a", "uzid", "", f"|- ( N e. ZZ -> N e. {U('N')} )"),
        ("b2", "syl", "b1 b2a"),
        ("b3a", "snssi", "", f"|- ( N e. {U('N')} -> {{ N }} C_ {U('N')} )"),
        ("b3", "syl", "b2 b3a"),
        ("b4a", "ssequn1", "", f"|- ( {{ N }} C_ {U('N')} <-> "
         f"( {{ N }} u. {U('N')} ) = {U('N')} )"),
        ("b4", "sylib", "b3 b4a"),
        ("b5", "uneq2d", "b4", f"|- ( {H5} -> ( ( M ..^ N ) u. ( {{ N }} u. "
         f"{U('N')} ) ) = ( ( M ..^ N ) u. {U('N')} ) )"),
        ("a4", "eqtrd", "a3 b5"),
        ("c", "fzouzsplit", "", f"|- ( {H5} -> {U('M')} = ( ( M ..^ N ) u. "
         f"{U('N')} ) )"),
        ("qed", "eqtr4d", "a4 c"),
    ],
)

ALL = [ssfz12bi, ssfzfzobi, fzeqsn, fzpss1, fzpss2, fzin, fzoin, fzdifpr,
       fzodifsn, fzodiffzo, fzdiffzo, fzdiffzo2, fzodif3, fzo0ssbi,
       fzimaadd, fzoimaadd, uzssbi, uzpssbi, uzunsn, uzdifsn, fzunuz]
