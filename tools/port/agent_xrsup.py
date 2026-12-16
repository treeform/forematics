"""Suprema and infima of extended reals, and of bounded sets of reals."""
AUTHOR = "opus"
CLD = "Mathlib.Order.CompleteLattice.Defs"
CLB = "Mathlib.Order.CompleteLattice.Basic"
CCL = "Mathlib.Order.ConditionallyCompleteLattice.Basic"
RAR = "Mathlib.Algebra.Order.Archimedean.Real.Basic"

P = "( A C_ RR* /\\ B e. RR* )"
S = "sup ( A , RR* , < )"
I = "inf ( A , RR* , < )"
DV = ["$d x y $.", "$d x y A $.", "$d x y B $."]


def thm(label, lean, module, text, concl, steps, dv=None):
    """Packs one closed theorem."""
    d = dict(
        label=label, lean=lean, module=module, text=text, hyps=[],
        concl=concl, steps=steps,
    )
    if dv:
        d["dvlines"] = dv
    return d


def mem(c, inner):
    """Returns steps for ` A C_ RR* ` and ` B e. RR* ` in context ` c `.

    ` inner ` is the number of extra conjunctions wrapped around ` P `.
    """
    names = {0: ("simpl", "simpr"), 1: ("simpll", "simplr"),
             2: ("simplll", "simpllr")}[inner]
    return [
        ("ma", names[0], "", f"|- ( {c} -> A C_ RR* )"),
        ("mb", names[1], "", f"|- ( {c} -> B e. RR* )"),
    ]


# le_sSup_iff.
RU = "A. y e. RR* ( A. x e. A x <_ y -> B <_ y )"
C1 = f"( ( {P} /\\ B <_ {S} ) /\\ y e. RR* )"
C2 = f"( {P} /\\ {RU} )"
supxrgeub = thm(
    "supxrgeub", "le__sSup__iff", CLD,
    "An extended real is less than or equal to the supremum of a set iff "
    "it is less than or equal to every upper bound of the set.  Compare "
    "~ supxrleub .",
    f"|- ( {P} -> ( B <_ {S} <-> {RU} ) )",
    mem(C1, 2) + [
        ("bs", "simplr", "", f"|- ( {C1} -> B <_ {S} )"),
        ("yy", "simpr", "", f"|- ( {C1} -> y e. RR* )"),
        ("sc", "supxrcl", "", f"|- ( A C_ RR* -> {S} e. RR* )"),
        ("sc1", "syl", "ma sc"),
        ("u1", "supxrleub", "",
         f"|- ( ( A C_ RR* /\\ y e. RR* ) -> ( {S} <_ y <-> "
         "A. x e. A x <_ y ) )"),
        ("u2", "syl2anc", "ma yy u1"),
        ("u3", "biimprd", "u2"),
        ("u4", "xrletr", "",
         f"|- ( ( B e. RR* /\\ {S} e. RR* /\\ y e. RR* ) -> "
         f"( ( B <_ {S} /\\ {S} <_ y ) -> B <_ y ) )"),
        ("u5", "syl3anc", "mb sc1 yy u4"),
        ("u6", "mpand", "bs u5"),
        ("u7", "syld", "u3 u6"),
        ("u8", "ralrimiva", "u7",
         f"|- ( ( {P} /\\ B <_ {S} ) -> {RU} )"),
        ("na", "simpll", "", f"|- ( {C2} -> A C_ RR* )"),
        ("nb", "simplr", "", f"|- ( {C2} -> B e. RR* )"),
        ("r", "simpr", "", f"|- ( {C2} -> {RU} )"),
        ("sc2", "syl", "na sc"),
        ("h1", "breq2", "", f"|- ( y = {S} -> ( x <_ y <-> x <_ {S} ) )"),
        ("h2", "ralbidv", "h1",
         f"|- ( y = {S} -> ( A. x e. A x <_ y <-> A. x e. A x <_ {S} ) )"),
        ("h3", "breq2", "", f"|- ( y = {S} -> ( B <_ y <-> B <_ {S} ) )"),
        ("h4", "imbi12d", "h2 h3"),
        ("v1", "rspcv", "h4",
         f"|- ( {S} e. RR* -> ( {RU} -> ( A. x e. A x <_ {S} -> "
         f"B <_ {S} ) ) )"),
        ("v2", "sylc", "sc2 r v1"),
        ("w1", "supxrleub", "",
         f"|- ( ( A C_ RR* /\\ {S} e. RR* ) -> ( {S} <_ {S} <-> "
         f"A. x e. A x <_ {S} ) )"),
        ("w2", "syl2anc", "na sc2 w1"),
        ("w3", "xrleid", "", f"|- ( {S} e. RR* -> {S} <_ {S} )"),
        ("w4", "syl", "sc2 w3"),
        ("w5", "mpbid", "w4 w2"),
        ("w6", "mpd", "w5 v2"),
        ("e", "impbida", "u8 w6"),
    ],
    DV,
)

# sInf_le_iff.
RL = "A. y e. RR* ( A. x e. A y <_ x -> y <_ B )"
D1 = f"( ( {P} /\\ {I} <_ B ) /\\ y e. RR* )"
D2 = f"( {P} /\\ {RL} )"
infxrlelb = thm(
    "infxrlelb", "sInf__le__iff", CLD,
    "The infimum of a set of extended reals is less than or equal to an "
    "extended real iff every lower bound of the set is.  Compare "
    "~ infxrgelb .",
    f"|- ( {P} -> ( {I} <_ B <-> {RL} ) )",
    mem(D1, 2) + [
        ("ib", "simplr", "", f"|- ( {D1} -> {I} <_ B )"),
        ("yy", "simpr", "", f"|- ( {D1} -> y e. RR* )"),
        ("ic", "infxrcl", "", f"|- ( A C_ RR* -> {I} e. RR* )"),
        ("ic1", "syl", "ma ic"),
        ("u1", "infxrgelb", "",
         f"|- ( ( A C_ RR* /\\ y e. RR* ) -> ( y <_ {I} <-> "
         "A. x e. A y <_ x ) )"),
        ("u2", "syl2anc", "ma yy u1"),
        ("u3", "biimprd", "u2"),
        ("u4", "xrletr", "",
         f"|- ( ( y e. RR* /\\ {I} e. RR* /\\ B e. RR* ) -> "
         f"( ( y <_ {I} /\\ {I} <_ B ) -> y <_ B ) )"),
        ("u5", "syl3anc", "yy ic1 mb u4"),
        ("u6", "mpan2d", "ib u5"),
        ("u7", "syld", "u3 u6"),
        ("u8", "ralrimiva", "u7",
         f"|- ( ( {P} /\\ {I} <_ B ) -> {RL} )"),
        ("na", "simpll", "", f"|- ( {D2} -> A C_ RR* )"),
        ("r", "simpr", "", f"|- ( {D2} -> {RL} )"),
        ("ic2", "syl", "na ic"),
        ("h1", "breq1", "", f"|- ( y = {I} -> ( y <_ x <-> {I} <_ x ) )"),
        ("h2", "ralbidv", "h1",
         f"|- ( y = {I} -> ( A. x e. A y <_ x <-> A. x e. A {I} <_ x ) )"),
        ("h3", "breq1", "", f"|- ( y = {I} -> ( y <_ B <-> {I} <_ B ) )"),
        ("h4", "imbi12d", "h2 h3"),
        ("v1", "rspcv", "h4",
         f"|- ( {I} e. RR* -> ( {RL} -> ( A. x e. A {I} <_ x -> "
         f"{I} <_ B ) ) )"),
        ("v2", "sylc", "ic2 r v1"),
        ("w1", "infxrgelb", "",
         f"|- ( ( A C_ RR* /\\ {I} e. RR* ) -> ( {I} <_ {I} <-> "
         f"A. x e. A {I} <_ x ) )"),
        ("w2", "syl2anc", "na ic2 w1"),
        ("w3", "xrleid", "", f"|- ( {I} e. RR* -> {I} <_ {I} )"),
        ("w4", "syl", "ic2 w3"),
        ("w5", "mpbid", "w4 w2"),
        ("w6", "mpd", "w5 v2"),
        ("e", "impbida", "u8 w6"),
    ],
    DV,
)

# le_sSup_iff_forall_lt.
RT = "A. y e. RR* ( y < B -> E. x e. A y < x )"
E1 = f"( ( {P} /\\ B <_ {S} ) /\\ y e. RR* )"
E2 = f"( {P} /\\ {RT} )"
supxrgelt = thm(
    "supxrgelt", "le__sSup__iff__forall__lt", CLD,
    "An extended real is less than or equal to the supremum of a set iff "
    "every extended real below it is exceeded by an element of the set.  "
    "Compare ~ supxrlub .",
    f"|- ( {P} -> ( B <_ {S} <-> {RT} ) )",
    mem(E1, 2) + [
        ("bs", "simplr", "", f"|- ( {E1} -> B <_ {S} )"),
        ("yy", "simpr", "", f"|- ( {E1} -> y e. RR* )"),
        ("sc", "supxrcl", "", f"|- ( A C_ RR* -> {S} e. RR* )"),
        ("sc1", "syl", "ma sc"),
        ("u1", "xrltletr", "",
         f"|- ( ( y e. RR* /\\ B e. RR* /\\ {S} e. RR* ) -> "
         f"( ( y < B /\\ B <_ {S} ) -> y < {S} ) )"),
        ("u2", "syl3anc", "yy mb sc1 u1"),
        ("u3", "mpan2d", "bs u2"),
        ("u4", "supxrlub", "",
         f"|- ( ( A C_ RR* /\\ y e. RR* ) -> ( y < {S} <-> "
         "E. x e. A y < x ) )"),
        ("u5", "syl2anc", "ma yy u4"),
        ("u6", "biimpd", "u5"),
        ("u7", "syld", "u3 u6"),
        ("u8", "ralrimiva", "u7",
         f"|- ( ( {P} /\\ B <_ {S} ) -> {RT} )"),
        ("na", "simpll", "", f"|- ( {E2} -> A C_ RR* )"),
        ("nb", "simplr", "", f"|- ( {E2} -> B e. RR* )"),
        ("r", "simpr", "", f"|- ( {E2} -> {RT} )"),
        ("sc2", "syl", "na sc"),
        ("h1", "breq1", "", f"|- ( y = {S} -> ( y < B <-> {S} < B ) )"),
        ("h2", "breq1", "", f"|- ( y = {S} -> ( y < x <-> {S} < x ) )"),
        ("h3", "rexbidv", "h2",
         f"|- ( y = {S} -> ( E. x e. A y < x <-> E. x e. A {S} < x ) )"),
        ("h4", "imbi12d", "h1 h3"),
        ("v1", "rspcv", "h4",
         f"|- ( {S} e. RR* -> ( {RT} -> ( {S} < B -> "
         f"E. x e. A {S} < x ) ) )"),
        ("v2", "sylc", "sc2 r v1"),
        ("w1", "supxrlub", "",
         f"|- ( ( A C_ RR* /\\ {S} e. RR* ) -> ( {S} < {S} <-> "
         f"E. x e. A {S} < x ) )"),
        ("w2", "syl2anc", "na sc2 w1"),
        ("w3", "biimprd", "w2"),
        ("w4", "syld", "v2 w3"),
        ("w5", "xrltnr", "", f"|- ( {S} e. RR* -> -. {S} < {S} )"),
        ("w6", "syl", "sc2 w5"),
        ("w7", "mtod", "w6 w4"),
        ("w8", "xrlenlt", "",
         f"|- ( ( B e. RR* /\\ {S} e. RR* ) -> ( B <_ {S} <-> "
         f"-. {S} < B ) )"),
        ("w9", "syl2anc", "nb sc2 w8"),
        ("w10", "mpbird", "w7 w9"),
        ("e", "impbida", "u8 w10"),
    ],
    DV,
)

# sInf_union, in the form of supxrun.
IA = "inf ( A , RR* , < )"
IB = "inf ( B , RR* , < )"
IU = "inf ( ( A u. B ) , RR* , < )"
PU = f"( A C_ RR* /\\ B C_ RR* /\\ {IA} <_ {IB} )"
infxrun = thm(
    "infxrun", "sInf__union", CLB,
    "The infimum of the union of two sets of extended reals is the smaller "
    "of their infima.  Compare ~ supxrun .",
    f"|- ( {PU} -> {IU} = {IA} )",
    [
        ("a", "simp1", "", f"|- ( {PU} -> A C_ RR* )"),
        ("b", "simp2", "", f"|- ( {PU} -> B C_ RR* )"),
        ("h", "simp3", "", f"|- ( {PU} -> {IA} <_ {IB} )"),
        ("u", "unssd", "a b"),
        ("ia0", "infxrcl", "", f"|- ( A C_ RR* -> {IA} e. RR* )"),
        ("ia", "syl", "a ia0"),
        ("iu0", "infxrcl", "", f"|- ( ( A u. B ) C_ RR* -> {IU} e. RR* )"),
        ("iu", "syl", "u iu0"),
        ("s0", "ssun1", "", "|- A C_ ( A u. B )"),
        ("s1", "a1i", "s0", f"|- ( {PU} -> A C_ ( A u. B ) )"),
        ("t0", "infxrss", "",
         f"|- ( ( A C_ ( A u. B ) /\\ ( A u. B ) C_ RR* ) -> "
         f"{IU} <_ {IA} )"),
        ("t1", "syl2anc", "s1 u t0"),
        ("g0", "infxrgelb", "",
         f"|- ( ( A C_ RR* /\\ {IA} e. RR* ) -> ( {IA} <_ {IA} <-> "
         f"A. x e. A {IA} <_ x ) )"),
        ("g1", "syl2anc", "a ia g0"),
        ("g2", "xrleid", "", f"|- ( {IA} e. RR* -> {IA} <_ {IA} )"),
        ("g3", "syl", "ia g2"),
        ("g4", "mpbid", "g3 g1"),
        ("g5", "infxrgelb", "",
         f"|- ( ( B C_ RR* /\\ {IA} e. RR* ) -> ( {IA} <_ {IB} <-> "
         f"A. x e. B {IA} <_ x ) )"),
        ("g6", "syl2anc", "b ia g5"),
        ("g7", "mpbid", "h g6"),
        ("g8", "jca", "g4 g7"),
        ("g9", "ralunb", "",
         f"|- ( A. x e. ( A u. B ) {IA} <_ x <-> "
         f"( A. x e. A {IA} <_ x /\\ A. x e. B {IA} <_ x ) )"),
        ("g10", "sylibr", "g8 g9"),
        ("g11", "infxrgelb", "",
         f"|- ( ( ( A u. B ) C_ RR* /\\ {IA} e. RR* ) -> "
         f"( {IA} <_ {IU} <-> A. x e. ( A u. B ) {IA} <_ x ) )"),
        ("g12", "syl2anc", "u ia g11"),
        ("t2", "mpbird", "g10 g12"),
        ("t3", "xrletri3", "",
         f"|- ( ( {IU} e. RR* /\\ {IA} e. RR* ) -> ( {IU} = {IA} <-> "
         f"( {IU} <_ {IA} /\\ {IA} <_ {IU} ) ) )"),
        ("t4", "syl2anc", "iu ia t3"),
        ("t5", "jca", "t1 t2"),
        ("t6", "mpbird", "t5 t4"),
    ],
    ["$d x A $.", "$d x B $."],
)


def rss(label, lean, text, sup):
    """Returns the comparison of real suprema or infima of nested sets."""
    op = "sup" if sup else "inf"
    bnd = "y <_ x" if sup else "x <_ y"
    a, b = f"{op} ( A , RR , < )", f"{op} ( B , RR , < )"
    ax, bx = f"{op} ( A , RR* , < )", f"{op} ( B , RR* , < )"
    ex = f"E. x e. RR A. y e. B {bnd}"
    pa = f"( A C_ B /\\ A =/= (/) /\\ ( B C_ RR /\\ {ex} ) )"
    concl = f"{a} <_ {b}" if sup else f"{b} <_ {a}"
    xconcl = f"{ax} <_ {bx}" if sup else f"{bx} <_ {ax}"
    re = "supxrre" if sup else "infxrre"
    return thm(
        label, lean, CCL, text,
        f"|- ( {pa} -> {concl} )",
        [
            ("ab", "simp1", "", f"|- ( {pa} -> A C_ B )"),
            ("an", "simp2", "", f"|- ( {pa} -> A =/= (/) )"),
            ("br", "simp3l", "", f"|- ( {pa} -> B C_ RR )"),
            ("bb", "simp3r", "", f"|- ( {pa} -> {ex} )"),
            ("ar", "sstrd", "ab br"),
            ("bn0", "ssn0", "",
             "|- ( ( A C_ B /\\ A =/= (/) ) -> B =/= (/) )"),
            ("bn", "syl2anc", "ab an bn0"),
            ("k1", "ssralv", "",
             f"|- ( A C_ B -> ( A. y e. B {bnd} -> A. y e. A {bnd} ) )"),
            ("k2", "reximdv", "k1",
             f"|- ( A C_ B -> ( {ex} -> E. x e. RR A. y e. A {bnd} ) )"),
            ("ak", "sylc", "ab bb k2"),
            ("rx0", "ressxr", ""),
            ("rx", "a1i", "rx0", f"|- ( {pa} -> RR C_ RR* )"),
            ("bx", "sstrd", "br rx"),
            ("x0", "supxrss" if sup else "infxrss", "",
             f"|- ( ( A C_ B /\\ B C_ RR* ) -> {xconcl} )"),
            ("x1", "syl2anc", "ab bx x0"),
            ("ea0", re, "",
             f"|- ( ( A C_ RR /\\ A =/= (/) /\\ E. x e. RR A. y e. A {bnd} ) "
             f"-> {ax} = {a} )"),
            ("ea", "syl3anc", "ar an ak ea0"),
            ("eb0", re, "",
             f"|- ( ( B C_ RR /\\ B =/= (/) /\\ {ex} ) -> {bx} = {b} )"),
            ("eb", "syl3anc", "br bn bb eb0"),
            ("e", "breq12d", "ea eb" if sup else "eb ea",
             f"|- ( {pa} -> ( {xconcl} <-> {concl} ) )"),
            ("f", "mpbid", "x1 e"),
        ],
        ["$d x y $.", "$d x y A $.", "$d x y B $."],
    )


suprss = rss(
    "suprss", "csSup__le__csSup",
    "A nonempty subset of a bounded set of reals has a smaller supremum.  "
    "Compare ~ supxrss .",
    True,
)

infrss = rss(
    "infrss", "csInf__le__csInf",
    "A nonempty subset of a set of reals bounded below has a larger "
    "infimum.  Compare ~ infxrss .",
    False,
)

H = "( A C_ RR /\\ A =/= (/) /\\ E. x e. RR A. y e. A x <_ y )"
PR = f"( {H} /\\ C e. RR+ )"
IR = "inf ( A , RR , < )"
IC = f"( {IR} + C )"
infrltrp = thm(
    "infrltrp", "Real.lt__sInf__add__pos", RAR,
    "For every positive real there is an element of a nonempty set of reals "
    "bounded below which is less than the infimum plus that real.  "
    "Mathlib does not need the bound, because there the infimum of a set "
    "unbounded below is zero.",
    f"|- ( {PR} -> E. z e. A z < {IC} )",
    [
        ("h", "simpl", "", f"|- ( {PR} -> {H} )"),
        ("c", "simpr", "", f"|- ( {PR} -> C e. RR+ )"),
        ("ar", "simpl1", "", f"|- ( {PR} -> A C_ RR )"),
        ("i0", "infrecl", "", f"|- ( {H} -> {IR} e. RR )"),
        ("i", "syl", "h i0"),
        ("cr", "rpred", "c"),
        ("ic", "readdcld", "i cr"),
        ("l1", "ltaddrpd", "i c"),
        ("l2", "ltnle", "",
         f"|- ( ( {IR} e. RR /\\ {IC} e. RR ) -> ( {IR} < {IC} <-> "
         f"-. {IC} <_ {IR} ) )"),
        ("l3", "syl2anc", "i ic l2"),
        ("l4", "mpbid", "l1 l3"),
        ("l5", "infregelb", "",
         f"|- ( ( {H} /\\ {IC} e. RR ) -> ( {IC} <_ {IR} <-> "
         f"A. z e. A {IC} <_ z ) )"),
        ("l6", "syl2anc", "h ic l5"),
        ("l7", "mtbid", "l4 l6"),
        ("l8", "rexnal", "",
         f"|- ( E. z e. A -. {IC} <_ z <-> -. A. z e. A {IC} <_ z )"),
        ("l9", "sylibr", "l7 l8"),
        ("zr", "sselda", "ar", f"|- ( ( {PR} /\\ z e. A ) -> z e. RR )"),
        ("icz", "adantr", "ic", f"|- ( ( {PR} /\\ z e. A ) -> {IC} e. RR )"),
        ("m1", "ltnle", "",
         f"|- ( ( z e. RR /\\ {IC} e. RR ) -> ( z < {IC} <-> "
         f"-. {IC} <_ z ) )"),
        ("m2", "syl2anc", "zr icz m1"),
        ("m3", "rexbidva", "m2",
         f"|- ( {PR} -> ( E. z e. A z < {IC} <-> "
         f"E. z e. A -. {IC} <_ z ) )"),
        ("m4", "mpbird", "l9 m3"),
    ],
    ["$d x y z $.", "$d x y z A $.", "$d x y z C $."],
)

ALL = [supxrgeub, infxrlelb, supxrgelt, infxrun, suprss, infrss, infrltrp]
