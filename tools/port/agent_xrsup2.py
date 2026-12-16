"""Suprema and infima of extended reals compared strictly, with an added
element, and the infimum of a bounded set of reals below its supremum."""
AUTHOR = "opus"
CLD = "Mathlib.Order.CompleteLattice.Defs"
CLB = "Mathlib.Order.CompleteLattice.Basic"
CCL = "Mathlib.Order.ConditionallyCompleteLattice.Basic"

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


# sSup_lt_iff.
UB = "A. x e. A x <_ y"
EU = f"E. y e. RR* ( y < B /\\ {UB} )"
F1 = f"( {P} /\\ {S} < B )"
R1 = f"( ( {P} /\\ y e. RR* ) /\\ ( y < B /\\ {UB} ) )"
supxrlt = thm(
    "supxrlt", "sSup__lt__iff", CLD,
    "The supremum of a set of extended reals is less than an extended real "
    "iff some upper bound of the set is.  Compare ~ supxrleub .",
    f"|- ( {P} -> ( {S} < B <-> {EU} ) )",
    [
        ("sc", "supxrcl", "", f"|- ( A C_ RR* -> {S} e. RR* )"),
        ("fa", "simpll", "", f"|- ( {F1} -> A C_ RR* )"),
        ("fs", "simpr", "", f"|- ( {F1} -> {S} < B )"),
        ("fc", "syl", "fa sc"),
        ("w1", "supxrleub", "",
         f"|- ( ( A C_ RR* /\\ {S} e. RR* ) -> ( {S} <_ {S} <-> "
         f"A. x e. A x <_ {S} ) )"),
        ("w2", "syl2anc", "fa fc w1"),
        ("w3", "xrleid", "", f"|- ( {S} e. RR* -> {S} <_ {S} )"),
        ("w4", "syl", "fc w3"),
        ("w5", "mpbid", "w4 w2"),
        ("j", "jca", "fs w5"),
        ("h1", "breq1", "", f"|- ( y = {S} -> ( y < B <-> {S} < B ) )"),
        ("h2", "breq2", "", f"|- ( y = {S} -> ( x <_ y <-> x <_ {S} ) )"),
        ("h3", "ralbidv", "h2",
         f"|- ( y = {S} -> ( {UB} <-> A. x e. A x <_ {S} ) )"),
        ("h4", "anbi12d", "h1 h3"),
        ("v", "rspcev", "h4",
         f"|- ( ( {S} e. RR* /\\ ( {S} < B /\\ A. x e. A x <_ {S} ) ) -> "
         f"{EU} )"),
        ("fw0", "syl2anc", "fc j v"),
        ("fw", "ex", "fw0"),
        ("ra", "simplll", "", f"|- ( {R1} -> A C_ RR* )"),
        ("rb", "simpllr", "", f"|- ( {R1} -> B e. RR* )"),
        ("ry", "simplr", "", f"|- ( {R1} -> y e. RR* )"),
        ("yb", "simprl", "", f"|- ( {R1} -> y < B )"),
        ("al", "simprr", "", f"|- ( {R1} -> {UB} )"),
        ("rc", "syl", "ra sc"),
        ("u1", "supxrleub", "",
         f"|- ( ( A C_ RR* /\\ y e. RR* ) -> ( {S} <_ y <-> {UB} ) )"),
        ("u2", "syl2anc", "ra ry u1"),
        ("u3", "mpbird", "al u2"),
        ("u4", "xrlelttr", "",
         f"|- ( ( {S} e. RR* /\\ y e. RR* /\\ B e. RR* ) -> "
         f"( ( {S} <_ y /\\ y < B ) -> {S} < B ) )"),
        ("u5", "syl3anc", "rc ry rb u4"),
        ("u6", "mp2and", "u3 yb u5"),
        ("u7", "ex", "u6"),
        ("u8", "rexlimdva", "u7"),
        ("e", "impbid", "fw u8"),
    ],
    DV,
)

# lt_sInf_iff.
LB = "A. x e. A y <_ x"
EL = f"E. y e. RR* ( B < y /\\ {LB} )"
G1 = f"( {P} /\\ B < {I} )"
R2 = f"( ( {P} /\\ y e. RR* ) /\\ ( B < y /\\ {LB} ) )"
xrltinf = thm(
    "xrltinf", "lt__sInf__iff", CLD,
    "An extended real is less than the infimum of a set of extended reals "
    "iff it is less than some lower bound of the set.  Compare "
    "~ infxrgelb .",
    f"|- ( {P} -> ( B < {I} <-> {EL} ) )",
    [
        ("ic", "infxrcl", "", f"|- ( A C_ RR* -> {I} e. RR* )"),
        ("fa", "simpll", "", f"|- ( {G1} -> A C_ RR* )"),
        ("fs", "simpr", "", f"|- ( {G1} -> B < {I} )"),
        ("fc", "syl", "fa ic"),
        ("w1", "infxrgelb", "",
         f"|- ( ( A C_ RR* /\\ {I} e. RR* ) -> ( {I} <_ {I} <-> "
         f"A. x e. A {I} <_ x ) )"),
        ("w2", "syl2anc", "fa fc w1"),
        ("w3", "xrleid", "", f"|- ( {I} e. RR* -> {I} <_ {I} )"),
        ("w4", "syl", "fc w3"),
        ("w5", "mpbid", "w4 w2"),
        ("j", "jca", "fs w5"),
        ("h1", "breq2", "", f"|- ( y = {I} -> ( B < y <-> B < {I} ) )"),
        ("h2", "breq1", "", f"|- ( y = {I} -> ( y <_ x <-> {I} <_ x ) )"),
        ("h3", "ralbidv", "h2",
         f"|- ( y = {I} -> ( {LB} <-> A. x e. A {I} <_ x ) )"),
        ("h4", "anbi12d", "h1 h3"),
        ("v", "rspcev", "h4",
         f"|- ( ( {I} e. RR* /\\ ( B < {I} /\\ A. x e. A {I} <_ x ) ) -> "
         f"{EL} )"),
        ("fw0", "syl2anc", "fc j v"),
        ("fw", "ex", "fw0"),
        ("ra", "simplll", "", f"|- ( {R2} -> A C_ RR* )"),
        ("rb", "simpllr", "", f"|- ( {R2} -> B e. RR* )"),
        ("ry", "simplr", "", f"|- ( {R2} -> y e. RR* )"),
        ("yb", "simprl", "", f"|- ( {R2} -> B < y )"),
        ("al", "simprr", "", f"|- ( {R2} -> {LB} )"),
        ("rc", "syl", "ra ic"),
        ("u1", "infxrgelb", "",
         f"|- ( ( A C_ RR* /\\ y e. RR* ) -> ( y <_ {I} <-> {LB} ) )"),
        ("u2", "syl2anc", "ra ry u1"),
        ("u3", "mpbird", "al u2"),
        ("u4", "xrltletr", "",
         f"|- ( ( B e. RR* /\\ y e. RR* /\\ {I} e. RR* ) -> "
         f"( ( B < y /\\ y <_ {I} ) -> B < {I} ) )"),
        ("u5", "syl3anc", "rb ry rc u4"),
        ("u6", "mp2and", "yb u3 u5"),
        ("u7", "ex", "u6"),
        ("u8", "rexlimdva", "u7"),
        ("e", "impbid", "fw u8"),
    ],
    DV,
)

# sInf_le_iff_forall_lt.
RT = "A. y e. RR* ( B < y -> E. x e. A x < y )"
K1 = f"( {P} /\\ y e. RR* )"
K2 = f"( {K1} /\\ x e. A )"
infxrlelt = thm(
    "infxrlelt", "sInf__le__iff__forall__lt", CLD,
    "The infimum of a set of extended reals is less than or equal to an "
    "extended real iff every extended real above it is above an element "
    "of the set.  Compare ~ supxrgelt .",
    f"|- ( {P} -> ( {I} <_ B <-> {RT} ) )",
    [
        ("a", "simpl", "", f"|- ( {P} -> A C_ RR* )"),
        ("b", "simpr", "", f"|- ( {P} -> B e. RR* )"),
        ("ic", "infxrcl", "", f"|- ( A C_ RR* -> {I} e. RR* )"),
        ("i", "syl", "a ic"),
        ("t1", "xrlenlt", "",
         f"|- ( ( {I} e. RR* /\\ B e. RR* ) -> ( {I} <_ B <-> "
         f"-. B < {I} ) )"),
        ("t2", "syl2anc", "i b t1"),
        ("t3", "xrltinf", "", f"|- ( {P} -> ( B < {I} <-> {EL} ) )"),
        ("t4", "notbid", "t3"),
        ("t5", "bitrd", "t2 t4"),
        ("n1", "ralnex", "",
         f"|- ( A. y e. RR* -. ( B < y /\\ {LB} ) <-> -. {EL} )"),
        ("t6", "bitr4di", "t5 n1"),
        ("xa", "simpll", "", f"|- ( {K2} -> {P} )"),
        ("xs", "simpl", "", f"|- ( {P} -> A C_ RR* )"),
        ("xa2", "syl", "xa xs"),
        ("xx", "simpr", "", f"|- ( {K2} -> x e. A )"),
        ("xr", "sseldd", "xa2 xx"),
        ("xy", "simplr", "", f"|- ( {K2} -> y e. RR* )"),
        ("m1", "xrltnle", "",
         "|- ( ( x e. RR* /\\ y e. RR* ) -> ( x < y <-> -. y <_ x ) )"),
        ("m2", "syl2anc", "xr xy m1"),
        ("m3", "rexbidva", "m2",
         f"|- ( {K1} -> ( E. x e. A x < y <-> E. x e. A -. y <_ x ) )"),
        ("m4", "rexnal", "",
         f"|- ( E. x e. A -. y <_ x <-> -. {LB} )"),
        ("m5", "bitrdi", "m3 m4"),
        ("m6", "imbi2d", "m5",
         f"|- ( {K1} -> ( ( B < y -> E. x e. A x < y ) <-> "
         f"( B < y -> -. {LB} ) ) )"),
        ("m7", "imnan", "",
         f"|- ( ( B < y -> -. {LB} ) <-> -. ( B < y /\\ {LB} ) )"),
        ("m8", "bitrdi", "m6 m7"),
        ("m9", "ralbidva", "m8",
         f"|- ( {P} -> ( {RT} <-> "
         f"A. y e. RR* -. ( B < y /\\ {LB} ) ) )"),
        ("e", "bitr4d", "t6 m9"),
    ],
    DV,
)

# csInf_le_csSup.
BL = "E. x e. RR A. y e. A x <_ y"
BU = "E. x e. RR A. y e. A y <_ x"
H = f"( A C_ RR /\\ A =/= (/) /\\ ( {BL} /\\ {BU} ) )"
HZ = f"( {H} /\\ z e. A )"
IR = "inf ( A , RR , < )"
SR = "sup ( A , RR , < )"
infrlesupr = thm(
    "infrlesupr", "csInf__le__csSup", CCL,
    "The infimum of a nonempty bounded set of reals is less than or equal "
    "to its supremum.",
    f"|- ( {H} -> {IR} <_ {SR} )",
    [
        ("ar", "simpl1", "", f"|- ( {HZ} -> A C_ RR )"),
        ("an", "simpl2", "", f"|- ( {HZ} -> A =/= (/) )"),
        ("lb", "simpl3l", "", f"|- ( {HZ} -> {BL} )"),
        ("ub", "simpl3r", "", f"|- ( {HZ} -> {BU} )"),
        ("z", "simpr", "", f"|- ( {HZ} -> z e. A )"),
        ("h3", "3jca", "ar an lb"),
        ("i0", "infrecl", "",
         f"|- ( ( A C_ RR /\\ A =/= (/) /\\ {BL} ) -> {IR} e. RR )"),
        ("i", "syl", "h3 i0"),
        ("u3", "3jca", "ar an ub"),
        ("s0", "suprcl", "",
         f"|- ( ( A C_ RR /\\ A =/= (/) /\\ {BU} ) -> {SR} e. RR )"),
        ("s", "syl", "u3 s0"),
        ("zr", "sseldd", "ar z"),
        ("l0", "infrelb", "",
         f"|- ( ( A C_ RR /\\ {BL} /\\ z e. A ) -> {IR} <_ z )"),
        ("l1", "syl3anc", "ar lb z l0"),
        ("l2", "suprub", "",
         f"|- ( ( ( A C_ RR /\\ A =/= (/) /\\ {BU} ) /\\ z e. A ) -> "
         f"z <_ {SR} )"),
        ("l3", "syl2anc", "u3 z l2"),
        ("l4", "letrd", "i zr s l1 l3"),
        ("e", "ex", "l4"),
        ("f", "exlimdv", "e",
         f"|- ( {H} -> ( E. z z e. A -> {IR} <_ {SR} ) )"),
        ("g0", "simp2", "", f"|- ( {H} -> A =/= (/) )"),
        ("n", "n0", "", "|- ( A =/= (/) <-> E. z z e. A )"),
        ("g", "sylib", "g0 n"),
        ("r", "mpd", "g f"),
    ],
    ["$d x y z $.", "$d x y z A $."],
)


def insert(label, lean, sup):
    """Returns the supremum or infimum of ` ( { B } u. A ) ` in ` RR* `."""
    op = "sup" if sup else "inf"
    s = S if sup else I
    sb = f"{op} ( {{ B }} , RR* , < )"
    sab = f"{op} ( ( A u. {{ B }} ) , RR* , < )"
    sba = f"{op} ( ( {{ B }} u. A ) , RR* , < )"
    val = f"if ( B <_ {s} , {s} , B )" if sup else \
        f"if ( B <_ {s} , B , {s} )"
    q1 = f"( {P} /\\ B <_ {s} )"
    q2 = f"( {P} /\\ -. B <_ {s} )"
    cl = "supxrcl" if sup else "infxrcl"
    un = "supxrun" if sup else "infxrun"
    one = "supsn" if sup else "infsn"
    eq1 = "supeq1i" if sup else "infeq1i"
    steps = [
        ("a", "simpl", "", f"|- ( {P} -> A C_ RR* )"),
        ("b", "simpr", "", f"|- ( {P} -> B e. RR* )"),
        ("sc0", cl, "", f"|- ( A C_ RR* -> {s} e. RR* )"),
        ("sc", "syl", "a sc0"),
        ("sn", "snssd", "b", f"|- ( {P} -> {{ B }} C_ RR* )"),
        ("so0", "xrltso", ""),
        ("so", "a1i", "so0", f"|- ( {P} -> < Or RR* )"),
        ("ss0", one, "",
         f"|- ( ( < Or RR* /\\ B e. RR* ) -> {sb} = B )"),
        ("ss", "syl2anc", "so b ss0"),
        ("uc0", "uncom", "", "|- ( A u. { B } ) = ( { B } u. A )"),
        ("uc", eq1, "uc0", f"|- {sab} = {sba}"),
        # Case B <_ s.
        ("c1", "adantr", "ss", f"|- ( {q1} -> {sb} = B )"),
        ("c2", "simpr", "", f"|- ( {q1} -> B <_ {s} )"),
        ("ca", "adantr", "a", f"|- ( {q1} -> A C_ RR* )"),
        ("cs", "adantr", "sn", f"|- ( {q1} -> {{ B }} C_ RR* )"),
        ("cv", "iftrue", "", f"|- ( B <_ {s} -> {val} = "
         f"{s if sup else 'B'} )"),
        ("c6", "syl", "c2 cv"),
    ]
    if sup:
        steps += [
            ("c3", "eqbrtrd", "c1 c2"),
            ("c4", un, "",
             f"|- ( ( {{ B }} C_ RR* /\\ A C_ RR* /\\ {sb} <_ {s} ) -> "
             f"{sba} = {s} )"),
            ("c5", "syl3anc", "cs ca c3 c4"),
            ("c7", "eqtr4d", "c5 c6"),
        ]
    else:
        steps += [
            ("c3", "eqbrtrd", "c1 c2"),
            ("c4", un, "",
             f"|- ( ( {{ B }} C_ RR* /\\ A C_ RR* /\\ {sb} <_ {s} ) -> "
             f"{sba} = {sb} )"),
            ("c5", "syl3anc", "cs ca c3 c4"),
            ("c8", "eqtrd", "c5 c1"),
            ("c7", "eqtr4d", "c8 c6"),
        ]
    steps += [
        # Case -. B <_ s.
        ("d1", "simpr", "", f"|- ( {q2} -> -. B <_ {s} )"),
        ("da", "adantr", "a", f"|- ( {q2} -> A C_ RR* )"),
        ("db", "adantr", "b", f"|- ( {q2} -> B e. RR* )"),
        ("dc", "adantr", "sc", f"|- ( {q2} -> {s} e. RR* )"),
        ("ds", "adantr", "sn", f"|- ( {q2} -> {{ B }} C_ RR* )"),
        ("d0", "adantr", "ss", f"|- ( {q2} -> {sb} = B )"),
        ("d2", "xrltnle", "",
         f"|- ( ( {s} e. RR* /\\ B e. RR* ) -> ( {s} < B <-> "
         f"-. B <_ {s} ) )"),
        ("d3", "syl2anc", "dc db d2"),
        ("d4", "mpbird", "d1 d3"),
        ("d5", "xrltle", "",
         f"|- ( ( {s} e. RR* /\\ B e. RR* ) -> ( {s} < B -> {s} <_ B ) )"),
        ("d6", "syl2anc", "dc db d5"),
        ("d7", "mpd", "d4 d6"),
        ("dv", "iffalse", "", f"|- ( -. B <_ {s} -> {val} = "
         f"{'B' if sup else s} )"),
        ("d12", "syl", "d1 dv"),
    ]
    if sup:
        steps += [
            ("d8", "breqtrrd", "d7 d0"),
            ("d9", un, "",
             f"|- ( ( A C_ RR* /\\ {{ B }} C_ RR* /\\ {s} <_ {sb} ) -> "
             f"{sab} = {sb} )"),
            ("d10", "syl3anc", "da ds d8 d9"),
            ("d11", "eqtrd", "d10 d0"),
            ("d13", "eqtr3id", "uc d11"),
            ("d14", "eqtr4d", "d13 d12"),
        ]
    else:
        steps += [
            ("d8", "breqtrrd", "d7 d0"),
            ("d9", un, "",
             f"|- ( ( A C_ RR* /\\ {{ B }} C_ RR* /\\ {s} <_ {sb} ) -> "
             f"{sab} = {s} )"),
            ("d10", "syl3anc", "da ds d8 d9"),
            ("d13", "eqtr3id", "uc d10"),
            ("d14", "eqtr4d", "d13 d12"),
        ]
    steps += [("e", "pm2.61dan", "c7 d14")]
    word = "supremum" if sup else "infimum"
    big = "larger" if sup else "smaller"
    return thm(
        label, lean, CLB,
        f"The {word} of a set of extended reals with an extended real "
        f"added is the {big} of that extended real and the {word} of the "
        f"set.  Compare ~ {un} .",
        f"|- ( {P} -> {sba} = {val} )",
        steps,
    )


supxrinsert = insert("supxrinsert", "sSup__insert", True)
infxrinsert = insert("infxrinsert", "sInf__insert", False)

# csSup_union, in the form of supxrun.
HA = "( A C_ RR /\\ A =/= (/) /\\ E. x e. RR A. y e. A y <_ x )"
HB = "( B C_ RR /\\ B =/= (/) /\\ E. x e. RR A. y e. B y <_ x )"
HU = "( ( A u. B ) C_ RR /\\ ( A u. B ) =/= (/) /\\ " \
    "E. x e. RR A. y e. ( A u. B ) y <_ x )"
SA = "sup ( A , RR , < )"
SB = "sup ( B , RR , < )"
SU = "sup ( ( A u. B ) , RR , < )"
XA = "sup ( A , RR* , < )"
XB = "sup ( B , RR* , < )"
XU = "sup ( ( A u. B ) , RR* , < )"
Q = f"( {HA} /\\ {HB} /\\ {SA} <_ {SB} )"
QA = f"( {Q} /\\ z e. A )"
QB = f"( {Q} /\\ z e. B )"
suprun = thm(
    "suprun", "csSup__union", CCL,
    "The supremum of the union of two nonempty bounded sets of reals is "
    "the larger of their suprema.  Compare ~ supxrun .",
    f"|- ( {Q} -> {SU} = {SB} )",
    [
        ("ha", "simp1", "", f"|- ( {Q} -> {HA} )"),
        ("hb", "simp2", "", f"|- ( {Q} -> {HB} )"),
        ("le", "simp3", "", f"|- ( {Q} -> {SA} <_ {SB} )"),
        ("ar", "simp1d", "ha"),
        ("an", "simp2d", "ha"),
        ("br", "simp1d", "hb"),
        ("sc0", "suprcl", "", f"|- ( {HB} -> {SB} e. RR )"),
        ("sb", "syl", "hb sc0"),
        ("u", "unssd", "ar br"),
        ("s1", "ssun1", "", "|- A C_ ( A u. B )"),
        ("s2", "a1i", "s1", f"|- ( {Q} -> A C_ ( A u. B ) )"),
        ("n0", "ssn0", "",
         "|- ( ( A C_ ( A u. B ) /\\ A =/= (/) ) -> ( A u. B ) =/= (/) )"),
        ("n", "syl2anc", "s2 an n0"),
        # Every element of A is at most the supremum of B.
        ("pa", "simpl1", "", f"|- ( {QA} -> {HA} )"),
        ("pb", "simpl2", "", f"|- ( {QA} -> {HB} )"),
        ("pl", "simpl3", "", f"|- ( {QA} -> {SA} <_ {SB} )"),
        ("py", "simpr", "", f"|- ( {QA} -> z e. A )"),
        ("par", "simp1d", "pa"),
        ("pyr", "sseldd", "par py"),
        ("pac0", "suprcl", "", f"|- ( {HA} -> {SA} e. RR )"),
        ("pac", "syl", "pa pac0"),
        ("pbc", "syl", "pb sc0"),
        ("pu0", "suprub", "",
         f"|- ( ( {HA} /\\ z e. A ) -> z <_ {SA} )"),
        ("pu", "syl2anc", "pa py pu0"),
        ("pt", "letrd", "pyr pac pbc pu pl"),
        ("ra", "ralrimiva", "pt", f"|- ( {Q} -> A. z e. A z <_ {SB} )"),
        ("qb", "simpl2", "", f"|- ( {QB} -> {HB} )"),
        ("qy", "simpr", "", f"|- ( {QB} -> z e. B )"),
        ("qu0", "suprub", "",
         f"|- ( ( {HB} /\\ z e. B ) -> z <_ {SB} )"),
        ("qu", "syl2anc", "qb qy qu0"),
        ("rb", "ralrimiva", "qu", f"|- ( {Q} -> A. z e. B z <_ {SB} )"),
        ("rr", "jca", "ra rb"),
        ("ru", "ralunb", "",
         f"|- ( A. z e. ( A u. B ) z <_ {SB} <-> "
         f"( A. z e. A z <_ {SB} /\\ A. z e. B z <_ {SB} ) )"),
        ("rv0", "sylibr", "rr ru"),
        ("cv1", "breq1", "", f"|- ( z = y -> ( z <_ {SB} <-> y <_ {SB} ) )"),
        ("cv2", "cbvralvw", "cv1",
         f"|- ( A. z e. ( A u. B ) z <_ {SB} <-> "
         f"A. y e. ( A u. B ) y <_ {SB} )"),
        ("rv", "sylib", "rv0 cv2"),
        ("h1", "breq2", "", f"|- ( x = {SB} -> ( y <_ x <-> y <_ {SB} ) )"),
        ("h2", "ralbidv", "h1",
         f"|- ( x = {SB} -> ( A. y e. ( A u. B ) y <_ x <-> "
         f"A. y e. ( A u. B ) y <_ {SB} ) )"),
        ("h3", "rspcev", "h2",
         f"|- ( ( {SB} e. RR /\\ A. y e. ( A u. B ) y <_ {SB} ) -> "
         "E. x e. RR A. y e. ( A u. B ) y <_ x )"),
        ("bu", "syl2anc", "sb rv h3"),
        ("hu", "3jca", "u n bu"),
        # Pass to the extended reals.
        ("ea0", "supxrre", "", f"|- ( {HA} -> {XA} = {SA} )"),
        ("ea", "syl", "ha ea0"),
        ("eb0", "supxrre", "", f"|- ( {HB} -> {XB} = {SB} )"),
        ("eb", "syl", "hb eb0"),
        ("eu0", "supxrre", "", f"|- ( {HU} -> {XU} = {SU} )"),
        ("eu", "syl", "hu eu0"),
        ("rx0", "ressxr", ""),
        ("rx", "a1i", "rx0", f"|- ( {Q} -> RR C_ RR* )"),
        ("ax", "sstrd", "ar rx"),
        ("bx", "sstrd", "br rx"),
        ("x1", "breq12d", "ea eb",
         f"|- ( {Q} -> ( {XA} <_ {XB} <-> {SA} <_ {SB} ) )"),
        ("x2", "mpbird", "le x1"),
        ("x3", "supxrun", "",
         f"|- ( ( A C_ RR* /\\ B C_ RR* /\\ {XA} <_ {XB} ) -> "
         f"{XU} = {XB} )"),
        ("x4", "syl3anc", "ax bx x2 x3"),
        ("x5", "eqtr3d", "eu x4"),
        ("x6", "eqtrd", "x5 eb"),
    ],
    ["$d x y z $.", "$d x y z A $.", "$d x y z B $."],
)

ALL = [supxrlt, xrltinf, infxrlelt, infrlesupr, supxrinsert, infxrinsert,
       suprun]
