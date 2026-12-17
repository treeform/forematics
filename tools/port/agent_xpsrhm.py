"""Binary products of rings: projections and pairings are ring
homomorphisms, products of commutative rings, units of a product, and
products of nonzero rings are not domains, from Mathlib's Algebra.Ring.Prod
and Algebra.Group.Prod."""
AUTHOR = "opus"
RPROD = "Mathlib.Algebra.Ring.Prod"
GPROD = "Mathlib.Algebra.Group.Prod"
HT = ("t", "|- T = ( R Xs. S )")
HX = ("x", "|- X = ( Base ` R )")
HY = ("y", "|- Y = ( Base ` S )")
MR, MS, MT = "( .r ` R )", "( .r ` S )", "( .r ` T )"
OR, OS, OT = "( 1r ` R )", "( 1r ` S )", "( 1r ` T )"
ZR, ZS, ZT = "( 0g ` R )", "( 0g ` S )", "( 0g ` T )"
BT = "( Base ` T )"
BR, BS = "( Base ` R )", "( Base ` S )"
XY = "( X X. Y )"
CR = "( R e. Ring /\\ S e. Ring )"


def dvs(bound, names):
    """Returns distinct variable lines for bound variables."""
    lines = [f"$d {' '.join(bound)} {v} $." for v in names]
    if len(bound) > 1:
        lines.append(f"$d {' '.join(bound)} $.")
    return lines


def eqid(name, cls):
    """Returns a step proving that a class equals itself."""
    return (name, "eqid", "", f"|- {cls} = {cls}")


def ops():
    """Returns steps naming the three multiplications."""
    return [eqid("mpe", MR), eqid("npe", MS), eqid("ppe", MT)]


def xmul(name, ctx, a, b, c, d, steps, rr, sr, ac, bd):
    """Returns an xpsmul step for <. a , b >. .x. <. c , d >."""
    return (name, "xpsmul", f"t x y {rr} {sr} {steps} {ac} {bd} "
            "mpe npe ppe",
            f"|- ( {ctx} -> ( <. {a} , {b} >. {MT} <. {c} , {d} >. ) = "
            f"<. ( {a} {MR} {c} ) , ( {b} {MS} {d} ) >. )")


def rcl(name, g, u, v, us, vs, gr, bx="X", by="Y"):
    """Returns steps proving ( u .x. v ) e. base in the ring factor g."""
    base, op, hb, hp = (bx, MR, "x", "mpe") if g == "R" else \
        (by, MS, "y", "npe")
    return [
        (name + "0", "ringcl", f"{hb} {hp}", f"|- ( ( {g} e. Ring /\\ {u} e. "
         f"{base} /\\ {v} e. {base} ) -> ( {u} {op} {v} ) e. {base} )"),
        (name, "syl3anc", f"{gr} {us} {vs} {name}0"),
    ]


def pairmul(p, ctx, u, v, us, vs, rr, sr, bx="X", by="Y"):
    """Returns steps ending in {p}e: ( u .x. v ) = <. ( u1 .x. v1 ) ,
    ( u2 .x. v2 ) >. for elements of ( X X. Y ), and {p}a, {p}b, the
    closures of the two components."""
    xy = f"( {bx} X. {by} )"
    u1, u2 = f"( 1st ` {u} )", f"( 2nd ` {u} )"
    v1, v2 = f"( 1st ` {v} )", f"( 2nd ` {v} )"
    return [
        (p + "u10", "xp1st", "", f"|- ( {u} e. {xy} -> {u1} e. {bx} )"),
        (p + "u1", "syl", f"{us} {p}u10"),
        (p + "u20", "xp2nd", "", f"|- ( {u} e. {xy} -> {u2} e. {by} )"),
        (p + "u2", "syl", f"{us} {p}u20"),
        (p + "v10", "xp1st", "", f"|- ( {v} e. {xy} -> {v1} e. {bx} )"),
        (p + "v1", "syl", f"{vs} {p}v10"),
        (p + "v20", "xp2nd", "", f"|- ( {v} e. {xy} -> {v2} e. {by} )"),
        (p + "v2", "syl", f"{vs} {p}v20"),
        (p + "us0", "1st2nd2", "", f"|- ( {u} e. {xy} -> {u} = "
         f"<. {u1} , {u2} >. )"),
        (p + "us", "syl", f"{us} {p}us0"),
        (p + "vs0", "1st2nd2", "", f"|- ( {v} e. {xy} -> {v} = "
         f"<. {v1} , {v2} >. )"),
        (p + "vs", "syl", f"{vs} {p}vs0"),
        (p + "o", "oveq12d", f"{p}us {p}vs", f"|- ( {ctx} -> ( {u} {MT} "
         f"{v} ) = ( <. {u1} , {u2} >. {MT} <. {v1} , {v2} >. ) )"),
        *rcl(p + "a", "R", u1, v1, p + "u1", p + "v1", rr, bx, by),
        *rcl(p + "b", "S", u2, v2, p + "u2", p + "v2", sr, bx, by),
        xmul(p + "x", ctx, u1, u2, v1, v2,
             f"{p}u1 {p}u2 {p}v1 {p}v2", rr, sr, p + "a", p + "b"),
        (p + "e", "eqtrd", f"{p}o {p}x"),
    ]


def onet(name, ctx, rr, sr):
    """Returns a step computing the unity of T in context ctx."""
    return (name, "xpsring1d", f"t {rr} {sr}",
            f"|- ( {ctx} -> {OT} = <. {OR} , {OS} >. )")


def projrhm(label, proj, res, base, op, g, letter, lean_text):
    """Returns the theorem that a projection is a ring homomorphism."""
    f1 = f"( {proj} |` {XY} )"
    d = f"( {CR} /\\ ( x e. {BT} /\\ y e. {BT} ) )"
    x1, y1 = f"( {proj} ` x )", f"( {proj} ` y )"
    a = f"( ( 1st ` x ) {MR} ( 1st ` y ) )"
    b = f"( ( 2nd ` x ) {MS} ( 2nd ` y ) )"
    comp = a if proj == "1st" else b
    one = OR if proj == "1st" else OS
    mg = MR if proj == "1st" else MS
    first = proj == "1st"
    return dict(
        label=label, lean=None, module=RPROD,
        text=f"The projection of a binary product of rings onto its "
        f"{letter} factor is a ring homomorphism.  This ports the "
        f"construction \"{lean_text}\" in Lean's Mathlib ({RPROD}).  "
        f"Compare ~ {'xpsfstghm' if first else 'xpssndghm'} .",
        hyps=[HT, HX, HY],
        concl=f"|- ( {CR} -> {f1} e. ( T RingHom {g} ) )",
        dvlines=dvs(("x", "y"), ("R", "S", "T", "X", "Y")),
        steps=ops() + [
            ("rr", "simpl", "", f"|- ( {CR} -> R e. Ring )"),
            ("sr", "simpr", "", f"|- ( {CR} -> S e. Ring )"),
            ("tr", "xpsringd", "t rr sr", f"|- ( {CR} -> T e. Ring )"),
            ("bs", "xpsbas", "t x y rr sr", f"|- ( {CR} -> {XY} = {BT} )"),
            eqid("e1r", OR), eqid("e1s", OS),
            ("o1r0", "ringidcl", "x e1r", f"|- ( R e. Ring -> {OR} e. X )"),
            ("o1r", "syl", "rr o1r0"),
            ("o1s0", "ringidcl", "y e1s", f"|- ( S e. Ring -> {OS} e. Y )"),
            ("o1s", "syl", "sr o1s0"),
            onet("ot", CR, "rr", "sr"),
            ("of", "fveq2d", "ot", f"|- ( {CR} -> ( {f1} ` {OT} ) = "
             f"( {f1} ` <. {OR} , {OS} >. ) )"),
            ("oxy", "opelxpd", "o1r o1s",
             f"|- ( {CR} -> <. {OR} , {OS} >. e. {XY} )"),
            ("or0", "fvres", "", f"|- ( <. {OR} , {OS} >. e. {XY} -> "
             f"( {f1} ` <. {OR} , {OS} >. ) = "
             f"( {proj} ` <. {OR} , {OS} >. ) )"),
            ("or", "syl", "oxy or0"),
            ("op0", op, "", f"|- ( ( {OR} e. X /\\ {OS} e. Y ) -> "
             f"( {proj} ` <. {OR} , {OS} >. ) = {one} )"),
            ("op", "syl2anc", "o1r o1s op0"),
            ("ho1", "eqtrd", "of or"),
            ("ho", "eqtrd", "ho1 op"),
            ("bsd", "adantr", "bs", f"|- ( {d} -> {XY} = {BT} )"),
            ("xd", "simprl", "", f"|- ( {d} -> x e. {BT} )"),
            ("yd", "simprr", "", f"|- ( {d} -> y e. {BT} )"),
            ("ux", "eleqtrrd", "xd bsd"),
            ("vy", "eleqtrrd", "yd bsd"),
            ("rrd", "adantr", "rr", f"|- ( {d} -> R e. Ring )"),
            ("srd", "adantr", "sr", f"|- ( {d} -> S e. Ring )"),
            *pairmul("p", d, "x", "y", "ux", "vy", "rrd", "srd"),
            ("opx", "opelxpd", "pa pb", f"|- ( {d} -> <. {a} , {b} >. e. "
             f"{XY} )"),
            ("si", "eqeltrd", "pe opx"),
            ("fs0", "fvres", "", f"|- ( ( x {MT} y ) e. {XY} -> "
             f"( {f1} ` ( x {MT} y ) ) = ( {proj} ` ( x {MT} y ) ) )"),
            ("fs", "syl", "si fs0"),
            ("fq", "fveq2d", "pe", f"|- ( {d} -> ( {proj} ` ( x {MT} y ) ) "
             f"= ( {proj} ` <. {a} , {b} >. ) )"),
            ("o10", op, "", f"|- ( ( {a} e. X /\\ {b} e. Y ) -> "
             f"( {proj} ` <. {a} , {b} >. ) = {comp} )"),
            ("o1", "syl2anc", "pa pb o10"),
            ("l1", "eqtrd", "fs fq"),
            ("lhs", "eqtrd", "l1 o1"),
            ("fx0", "fvres", "", f"|- ( x e. {XY} -> ( {f1} ` x ) = {x1} )"),
            ("fx", "syl", "ux fx0"),
            ("fy0", "fvres", "", f"|- ( y e. {XY} -> ( {f1} ` y ) = {y1} )"),
            ("fy", "syl", "vy fy0"),
            ("rhs", "oveq12d", "fx fy", f"|- ( {d} -> ( ( {f1} ` x ) "
             f"{mg} ( {f1} ` y ) ) = {comp} )"),
            ("l", "eqtr4d", "lhs rhs"),
            ("rg", "ringgrp", "", "|- ( R e. Ring -> R e. Grp )"),
            ("rgg", "syl", "rr rg"),
            ("sg", "ringgrp", "", "|- ( S e. Ring -> S e. Grp )"),
            ("sgg", "syl", "sr sg"),
            ("gh0", "xpsfstghm" if first else "xpssndghm", "t x y",
             f"|- ( ( R e. Grp /\\ S e. Grp ) -> {f1} e. ( T GrpHom {g} ) )"),
            ("gh", "syl2anc", "rgg sgg gh0"),
            eqid("bte", BT), eqid("ote", OT),
            ("qed", "isrhm2d",
             f"bte ote {'e1r' if first else 'e1s'} ppe "
             f"{'mpe' if first else 'npe'} tr {'rr' if first else 'sr'} "
             "ho l gh"),
        ],
    )


xpsfstrhm = projrhm("xpsfstrhm", "1st", "f1stres", "X", "op1stg", "R",
                    "first", "RingHom.fst")
xpssndrhm = projrhm("xpssndrhm", "2nd", "f2ndres", "Y", "op2ndg", "S",
                    "second", "RingHom.snd")

CP = "( F e. ( U RingHom R ) /\\ G e. ( U RingHom S ) )"
MU = "( .r ` U )"
OU = "( 1r ` U )"
HP = "( x e. B |-> <. ( F ` x ) , ( G ` x ) >. )"
DP = f"( {CP} /\\ ( u e. B /\\ v e. B ) )"
UV = f"( u {MU} v )"


def pfv(name, ctx, w, ws):
    """Returns steps evaluating the paired map at w in context ctx."""
    return [
        (name + "q", "simpr", "", f"|- ( ( {ctx} /\\ x = {w} ) -> x = {w} )"),
        (name + "f", "fveq2d", name + "q", f"|- ( ( {ctx} /\\ x = {w} ) -> "
         f"( F ` x ) = ( F ` {w} ) )"),
        (name + "g", "fveq2d", name + "q", f"|- ( ( {ctx} /\\ x = {w} ) -> "
         f"( G ` x ) = ( G ` {w} ) )"),
        (name + "p", "opeq12d", f"{name}f {name}g"),
        (name + "e", "opex", "", f"|- <. ( F ` {w} ) , ( G ` {w} ) >. e. _V"),
        (name + "v", "a1i", name + "e", f"|- ( {ctx} -> <. ( F ` {w} ) , "
         f"( G ` {w} ) >. e. _V )"),
        (name + "h", "eqidd", "", f"|- ( {ctx} -> {HP} = {HP} )"),
        (name, "fvmptd", f"{name}h {name}p {ws} {name}v",
         f"|- ( {ctx} -> ( {HP} ` {w} ) = <. ( F ` {w} ) , ( G ` {w} ) >. )"),
    ]


FU, FV, GU, GV = "( F ` u )", "( F ` v )", "( G ` u )", "( G ` v )"
xpsprdrhm = dict(
    label="xpsprdrhm", lean=None, module=RPROD,
    text="Two ring homomorphisms with a common domain combine into a ring "
    "homomorphism into the binary product, mapping ` x ` to the pair of its "
    "images.  This ports the construction \"RingHom.prod\" in Lean's "
    f"Mathlib ({RPROD}).  Compare ~ xpsprdghm .",
    hyps=[HT, HX, HY, ("b", "|- B = ( Base ` U )")],
    concl=f"|- ( {CP} -> {HP} e. ( U RingHom T ) )",
    dvlines=dvs(("u", "v", "x"), ("B", "F", "G", "R", "S", "T", "U", "X",
                                  "Y")),
    steps=ops() + [
        eqid("mue", MU), eqid("oue", OU), eqid("ote", OT),
        eqid("e1r", OR), eqid("e1s", OS),
        ("fh", "simpl", "", f"|- ( {CP} -> F e. ( U RingHom R ) )"),
        ("gh", "simpr", "", f"|- ( {CP} -> G e. ( U RingHom S ) )"),
        ("rr0", "rhmrcl2", "", "|- ( F e. ( U RingHom R ) -> R e. Ring )"),
        ("rr", "syl", "fh rr0"),
        ("sr0", "rhmrcl2", "", "|- ( G e. ( U RingHom S ) -> S e. Ring )"),
        ("sr", "syl", "gh sr0"),
        ("ur0", "rhmrcl1", "", "|- ( F e. ( U RingHom R ) -> U e. Ring )"),
        ("ur", "syl", "fh ur0"),
        ("tr", "xpsringd", "t rr sr", f"|- ( {CP} -> T e. Ring )"),
        ("uo0", "ringidcl", "b oue", f"|- ( U e. Ring -> {OU} e. B )"),
        ("uo", "syl", "ur uo0"),
        *pfv("h1", CP, OU, "uo"),
        ("f10", "rhm1", "oue e1r",
         f"|- ( F e. ( U RingHom R ) -> ( F ` {OU} ) = {OR} )"),
        ("f1", "syl", "fh f10"),
        ("g10", "rhm1", "oue e1s",
         f"|- ( G e. ( U RingHom S ) -> ( G ` {OU} ) = {OS} )"),
        ("g1", "syl", "gh g10"),
        ("o1", "opeq12d", "f1 g1"),
        ("o2", "eqtrd", "h1 o1"),
        onet("ot", CP, "rr", "sr"),
        ("ho", "eqtr4d", "o2 ot"),
        ("ud", "simprl", "", f"|- ( {DP} -> u e. B )"),
        ("vd", "simprr", "", f"|- ( {DP} -> v e. B )"),
        ("urd", "adantr", "ur", f"|- ( {DP} -> U e. Ring )"),
        ("uvc0", "ringcl", "b mue", f"|- ( ( U e. Ring /\\ u e. B /\\ "
         f"v e. B ) -> {UV} e. B )"),
        ("uvc", "syl3anc", "urd ud vd uvc0"),
        *pfv("hu", DP, "u", "ud"),
        *pfv("hv", DP, "v", "vd"),
        *pfv("huv", DP, UV, "uvc"),
        ("fhd", "adantr", "fh", f"|- ( {DP} -> F e. ( U RingHom R ) )"),
        ("ghd", "adantr", "gh", f"|- ( {DP} -> G e. ( U RingHom S ) )"),
        ("fl0", "rhmmul", "b mue mpe", f"|- ( ( F e. ( U RingHom R ) /\\ "
         f"u e. B /\\ v e. B ) -> ( F ` {UV} ) = ( {FU} {MR} {FV} ) )"),
        ("fl", "syl3anc", "fhd ud vd fl0"),
        ("gl0", "rhmmul", "b mue npe", f"|- ( ( G e. ( U RingHom S ) /\\ "
         f"u e. B /\\ v e. B ) -> ( G ` {UV} ) = ( {GU} {MS} {GV} ) )"),
        ("gl", "syl3anc", "ghd ud vd gl0"),
        ("lo", "opeq12d", "fl gl"),
        ("lhs", "eqtrd", "huv lo"),
        ("ff0", "rhmf", "b x", "|- ( F e. ( U RingHom R ) -> F : B --> X )"),
        ("gf0", "rhmf", "b y", "|- ( G e. ( U RingHom S ) -> G : B --> Y )"),
        ("ffd", "syl", "fhd ff0"),
        ("gfd", "syl", "ghd gf0"),
        ("fu", "ffvelcdmd", "ffd ud"),
        ("fv", "ffvelcdmd", "ffd vd"),
        ("gu", "ffvelcdmd", "gfd ud"),
        ("gv", "ffvelcdmd", "gfd vd"),
        ("rrd", "adantr", "rr", f"|- ( {DP} -> R e. Ring )"),
        ("srd", "adantr", "sr", f"|- ( {DP} -> S e. Ring )"),
        *rcl("fc", "R", FU, FV, "fu", "fv", "rrd"),
        *rcl("gc", "S", GU, GV, "gu", "gv", "srd"),
        xmul("xa", DP, FU, GU, FV, GV, "fu gu fv gv", "rrd", "srd", "fc",
             "gc"),
        ("ro", "oveq12d", "hu hv", f"|- ( {DP} -> ( ( {HP} ` u ) {MT} "
         f"( {HP} ` v ) ) = ( <. {FU} , {GU} >. {MT} <. {FV} , {GV} >. ) )"),
        ("rhs", "eqtrd", "ro xa"),
        ("l", "eqtr4d", "lhs rhs"),
        ("fg", "rhmghm", "", "|- ( F e. ( U RingHom R ) -> "
         "F e. ( U GrpHom R ) )"),
        ("gg", "rhmghm", "", "|- ( G e. ( U RingHom S ) -> "
         "G e. ( U GrpHom S ) )"),
        ("pg0", "xpsprdghm", "t x y b",
         "|- ( ( F e. ( U GrpHom R ) /\\ G e. ( U GrpHom S ) ) -> "
         f"{HP} e. ( U GrpHom T ) )"),
        ("pg", "syl2an", "fg gg pg0"),
        ("qed", "isrhm2d", "b oue ote mue ppe ur tr ho l pg"),
    ],
)

CC = "( R e. CRing /\\ S e. CRing )"
XB = f"( {BR} X. {BS} )"
D2 = f"( {CC} /\\ ( x e. {BT} /\\ y e. {BT} ) )"


def ccom(name, g, u, v, us, vs, gc):
    """Returns steps proving ( u .x. v ) = ( v .x. u ) in the factor g."""
    base, op, hb, hp = (BR, MR, "x", "mpe") if g == "R" else \
        (BS, MS, "y", "npe")
    return [
        (name + "0", "crngcom", f"{hb} {hp}", f"|- ( ( {g} e. CRing /\\ {u} "
         f"e. {base} /\\ {v} e. {base} ) -> ( {u} {op} {v} ) = "
         f"( {v} {op} {u} ) )"),
        (name, "syl3anc", f"{gc} {us} {vs} {name}0"),
    ]


xpscrng = dict(
    label="xpscrng", lean="Prod.instCommRing", module=RPROD,
    text="The binary product of commutative rings is a commutative ring.  "
    "Compare ~ xpsringd and ~ xpscmn .",
    hyps=[HT],
    concl=f"|- ( {CC} -> T e. CRing )",
    dvlines=dvs(("x", "y"), ("R", "S", "T")),
    steps=ops() + [
        eqid("x", BR), eqid("y", BS), eqid("bte", BT),
        ("rc", "simpl", "", f"|- ( {CC} -> R e. CRing )"),
        ("sc", "simpr", "", f"|- ( {CC} -> S e. CRing )"),
        ("rr", "crngringd", "rc", f"|- ( {CC} -> R e. Ring )"),
        ("sr", "crngringd", "sc", f"|- ( {CC} -> S e. Ring )"),
        ("tr", "xpsringd", "t rr sr", f"|- ( {CC} -> T e. Ring )"),
        ("bs", "xpsbas", "t x y rr sr", f"|- ( {CC} -> {XB} = {BT} )"),
        ("bsd", "adantr", "bs", f"|- ( {D2} -> {XB} = {BT} )"),
        ("xd", "simprl", "", f"|- ( {D2} -> x e. {BT} )"),
        ("yd", "simprr", "", f"|- ( {D2} -> y e. {BT} )"),
        ("us", "eleqtrrd", "xd bsd"),
        ("vs", "eleqtrrd", "yd bsd"),
        ("rcd", "adantr", "rc", f"|- ( {D2} -> R e. CRing )"),
        ("scd", "adantr", "sc", f"|- ( {D2} -> S e. CRing )"),
        ("rrd", "adantr", "rr", f"|- ( {D2} -> R e. Ring )"),
        ("srd", "adantr", "sr", f"|- ( {D2} -> S e. Ring )"),
        *pairmul("p", D2, "x", "y", "us", "vs", "rrd", "srd", BR, BS),
        *pairmul("q", D2, "y", "x", "vs", "us", "rrd", "srd", BR, BS),
        *ccom("k1", "R", "( 1st ` x )", "( 1st ` y )", "pu1", "pv1", "rcd"),
        *ccom("k2", "S", "( 2nd ` x )", "( 2nd ` y )", "pu2", "pv2", "scd"),
        ("op", "opeq12d", "k1 k2"),
        ("e1", "eqtrd", "pe op"),
        ("cm", "eqtr4d", "e1 qe"),
        ("al", "ralrimivva", "cm", f"|- ( {CC} -> A. x e. {BT} A. y e. {BT} "
         f"( x {MT} y ) = ( y {MT} x ) )"),
        ("ic", "iscrng2", "bte ppe", f"|- ( T e. CRing <-> ( T e. Ring /\\ "
         f"A. x e. {BT} A. y e. {BT} ( x {MT} y ) = ( y {MT} x ) ) )"),
        ("qed", "sylanbrc", "tr al ic"),
    ],
)

UR, US, UT = "( Unit ` R )", "( Unit ` S )", "( Unit ` T )"
IR, IS = "( invr ` R )", "( invr ` S )"
AB = "<. A , B >."
IA, IB = f"( {IR} ` A )", f"( {IS} ` B )"
PI = f"<. {IA} , {IB} >."
C = f"( ph /\\ ( A e. {UR} /\\ B e. {US} ) )"
OP = "( oppR ` T )"


def projfv(p, proj, val):
    """Returns steps ending in {p}: ph -> ( ( proj |` XY ) ` AB ) = val."""
    f1 = f"( {proj} |` {XY} )"
    opg = "op1stg" if proj == "1st" else "op2ndg"
    return [
        (p + "r0", "fvres", "", f"|- ( {AB} e. {XY} -> ( {f1} ` {AB} ) = "
         f"( {proj} ` {AB} ) )"),
        (p + "r", "syl", f"abx {p}r0"),
        (p + "o0", opg, "", f"|- ( ( A e. X /\\ B e. Y ) -> "
         f"( {proj} ` {AB} ) = {val} )"),
        (p + "o", "syl2anc", f"a b {p}o0"),
        (p, "eqtrd", f"{p}r {p}o"),
    ]


xpsunit = dict(
    label="xpsunit", lean="Prod.isUnit__iff", module=GPROD,
    text="An element of a binary product of rings is a unit exactly when "
    "both of its components are units.  Compare ~ xpsring1d .",
    hyps=[HT, HX, HY, ("r", "|- ( ph -> R e. Ring )"),
          ("s", "|- ( ph -> S e. Ring )"), ("a", "|- ( ph -> A e. X )"),
          ("b", "|- ( ph -> B e. Y )")],
    concl=f"|- ( ph -> ( {AB} e. {UT} <-> ( A e. {UR} /\\ B e. {US} ) ) )",
    steps=ops() + [
        ("abx", "opelxpd", "a b", f"|- ( ph -> {AB} e. {XY} )"),
        ("p10", "xpsfstrhm", "t x y",
         f"|- ( {CR} -> ( 1st |` {XY} ) e. ( T RingHom R ) )"),
        ("p1", "syl2anc", "r s p10"),
        ("p20", "xpssndrhm", "t x y",
         f"|- ( {CR} -> ( 2nd |` {XY} ) e. ( T RingHom S ) )"),
        ("p2", "syl2anc", "r s p20"),
        ("e10", "elrhmunit", "",
         f"|- ( ( ( 1st |` {XY} ) e. ( T RingHom R ) /\\ {AB} e. {UT} ) -> "
         f"( ( 1st |` {XY} ) ` {AB} ) e. {UR} )"),
        ("e1", "sylan", "p1 e10"),
        ("e20", "elrhmunit", "",
         f"|- ( ( ( 2nd |` {XY} ) e. ( T RingHom S ) /\\ {AB} e. {UT} ) -> "
         f"( ( 2nd |` {XY} ) ` {AB} ) e. {US} )"),
        ("e2", "sylan", "p2 e20"),
        *projfv("v1", "1st", "A"),
        *projfv("v2", "2nd", "B"),
        ("w1", "adantr", "v1", f"|- ( ( ph /\\ {AB} e. {UT} ) -> "
         f"( ( 1st |` {XY} ) ` {AB} ) = A )"),
        ("w2", "adantr", "v2", f"|- ( ( ph /\\ {AB} e. {UT} ) -> "
         f"( ( 2nd |` {XY} ) ` {AB} ) = B )"),
        ("au", "eqeltrrd", "w1 e1"),
        ("bu", "eqeltrrd", "w2 e2"),
        ("fw", "jca", "au bu"),
        ("fwd", "ex", "fw"),
        eqid("ure", UR), eqid("use", US), eqid("ire", IR), eqid("ise", IS),
        eqid("e1r", OR), eqid("e1s", OS),
        ("cau", "simprl", "", f"|- ( {C} -> A e. {UR} )"),
        ("cbu", "simprr", "", f"|- ( {C} -> B e. {US} )"),
        ("cr", "adantr", "r", f"|- ( {C} -> R e. Ring )"),
        ("cs", "adantr", "s", f"|- ( {C} -> S e. Ring )"),
        ("ca", "adantr", "a", f"|- ( {C} -> A e. X )"),
        ("cb", "adantr", "b", f"|- ( {C} -> B e. Y )"),
        ("ia0", "ringinvcl", "ure ire x",
         f"|- ( ( R e. Ring /\\ A e. {UR} ) -> {IA} e. X )"),
        ("ia", "syl2anc", "cr cau ia0"),
        ("ib0", "ringinvcl", "use ise y",
         f"|- ( ( S e. Ring /\\ B e. {US} ) -> {IB} e. Y )"),
        ("ib", "syl2anc", "cs cbu ib0"),
        ("la0", "unitlinv", "ure ire mpe e1r",
         f"|- ( ( R e. Ring /\\ A e. {UR} ) -> ( {IA} {MR} A ) = {OR} )"),
        ("la", "syl2anc", "cr cau la0"),
        ("lb0", "unitlinv", "use ise npe e1s",
         f"|- ( ( S e. Ring /\\ B e. {US} ) -> ( {IB} {MS} B ) = {OS} )"),
        ("lb", "syl2anc", "cs cbu lb0"),
        ("ra0", "unitrinv", "ure ire mpe e1r",
         f"|- ( ( R e. Ring /\\ A e. {UR} ) -> ( A {MR} {IA} ) = {OR} )"),
        ("ra", "syl2anc", "cr cau ra0"),
        ("rb0", "unitrinv", "use ise npe e1s",
         f"|- ( ( S e. Ring /\\ B e. {US} ) -> ( B {MS} {IB} ) = {OS} )"),
        ("rb", "syl2anc", "cs cbu rb0"),
        ("o1r0", "ringidcl", "x e1r", f"|- ( R e. Ring -> {OR} e. X )"),
        ("o1r", "syl", "cr o1r0"),
        ("o1s0", "ringidcl", "y e1s", f"|- ( S e. Ring -> {OS} e. Y )"),
        ("o1s", "syl", "cs o1s0"),
        ("lac", "eqeltrd", "la o1r"),
        ("lbc", "eqeltrd", "lb o1s"),
        ("rac", "eqeltrd", "ra o1r"),
        ("rbc", "eqeltrd", "rb o1s"),
        xmul("ml", C, IA, IB, "A", "B", "ia ib ca cb", "cr", "cs", "lac",
             "lbc"),
        xmul("mr", C, "A", "B", IA, IB, "ca cb ia ib", "cr", "cs", "rac",
             "rbc"),
        ("ml1", "opeq12d", "la lb"),
        ("mr1", "opeq12d", "ra rb"),
        ("ml2", "eqtrd", "ml ml1"),
        ("mr2", "eqtrd", "mr mr1"),
        onet("ot", C, "cr", "cs"),
        ("ml3", "eqtr4d", "ml2 ot"),
        ("mr3", "eqtr4d", "mr2 ot"),
        ("bs", "xpsbas", "t x y cr cs", f"|- ( {C} -> {XY} = {BT} )"),
        ("ab1", "opelxpd", "ca cb", f"|- ( {C} -> {AB} e. {XY} )"),
        ("abt", "eleqtrd", "ab1 bs"),
        ("pi1", "opelxpd", "ia ib", f"|- ( {C} -> {PI} e. {XY} )"),
        ("pit", "eleqtrd", "pi1 bs"),
        eqid("bte", BT), eqid("dve", "( ||r ` T )"),
        ("d10", "dvdsrmul", "bte dve ppe",
         f"|- ( ( {AB} e. {BT} /\\ {PI} e. {BT} ) -> {AB} ( ||r ` T ) "
         f"( {PI} {MT} {AB} ) )"),
        ("d1", "syl2anc", "abt pit d10"),
        ("d1b", "breqtrd", "d1 ml3"),
        eqid("ope", OP), eqid("dvo", f"( ||r ` {OP} )"),
        eqid("mo", f"( .r ` {OP} )"),
        ("ob", "opprbas", "ope bte", f"|- {BT} = ( Base ` {OP} )"),
        ("d20", "dvdsrmul", "ob dvo mo",
         f"|- ( ( {AB} e. {BT} /\\ {PI} e. {BT} ) -> {AB} ( ||r ` {OP} ) "
         f"( {PI} ( .r ` {OP} ) {AB} ) )"),
        ("d2", "syl2anc", "abt pit d20"),
        ("om", "opprmul", "bte ppe ope mo",
         f"|- ( {PI} ( .r ` {OP} ) {AB} ) = ( {AB} {MT} {PI} )"),
        ("d2a", "breqtrdi", "d2 om"),
        ("d2b", "breqtrd", "d2a mr3"),
        eqid("ute", UT), eqid("ote", OT),
        ("iu", "isunit", "ute ote dve ope dvo",
         f"|- ( {AB} e. {UT} <-> ( {AB} ( ||r ` T ) {OT} /\\ "
         f"{AB} ( ||r ` {OP} ) {OT} ) )"),
        ("bw", "sylanbrc", "d1b d2b iu"),
        ("bwd", "ex", "bw"),
        ("qed", "impbid", "fwd bwd"),
    ],
)

CN = "( R e. NzRing /\\ S e. NzRing )"
P1 = f"<. {OR} , {ZS} >."
P2 = f"<. {ZR} , {OS} >."
Z2 = f"<. {ZR} , {ZS} >."
DN = f"( {CN} /\\ T e. Domn )"
xpsndomn = dict(
    label="xpsndomn", lean="false__of__nontrivial__of__product__domain",
    module=RPROD,
    text="The binary product of two nonzero rings is not a domain: the "
    "pair of unity and zero and the pair of zero and unity are nonzero with "
    "product zero.",
    hyps=[HT],
    concl=f"|- ( {CN} -> -. T e. Domn )",
    steps=ops() + [
        eqid("x", BR), eqid("y", BS), eqid("bte", BT),
        eqid("e1r", OR), eqid("e1s", OS), eqid("z0r", ZR), eqid("z0s", ZS),
        eqid("z0t", ZT),
        ("rn", "simpl", "", f"|- ( {CN} -> R e. NzRing )"),
        ("sn", "simpr", "", f"|- ( {CN} -> S e. NzRing )"),
        ("rr0", "nzrring", "", "|- ( R e. NzRing -> R e. Ring )"),
        ("rr", "syl", "rn rr0"),
        ("sr0", "nzrring", "", "|- ( S e. NzRing -> S e. Ring )"),
        ("sr", "syl", "sn sr0"),
        ("o1r0", "ringidcl", "x e1r", f"|- ( R e. Ring -> {OR} e. {BR} )"),
        ("o1r", "syl", "rr o1r0"),
        ("o1s0", "ringidcl", "y e1s", f"|- ( S e. Ring -> {OS} e. {BS} )"),
        ("o1s", "syl", "sr o1s0"),
        ("z1r0", "ring0cl", "x z0r", f"|- ( R e. Ring -> {ZR} e. {BR} )"),
        ("z1r", "syl", "rr z1r0"),
        ("z1s0", "ring0cl", "y z0s", f"|- ( S e. Ring -> {ZS} e. {BS} )"),
        ("z1s", "syl", "sr z1s0"),
        ("rz0", "ringrz", "x mpe z0r", f"|- ( ( R e. Ring /\\ {OR} e. {BR} ) "
         f"-> ( {OR} {MR} {ZR} ) = {ZR} )"),
        ("rz", "syl2anc", "rr o1r rz0"),
        ("lz0", "ringlz", "y npe z0s", f"|- ( ( S e. Ring /\\ {OS} e. {BS} ) "
         f"-> ( {ZS} {MS} {OS} ) = {ZS} )"),
        ("lz", "syl2anc", "sr o1s lz0"),
        ("rzc", "eqeltrd", "rz z1r"),
        ("lzc", "eqeltrd", "lz z1s"),
        xmul("m", CN, OR, ZS, ZR, OS, "o1r z1s z1r o1s", "rr", "sr", "rzc",
             "lzc"),
        ("m1", "opeq12d", "rz lz"),
        ("m2", "eqtrd", "m m1"),
        ("rm0", "ringmnd", "", "|- ( R e. Ring -> R e. Mnd )"),
        ("rm", "syl", "rr rm0"),
        ("sm0", "ringmnd", "", "|- ( S e. Ring -> S e. Mnd )"),
        ("sm", "syl", "sr sm0"),
        ("zt0", "xpsmnd0", "t", f"|- ( ( R e. Mnd /\\ S e. Mnd ) -> {ZT} = "
         f"{Z2} )"),
        ("zt", "syl2anc", "rm sm zt0"),
        ("ab0", "eqtr4d", "m2 zt"),
        ("nr0", "nzrnz", "e1r z0r", f"|- ( R e. NzRing -> {OR} =/= {ZR} )"),
        ("nr", "syl", "rn nr0"),
        ("ns0", "nzrnz", "e1s z0s", f"|- ( S e. NzRing -> {OS} =/= {ZS} )"),
        ("ns", "syl", "sn ns0"),
        ("t10", "opthg", "", f"|- ( ( {OR} e. {BR} /\\ {ZS} e. {BS} ) -> "
         f"( {P1} = {Z2} <-> ( {OR} = {ZR} /\\ {ZS} = {ZS} ) ) )"),
        ("t1", "syl2anc", "o1r z1s t10"),
        ("t1a", "biimpd", "t1"),
        ("t1b0", "simpl", "", f"|- ( ( {OR} = {ZR} /\\ {ZS} = {ZS} ) -> "
         f"{OR} = {ZR} )"),
        ("t1b", "syl6", "t1a t1b0"),
        ("t1c", "necon3d", "t1b"),
        ("t1d", "mpd", "nr t1c"),
        ("n1", "neeqtrrd", "t1d zt"),
        ("t20", "opthg", "", f"|- ( ( {ZR} e. {BR} /\\ {OS} e. {BS} ) -> "
         f"( {P2} = {Z2} <-> ( {ZR} = {ZR} /\\ {OS} = {ZS} ) ) )"),
        ("t2", "syl2anc", "z1r o1s t20"),
        ("t2a", "biimpd", "t2"),
        ("t2b0", "simpr", "", f"|- ( ( {ZR} = {ZR} /\\ {OS} = {ZS} ) -> "
         f"{OS} = {ZS} )"),
        ("t2b", "syl6", "t2a t2b0"),
        ("t2c", "necon3d", "t2b"),
        ("t2d", "mpd", "ns t2c"),
        ("n2", "neeqtrrd", "t2d zt"),
        ("bs", "xpsbas", "t x y rr sr", f"|- ( {CN} -> {XB} = {BT} )"),
        ("q1", "opelxpd", "o1r z1s", f"|- ( {CN} -> {P1} e. {XB} )"),
        ("q1t", "eleqtrd", "q1 bs"),
        ("q2", "opelxpd", "z1r o1s", f"|- ( {CN} -> {P2} e. {XB} )"),
        ("q2t", "eleqtrd", "q2 bs"),
        ("c1", "jca", "q1t n1"),
        ("c2", "jca", "q2t n2"),
        ("c1d", "adantr", "c1", f"|- ( {DN} -> ( {P1} e. {BT} /\\ "
         f"{P1} =/= {ZT} ) )"),
        ("c2d", "adantr", "c2", f"|- ( {DN} -> ( {P2} e. {BT} /\\ "
         f"{P2} =/= {ZT} ) )"),
        ("dd", "simpr", "", f"|- ( {DN} -> T e. Domn )"),
        ("dm0", "domnmuln0", "bte ppe z0t",
         f"|- ( ( T e. Domn /\\ ( {P1} e. {BT} /\\ {P1} =/= {ZT} ) /\\ "
         f"( {P2} e. {BT} /\\ {P2} =/= {ZT} ) ) -> ( {P1} {MT} {P2} ) "
         f"=/= {ZT} )"),
        ("dm", "syl3anc", "dd c1d c2d dm0"),
        ("dm1", "ex", "dm"),
        ("dm2", "necon2bd", "dm1"),
        ("qed", "mpd", "ab0 dm2"),
    ],
)

ALL = [xpsfstrhm, xpssndrhm, xpsprdrhm, xpscrng, xpsunit, xpsndomn]
