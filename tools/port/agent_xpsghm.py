"""Homomorphisms into and out of binary products of groups, and products
of commutative monoids and Abelian groups, from Mathlib's
Algebra.Group.Prod."""
AUTHOR = "opus"
PROD = "Mathlib.Algebra.Group.Prod"
HT = ("t", "|- T = ( R Xs. S )")
HX = ("x", "|- X = ( Base ` R )")
HY = ("y", "|- Y = ( Base ` S )")
PR, PS, PT = "( +g ` R )", "( +g ` S )", "( +g ` T )"
ZR, ZS = "( 0g ` R )", "( 0g ` S )"
BT = "( Base ` T )"
XY = "( X X. Y )"
CG = "( R e. Grp /\\ S e. Grp )"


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
    """Returns steps naming the three group operations."""
    return [eqid("mpe", PR), eqid("npe", PS), eqid("ppe", PT)]


def xadd(name, ctx, a, b, c, d, steps, rm, sm, ac, bd):
    """Returns an xpsadd step for <. a , b >. + <. c , d >."""
    return (name, "xpsadd", f"t x y {rm} {sm} {steps} {ac} {bd} mpe npe ppe",
            f"|- ( {ctx} -> ( <. {a} , {b} >. {PT} <. {c} , {d} >. ) = "
            f"<. ( {a} {PR} {c} ) , ( {b} {PS} {d} ) >. )")


def mcl(name, ctx, g, u, v, us, vs, gm):
    """Returns steps proving ( u + v ) e. base in the monoid factor g."""
    base, op, hb, hp = ("X", PR, "x", "mpe") if g == "R" else \
        ("Y", PS, "y", "npe")
    return [
        (name + "0", "mndcl", f"{hb} {hp}", f"|- ( ( {g} e. Mnd /\\ {u} e. "
         f"{base} /\\ {v} e. {base} ) -> ( {u} {op} {v} ) e. {base} )"),
        (name, "syl3anc", f"{gm} {us} {vs} {name}0"),
    ]


def pairsum(p, ctx, u, v, us, vs, rm, sm):
    """Returns steps ending in {p}e: ( u + v ) = <. ( u1 + v1 ) ,
    ( u2 + v2 ) >. for elements of ( X X. Y ), and {p}a, {p}b, the
    closures of the two components."""
    u1, u2 = f"( 1st ` {u} )", f"( 2nd ` {u} )"
    v1, v2 = f"( 1st ` {v} )", f"( 2nd ` {v} )"
    return [
        (p + "u10", "xp1st", "", f"|- ( {u} e. {XY} -> {u1} e. X )"),
        (p + "u1", "syl", f"{us} {p}u10"),
        (p + "u20", "xp2nd", "", f"|- ( {u} e. {XY} -> {u2} e. Y )"),
        (p + "u2", "syl", f"{us} {p}u20"),
        (p + "v10", "xp1st", "", f"|- ( {v} e. {XY} -> {v1} e. X )"),
        (p + "v1", "syl", f"{vs} {p}v10"),
        (p + "v20", "xp2nd", "", f"|- ( {v} e. {XY} -> {v2} e. Y )"),
        (p + "v2", "syl", f"{vs} {p}v20"),
        (p + "us0", "1st2nd2", "", f"|- ( {u} e. {XY} -> {u} = "
         f"<. {u1} , {u2} >. )"),
        (p + "us", "syl", f"{us} {p}us0"),
        (p + "vs0", "1st2nd2", "", f"|- ( {v} e. {XY} -> {v} = "
         f"<. {v1} , {v2} >. )"),
        (p + "vs", "syl", f"{vs} {p}vs0"),
        (p + "o", "oveq12d", f"{p}us {p}vs", f"|- ( {ctx} -> ( {u} {PT} "
         f"{v} ) = ( <. {u1} , {u2} >. {PT} <. {v1} , {v2} >. ) )"),
        *mcl(p + "a", ctx, "R", u1, v1, p + "u1", p + "v1", rm),
        *mcl(p + "b", ctx, "S", u2, v2, p + "u2", p + "v2", sm),
        xadd(p + "x", ctx, u1, u2, v1, v2,
             f"{p}u1 {p}u2 {p}v1 {p}v2", rm, sm, p + "a", p + "b"),
        (p + "e", "eqtrd", f"{p}o {p}x"),
    ]


def projghm(label, proj, res, base, op, opg, letter, lean_text):
    """Returns the theorem that a projection is a group homomorphism."""
    f1 = f"( {proj} |` {XY} )"
    d = f"( {CG} /\\ ( x e. {BT} /\\ y e. {BT} ) )"
    x1, y1 = f"( {proj} ` x )", f"( {proj} ` y )"
    a = f"( ( 1st ` x ) {PR} ( 1st ` y ) )"
    b = f"( ( 2nd ` x ) {PS} ( 2nd ` y ) )"
    comp = a if proj == "1st" else b
    return dict(
        label=label, lean=None, module=PROD,
        text=f"The projection of a binary product of groups onto its "
        f"{letter} factor is a group homomorphism.  This ports the "
        f"construction \"{lean_text}\" in Lean's Mathlib "
        f"({PROD}).",
        hyps=[HT, HX, HY],
        concl=f"|- ( {CG} -> {f1} e. ( T GrpHom {opg} ) )",
        dvlines=dvs(("x", "y"), ("R", "S", "T", "X", "Y")),
        steps=ops() + [
            ("rg", "simpl", "", f"|- ( {CG} -> R e. Grp )"),
            ("sg", "simpr", "", f"|- ( {CG} -> S e. Grp )"),
            ("tg0", "xpsgrp", "t", f"|- ( {CG} -> T e. Grp )"),
            ("bs", "xpsbas", "t x y rg sg", f"|- ( {CG} -> {XY} = {BT} )"),
            ("f0", res, "", f"|- {f1} : {XY} --> {base}"),
            ("f1", "a1i", "f0", f"|- ( {CG} -> {f1} : {XY} --> {base} )"),
            ("f2", "feq2d", "bs", f"|- ( {CG} -> ( {f1} : {XY} --> {base} "
             f"<-> {f1} : {BT} --> {base} ) )"),
            ("ff", "mpbid", "f1 f2"),
            ("bsd", "adantr", "bs", f"|- ( {d} -> {XY} = {BT} )"),
            ("xd", "simprl", "", f"|- ( {d} -> x e. {BT} )"),
            ("yd", "simprr", "", f"|- ( {d} -> y e. {BT} )"),
            ("ux", "eleqtrrd", "xd bsd"),
            ("vy", "eleqtrrd", "yd bsd"),
            ("rgd", "adantr", "rg", f"|- ( {d} -> R e. Grp )"),
            ("sgd", "adantr", "sg", f"|- ( {d} -> S e. Grp )"),
            ("rm0", "grpmnd", "", "|- ( R e. Grp -> R e. Mnd )"),
            ("rm", "syl", "rgd rm0"),
            ("sm0", "grpmnd", "", "|- ( S e. Grp -> S e. Mnd )"),
            ("sm", "syl", "sgd sm0"),
            *pairsum("p", d, "x", "y", "ux", "vy", "rm", "sm"),
            ("op", "opelxpd", "pa pb", f"|- ( {d} -> <. {a} , {b} >. e. "
             f"{XY} )"),
            ("si", "eqeltrd", "pe op"),
            ("fs0", "fvres", "", f"|- ( ( x {PT} y ) e. {XY} -> "
             f"( {f1} ` ( x {PT} y ) ) = ( {proj} ` ( x {PT} y ) ) )"),
            ("fs", "syl", "si fs0"),
            ("fq", "fveq2d", "pe", f"|- ( {d} -> ( {proj} ` ( x {PT} y ) ) "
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
             f"{'( +g ` R )' if proj == '1st' else '( +g ` S )'} "
             f"( {f1} ` y ) ) = {comp} )"),
            ("l", "eqtr4d", "lhs rhs"),
            eqid("bte", BT),
            ("qed", "isghmd", f"bte {'x' if proj == '1st' else 'y'} ppe "
             f"{'mpe' if proj == '1st' else 'npe'} tg0 "
             f"{'rg' if proj == '1st' else 'sg'} ff l"),
        ],
    )


xpsfstghm = projghm("xpsfstghm", "1st", "f1stres", "X", "op1stg", "R",
                    "first", "MonoidHom.fst")
xpssndghm = projghm("xpssndghm", "2nd", "f2ndres", "Y", "op2ndg", "S",
                    "second", "MonoidHom.snd")


def injghm(label, left, lean_text):
    """Returns the theorem that an embedding of a factor is a group
    homomorphism."""
    g, base, hb, op, hop, z, gg = (
        ("R", "X", "x", PR, "mpe", ZS, "S") if left else
        ("S", "Y", "y", PS, "npe", ZR, "R"))
    pair = (lambda w: f"<. {w} , {ZS} >.") if left else \
        (lambda w: f"<. {ZR} , {w} >.")
    fl = f"( x e. {base} |-> {pair('x')} )"
    d = f"( {CG} /\\ ( u e. {base} /\\ v e. {base} ) )"
    uv = f"( u {op} v )"
    zz = f"( {z} {'( +g ` S )' if left else '( +g ` R )'} {z} )"

    def fv(name, w, ws):
        return [
            (name + "q", "simpr", "", f"|- ( ( {d} /\\ x = {w} ) -> "
             f"x = {w} )"),
            (name + "p", "opeq1d" if left else "opeq2d", name + "q",
             f"|- ( ( {d} /\\ x = {w} ) -> {pair('x')} = {pair(w)} )"),
            (name + "e", "opex", "", f"|- {pair(w)} e. _V"),
            (name + "v", "a1i", name + "e", f"|- ( {d} -> {pair(w)} e. _V )"),
            (name, "fvmptd", f"fld {name}p {ws} {name}v",
             f"|- ( {d} -> ( {fl} ` {w} ) = {pair(w)} )"),
        ]

    if left:
        add = xadd("xa", d, "u", ZS, "v", ZS, "ud zs ud2 zs", "rm", "sm",
                   "uvc", "zzc")
        zst = [eqid("zse", ZS),
               ("zs0", "mndidcl", "y zse", f"|- ( S e. Mnd -> {ZS} e. Y )"),
               ("zs", "syl", "sm zs0")]
        zcl = mcl("zzc", d, "S", ZS, ZS, "zs", "zs", "sm")
        zid = [("zi0", "mndlid", "y npe zse", f"|- ( ( S e. Mnd /\\ "
                f"{ZS} e. Y ) -> {zz} = {ZS} )"),
               ("zi", "syl2anc", "sm zs zi0")]
        res = ("op2", "opeq2d", "zi", f"|- ( {d} -> <. {uv} , {zz} >. = "
               f"<. {uv} , {ZS} >. )")
    else:
        add = xadd("xa", d, ZR, "u", ZR, "v", "zs ud zs ud2", "rm", "sm",
                   "zzc", "uvc")
        zst = [eqid("zse", ZR),
               ("zs0", "mndidcl", "x zse", f"|- ( R e. Mnd -> {ZR} e. X )"),
               ("zs", "syl", "rm zs0")]
        zcl = mcl("zzc", d, "R", ZR, ZR, "zs", "zs", "rm")
        zid = [("zi0", "mndlid", "x mpe zse", f"|- ( ( R e. Mnd /\\ "
                f"{ZR} e. X ) -> {zz} = {ZR} )"),
               ("zi", "syl2anc", "rm zs zi0")]
        res = ("op2", "opeq1d", "zi", f"|- ( {d} -> <. {zz} , {uv} >. = "
               f"<. {ZR} , {uv} >. )")
    zout = ZS if left else ZR
    return dict(
        label=label, lean=None, module=PROD,
        text=f"The embedding of the {'first' if left else 'second'} factor "
        "into a binary product of groups, pairing with the identity of the "
        "other factor, is a group homomorphism.  This ports the "
        f"construction \"{lean_text}\" in Lean's Mathlib ({PROD}).",
        hyps=[HT, HX, HY],
        concl=f"|- ( {CG} -> {fl} e. ( {g} GrpHom T ) )",
        dvlines=dvs(("u", "v", "x"), ("R", "S", "T", "X", "Y")),
        steps=ops() + [
            ("rg", "simpl", "", f"|- ( {CG} -> R e. Grp )"),
            ("sg", "simpr", "", f"|- ( {CG} -> S e. Grp )"),
            ("tg0", "xpsgrp", "t", f"|- ( {CG} -> T e. Grp )"),
            ("bs", "xpsbas", "t x y rg sg", f"|- ( {CG} -> {XY} = {BT} )"),
            eqid("fle", fl),
            ("cx", "simpr", "", f"|- ( ( {CG} /\\ x e. {base} ) -> "
             f"x e. {base} )"),
            eqid("zoe", zout),
            ("zc0", "grpidcl", f"{'y' if left else 'x'} zoe",
             f"|- ( {gg} e. Grp -> {zout} e. {'Y' if left else 'X'} )"),
            ("zc1", "syl", f"{'sg' if left else 'rg'} zc0"),
            ("zc", "adantr", "zc1", f"|- ( ( {CG} /\\ x e. {base} ) -> "
             f"{zout} e. {'Y' if left else 'X'} )"),
            ("cp", "opelxpd", "cx zc" if left else "zc cx",
             f"|- ( ( {CG} /\\ x e. {base} ) -> {pair('x')} e. {XY} )"),
            ("f1", "fmptd", "cp fle", f"|- ( {CG} -> {fl} : {base} --> "
             f"{XY} )"),
            ("f2", "feq3d", "bs", f"|- ( {CG} -> ( {fl} : {base} --> {XY} "
             f"<-> {fl} : {base} --> {BT} ) )"),
            ("ff", "mpbid", "f1 f2"),
            ("fld", "eqidd", "", f"|- ( {d} -> {fl} = {fl} )"),
            ("rgd", "adantr", "rg", f"|- ( {d} -> R e. Grp )"),
            ("sgd", "adantr", "sg", f"|- ( {d} -> S e. Grp )"),
            ("rm0", "grpmnd", "", "|- ( R e. Grp -> R e. Mnd )"),
            ("rm", "syl", "rgd rm0"),
            ("sm0", "grpmnd", "", "|- ( S e. Grp -> S e. Mnd )"),
            ("sm", "syl", "sgd sm0"),
            ("ud", "simprl", "", f"|- ( {d} -> u e. {base} )"),
            ("ud2", "simprr", "", f"|- ( {d} -> v e. {base} )"),
            *mcl("uvc", d, g, "u", "v", "ud", "ud2", "rm" if left else "sm"),
            *zst,
            *zcl,
            *fv("hu", "u", "ud"),
            *fv("hv", "v", "ud2"),
            *fv("huv", uv, "uvc"),
            ("o", "oveq12d", "hu hv", f"|- ( {d} -> ( ( {fl} ` u ) {PT} "
             f"( {fl} ` v ) ) = ( {pair('u')} {PT} {pair('v')} ) )"),
            add,
            *zid,
            res,
            ("r1", "eqtrd", "o xa"),
            ("r2", "eqtrd", "r1 op2"),
            ("l", "eqtr4d", "huv r2"),
            eqid("bte", BT),
            ("qed", "isghmd", f"{hb} bte {hop} ppe {'rg' if left else 'sg'} "
             "tg0 ff l"),
        ],
    )


xpsinlghm = injghm("xpsinlghm", True, "MonoidHom.inl")
xpsinrghm = injghm("xpsinrghm", False, "MonoidHom.inr")

CP = "( F e. ( U GrpHom R ) /\\ G e. ( U GrpHom S ) )"
PU = "( +g ` U )"
HP = "( x e. B |-> <. ( F ` x ) , ( G ` x ) >. )"
DP = f"( {CP} /\\ ( u e. B /\\ v e. B ) )"
UV = f"( u {PU} v )"


def pfv(name, w, ws):
    """Returns steps evaluating the paired map at w."""
    return [
        (name + "q", "simpr", "", f"|- ( ( {DP} /\\ x = {w} ) -> x = {w} )"),
        (name + "f", "fveq2d", name + "q", f"|- ( ( {DP} /\\ x = {w} ) -> "
         f"( F ` x ) = ( F ` {w} ) )"),
        (name + "g", "fveq2d", name + "q", f"|- ( ( {DP} /\\ x = {w} ) -> "
         f"( G ` x ) = ( G ` {w} ) )"),
        (name + "p", "opeq12d", f"{name}f {name}g"),
        (name + "e", "opex", "", f"|- <. ( F ` {w} ) , ( G ` {w} ) >. e. _V"),
        (name + "v", "a1i", name + "e", f"|- ( {DP} -> <. ( F ` {w} ) , "
         f"( G ` {w} ) >. e. _V )"),
        (name, "fvmptd", f"hpd {name}p {ws} {name}v",
         f"|- ( {DP} -> ( {HP} ` {w} ) = <. ( F ` {w} ) , ( G ` {w} ) >. )"),
    ]


FU, FV, GU, GV = "( F ` u )", "( F ` v )", "( G ` u )", "( G ` v )"
xpsprdghm = dict(
    label="xpsprdghm", lean=None, module=PROD,
    text="Two group homomorphisms with a common domain combine into a "
    "group homomorphism into the binary product, mapping ` x ` to the pair "
    "of its images.  This ports the construction \"MonoidHom.prod\" in "
    f"Lean's Mathlib ({PROD}).",
    hyps=[HT, HX, HY, ("b", "|- B = ( Base ` U )")],
    concl=f"|- ( {CP} -> {HP} e. ( U GrpHom T ) )",
    dvlines=dvs(("u", "v", "x"), ("B", "F", "G", "R", "S", "T", "U", "X",
                                  "Y")),
    steps=ops() + [
        eqid("pue", PU),
        ("fh", "simpl", "", f"|- ( {CP} -> F e. ( U GrpHom R ) )"),
        ("gh", "simpr", "", f"|- ( {CP} -> G e. ( U GrpHom S ) )"),
        ("rg0", "ghmgrp2", "", "|- ( F e. ( U GrpHom R ) -> R e. Grp )"),
        ("rg", "syl", "fh rg0"),
        ("sg0", "ghmgrp2", "", "|- ( G e. ( U GrpHom S ) -> S e. Grp )"),
        ("sg", "syl", "gh sg0"),
        ("ug0", "ghmgrp1", "", "|- ( F e. ( U GrpHom R ) -> U e. Grp )"),
        ("ug", "syl", "fh ug0"),
        ("tg0", "xpsgrp", "t", f"|- ( {CG} -> T e. Grp )"),
        ("tg", "syl2anc", "rg sg tg0"),
        ("bs", "xpsbas", "t x y rg sg", f"|- ( {CP} -> {XY} = {BT} )"),
        ("ff0", "ghmf", "b x", "|- ( F e. ( U GrpHom R ) -> F : B --> X )"),
        ("ff", "syl", "fh ff0"),
        ("gf0", "ghmf", "b y", "|- ( G e. ( U GrpHom S ) -> G : B --> Y )"),
        ("gf", "syl", "gh gf0"),
        ("ffx", "adantr", "ff", f"|- ( ( {CP} /\\ x e. B ) -> F : B --> X )"),
        ("gfx", "adantr", "gf", f"|- ( ( {CP} /\\ x e. B ) -> G : B --> Y )"),
        ("cx", "simpr", "", f"|- ( ( {CP} /\\ x e. B ) -> x e. B )"),
        ("fxc", "ffvelcdmd", "ffx cx"),
        ("gxc", "ffvelcdmd", "gfx cx"),
        ("cp", "opelxpd", "fxc gxc"),
        eqid("hpe", HP),
        ("f1", "fmptd", "cp hpe", f"|- ( {CP} -> {HP} : B --> {XY} )"),
        ("f2", "feq3d", "bs", f"|- ( {CP} -> ( {HP} : B --> {XY} <-> "
         f"{HP} : B --> {BT} ) )"),
        ("hf", "mpbid", "f1 f2"),
        ("hpd", "eqidd", "", f"|- ( {DP} -> {HP} = {HP} )"),
        ("ud", "simprl", "", f"|- ( {DP} -> u e. B )"),
        ("vd", "simprr", "", f"|- ( {DP} -> v e. B )"),
        ("ugd", "adantr", "ug", f"|- ( {DP} -> U e. Grp )"),
        ("uvc0", "grpcl", "b pue", f"|- ( ( U e. Grp /\\ u e. B /\\ "
         f"v e. B ) -> {UV} e. B )"),
        ("uvc", "syl3anc", "ugd ud vd uvc0"),
        *pfv("hu", "u", "ud"),
        *pfv("hv", "v", "vd"),
        *pfv("huv", UV, "uvc"),
        ("fhd", "adantr", "fh", f"|- ( {DP} -> F e. ( U GrpHom R ) )"),
        ("ghd", "adantr", "gh", f"|- ( {DP} -> G e. ( U GrpHom S ) )"),
        ("fl0", "ghmlin", "b pue mpe", f"|- ( ( F e. ( U GrpHom R ) /\\ "
         f"u e. B /\\ v e. B ) -> ( F ` {UV} ) = ( {FU} {PR} {FV} ) )"),
        ("fl", "syl3anc", "fhd ud vd fl0"),
        ("gl0", "ghmlin", "b pue npe", f"|- ( ( G e. ( U GrpHom S ) /\\ "
         f"u e. B /\\ v e. B ) -> ( G ` {UV} ) = ( {GU} {PS} {GV} ) )"),
        ("gl", "syl3anc", "ghd ud vd gl0"),
        ("lo", "opeq12d", "fl gl"),
        ("lhs", "eqtrd", "huv lo"),
        ("ffd", "adantr", "ff", f"|- ( {DP} -> F : B --> X )"),
        ("gfd", "adantr", "gf", f"|- ( {DP} -> G : B --> Y )"),
        ("fu", "ffvelcdmd", "ffd ud"),
        ("fv", "ffvelcdmd", "ffd vd"),
        ("gu", "ffvelcdmd", "gfd ud"),
        ("gv", "ffvelcdmd", "gfd vd"),
        ("rgd", "adantr", "rg", f"|- ( {DP} -> R e. Grp )"),
        ("sgd", "adantr", "sg", f"|- ( {DP} -> S e. Grp )"),
        ("fc0", "grpcl", "x mpe", f"|- ( ( R e. Grp /\\ {FU} e. X /\\ "
         f"{FV} e. X ) -> ( {FU} {PR} {FV} ) e. X )"),
        ("fc", "syl3anc", "rgd fu fv fc0"),
        ("gc0", "grpcl", "y npe", f"|- ( ( S e. Grp /\\ {GU} e. Y /\\ "
         f"{GV} e. Y ) -> ( {GU} {PS} {GV} ) e. Y )"),
        ("gc", "syl3anc", "sgd gu gv gc0"),
        xadd("xa", DP, FU, GU, FV, GV, "fu gu fv gv", "rgd", "sgd", "fc",
             "gc"),
        ("ro", "oveq12d", "hu hv", f"|- ( {DP} -> ( ( {HP} ` u ) {PT} "
         f"( {HP} ` v ) ) = ( <. {FU} , {GU} >. {PT} <. {FV} , {GV} >. ) )"),
        ("rhs", "eqtrd", "ro xa"),
        ("l", "eqtr4d", "lhs rhs"),
        eqid("bte", BT),
        ("qed", "isghmd", "b bte pue ppe ug tg hf l"),
    ],
)

CC = "( R e. CMnd /\\ S e. CMnd )"
D3 = f"( {CC} /\\ x e. {XY} /\\ y e. {XY} )"


def comm(name, g, u, v, us, vs, gc):
    """Returns steps proving ( u + v ) = ( v + u ) in the factor g."""
    base, op, hb, hp = ("X", PR, "x", "mpe") if g == "R" else \
        ("Y", PS, "y", "npe")
    return [
        (name + "0", "cmncom", f"{hb} {hp}", f"|- ( ( {g} e. CMnd /\\ {u} e. "
         f"{base} /\\ {v} e. {base} ) -> ( {u} {op} {v} ) = "
         f"( {v} {op} {u} ) )"),
        (name, "syl3anc", f"{gc} {us} {vs} {name}0"),
    ]


def based(steps):
    """Rewrites steps over X and Y to the base sets themselves."""
    out = []
    for st in steps:
        name, ref, hs = st[0], st[1], st[2]
        hs = " ".join({"x": "xe", "y": "ye"}.get(h, h) for h in hs.split())
        if len(st) > 3:
            f = " ".join({"X": "( Base ` R )", "Y": "( Base ` S )"}.get(k, k)
                         for k in st[3].split())
            out.append((name, ref, hs, f))
        else:
            out.append((name, ref, hs))
    return out


XB = "( ( Base ` R ) X. ( Base ` S ) )"
D3 = f"( {CC} /\\ x e. {XB} /\\ y e. {XB} )"
xpscmn = dict(
    label="xpscmn", lean=None, module=PROD,
    text="The binary product of commutative monoids is a commutative "
    "monoid.  This ports the instance \"Prod.instCommMonoid\" in Lean's "
    f"Mathlib ({PROD}).  Compare ~ xpsmnd .",
    hyps=[HT],
    concl=f"|- ( {CC} -> T e. CMnd )",
    dvlines=dvs(("x", "y"), ("R", "S", "T")),
    steps=[
        eqid("xe", "( Base ` R )"),
        eqid("ye", "( Base ` S )"),
        eqid("mpe", PR), eqid("npe", PS), eqid("ppe", PT),
        ("rc", "simpl", "", f"|- ( {CC} -> R e. CMnd )"),
        ("sc", "simpr", "", f"|- ( {CC} -> S e. CMnd )"),
        ("bs", "xpsbas", "t xe ye rc sc", f"|- ( {CC} -> {XB} = {BT} )"),
        ("pp", "eqidd", "", f"|- ( {CC} -> {PT} = {PT} )"),
        ("rm0", "cmnmnd", "", "|- ( R e. CMnd -> R e. Mnd )"),
        ("rm1", "syl", "rc rm0"),
        ("sm0", "cmnmnd", "", "|- ( S e. CMnd -> S e. Mnd )"),
        ("sm1", "syl", "sc sm0"),
        ("tm0", "xpsmnd", "t", "|- ( ( R e. Mnd /\\ S e. Mnd ) -> "
         "T e. Mnd )"),
        ("tm", "syl2anc", "rm1 sm1 tm0"),
        ("cd", "simp1", "", f"|- ( {D3} -> {CC} )"),
        ("rcd", "syl", "cd rc"),
        ("scd", "syl", "cd sc"),
        ("rm", "syl", "rcd rm0"),
        ("sm", "syl", "scd sm0"),
        ("us", "simp2", "", f"|- ( {D3} -> x e. {XB} )"),
        ("vs", "simp3", "", f"|- ( {D3} -> y e. {XB} )"),
        *based(pairsum("p", D3, "x", "y", "us", "vs", "rm", "sm")),
        *based(pairsum("q", D3, "y", "x", "vs", "us", "rm", "sm")),
        *based(comm("k1", "R", "( 1st ` x )", "( 1st ` y )", "pu1", "pv1",
                    "rcd")),
        *based(comm("k2", "S", "( 2nd ` x )", "( 2nd ` y )", "pu2", "pv2",
                    "scd")),
        ("op", "opeq12d", "k1 k2"),
        ("e1", "eqtrd", "pe op"),
        ("cm", "eqtr4d", "e1 qe"),
        ("qed", "iscmnd", "bs pp tm cm"),
    ],
)

CA = "( R e. Abel /\\ S e. Abel )"
xpsabl = dict(
    label="xpsabl", lean=None, module=PROD,
    text="The binary product of Abelian groups is an Abelian group.  This "
    "ports the instance \"Prod.instCommGroup\" in Lean's Mathlib "
    f"({PROD}).  Compare ~ xpsgrp .",
    hyps=[HT],
    concl=f"|- ( {CA} -> T e. Abel )",
    steps=[
        ("r", "simpl", "", f"|- ( {CA} -> R e. Abel )"),
        ("s", "simpr", "", f"|- ( {CA} -> S e. Abel )"),
        ("rg0", "ablgrp", "", "|- ( R e. Abel -> R e. Grp )"),
        ("rg", "syl", "r rg0"),
        ("sg0", "ablgrp", "", "|- ( S e. Abel -> S e. Grp )"),
        ("sg", "syl", "s sg0"),
        ("tg0", "xpsgrp", "t", f"|- ( {CG} -> T e. Grp )"),
        ("tg", "syl2anc", "rg sg tg0"),
        ("rc0", "ablcmn", "", "|- ( R e. Abel -> R e. CMnd )"),
        ("rc", "syl", "r rc0"),
        ("sc0", "ablcmn", "", "|- ( S e. Abel -> S e. CMnd )"),
        ("sc", "syl", "s sc0"),
        ("tc0", "xpscmn", "t", f"|- ( {CC} -> T e. CMnd )"),
        ("tc", "syl2anc", "rc sc tc0"),
        ("ab", "isabl", "", "|- ( T e. Abel <-> ( T e. Grp /\\ "
         "T e. CMnd ) )"),
        ("qed", "sylanbrc", "tg tc ab"),
    ],
)



def compprd(label, proj, res, op, fn, lean):
    """Returns the theorem that a projection after a paired map gives back
    the corresponding component map."""
    f1 = f"( {proj} |` {XY} )"
    base = "X" if proj == "1st" else "Y"
    cx = f"( {CP} /\\ x e. B )"
    cy = f"( {CP} /\\ y e. B )"
    pr = "<. ( F ` y ) , ( G ` y ) >."
    comp = f"( {fn} ` y )"
    return dict(
        label=label, lean=lean, module=PROD,
        text=f"Composing the paired homomorphism of ~ xpsprdghm with the "
        f"{'first' if proj == '1st' else 'second'} projection gives back "
        f"` {fn} ` .",
        hyps=[HT, HX, HY, ("b", "|- B = ( Base ` U )")],
        concl=f"|- ( {CP} -> ( {f1} o. {HP} ) = {fn} )",
        dvlines=dvs(("x", "y"), ("B", "F", "G", "R", "S", "T", "U", "X",
                                 "Y")),
        steps=[
            ("fh", "simpl", "", f"|- ( {CP} -> F e. ( U GrpHom R ) )"),
            ("gh", "simpr", "", f"|- ( {CP} -> G e. ( U GrpHom S ) )"),
            ("ff0", "ghmf", "b x", "|- ( F e. ( U GrpHom R ) -> "
             "F : B --> X )"),
            ("ff", "syl", "fh ff0"),
            ("gf0", "ghmf", "b y", "|- ( G e. ( U GrpHom S ) -> "
             "G : B --> Y )"),
            ("gf", "syl", "gh gf0"),
            ("ffx", "adantr", "ff", f"|- ( {cx} -> F : B --> X )"),
            ("gfx", "adantr", "gf", f"|- ( {cx} -> G : B --> Y )"),
            ("cx", "simpr", "", f"|- ( {cx} -> x e. B )"),
            ("fxc", "ffvelcdmd", "ffx cx"),
            ("gxc", "ffvelcdmd", "gfx cx"),
            ("cp", "opelxpd", "fxc gxc"),
            eqid("hpe", HP),
            ("f1", "fmptd", "cp hpe", f"|- ( {CP} -> {HP} : B --> {XY} )"),
            ("fr0", res, "", f"|- {f1} : {XY} --> {base}"),
            ("fr", "a1i", "fr0", f"|- ( {CP} -> {f1} : {XY} --> {base} )"),
            ("co0", "fcompt", "", f"|- ( ( {f1} : {XY} --> {base} /\\ "
             f"{HP} : B --> {XY} ) -> ( {f1} o. {HP} ) = ( y e. B |-> "
             f"( {f1} ` ( {HP} ` y ) ) ) )"),
            ("co", "syl2anc", "fr f1 co0"),
            ("ffy", "adantr", "ff", f"|- ( {cy} -> F : B --> X )"),
            ("gfy", "adantr", "gf", f"|- ( {cy} -> G : B --> Y )"),
            ("cy", "simpr", "", f"|- ( {cy} -> y e. B )"),
            ("fyc", "ffvelcdmd", "ffy cy"),
            ("gyc", "ffvelcdmd", "gfy cy"),
            ("cq", "opelxpd", "fyc gyc"),
            ("hpd", "eqidd", "", f"|- ( {cy} -> {HP} = {HP} )"),
            ("hq", "simpr", "", f"|- ( ( {cy} /\\ x = y ) -> x = y )"),
            ("hf", "fveq2d", "hq", f"|- ( ( {cy} /\\ x = y ) -> "
             "( F ` x ) = ( F ` y ) )"),
            ("hg", "fveq2d", "hq", f"|- ( ( {cy} /\\ x = y ) -> "
             "( G ` x ) = ( G ` y ) )"),
            ("hp", "opeq12d", "hf hg"),
            ("pe", "opex", "", f"|- {pr} e. _V"),
            ("pv", "a1i", "pe", f"|- ( {cy} -> {pr} e. _V )"),
            ("hx", "fvmptd", "hpd hp cy pv", f"|- ( {cy} -> ( {HP} ` y ) = "
             f"{pr} )"),
            ("v1", "fveq2d", "hx", f"|- ( {cy} -> ( {f1} ` ( {HP} ` y ) ) "
             f"= ( {f1} ` {pr} ) )"),
            ("v20", "fvres", "", f"|- ( {pr} e. {XY} -> ( {f1} ` {pr} ) = "
             f"( {proj} ` {pr} ) )"),
            ("v2", "syl", "cq v20"),
            ("v30", op, "", f"|- ( ( ( F ` y ) e. X /\\ ( G ` y ) e. Y ) "
             f"-> ( {proj} ` {pr} ) = {comp} )"),
            ("v3", "syl2anc", "fyc gyc v30"),
            ("v4", "eqtrd", "v1 v2"),
            ("v", "eqtrd", "v4 v3"),
            ("mp", "mpteq2dva", "v", f"|- ( {CP} -> ( y e. B |-> ( {f1} ` "
             f"( {HP} ` y ) ) ) = ( y e. B |-> {comp} ) )"),
            ("e1", "eqtrd", "co mp"),
            ("fn0", "ffn", "", f"|- ( {fn} : B --> {base} -> {fn} Fn B )"),
            ("fn", "syl", f"{'ff' if fn == 'F' else 'gf'} fn0"),
            ("d50", "dffn5", "", f"|- ( {fn} Fn B <-> {fn} = ( y e. B |-> "
             f"{comp} ) )"),
            ("d5", "sylib", "fn d50"),
            ("qed", "eqtr4d", "e1 d5"),
        ],
    )


xpsfstprd = compprd("xpsfstprd", "1st", "f1stres", "op1stg", "F",
                    "MonoidHom.fst__comp__prod")
xpssndprd = compprd("xpssndprd", "2nd", "f2ndres", "op2ndg", "G",
                    "MonoidHom.snd__comp__prod")

ALL = [xpsfstghm, xpssndghm, xpsinlghm, xpsinrghm, xpsprdghm, xpsfstprd,
       xpssndprd, xpscmn, xpsabl]
