"""Projections after embeddings, and the product of two homomorphisms, for
binary products of groups (Mathlib's Algebra.Group.Prod)."""
AUTHOR = "opus"
PROD = "Mathlib.Algebra.Group.Prod"
HT = ("t", "|- T = ( R Xs. S )")
HX = ("x", "|- X = ( Base ` R )")
HY = ("y", "|- Y = ( Base ` S )")
ZR, ZS = "( 0g ` R )", "( 0g ` S )"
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


def projinj(label, lean, proj, left):
    """Returns the theorem computing a projection after an embedding."""
    dom, z, zb, zg, zh = (
        ("X", ZS, "Y", "S", "y") if left else ("Y", ZR, "X", "R", "x"))

    def pair(w):
        """Renders the embedded pair."""
        return f"<. {w} , {ZS} >." if left else f"<. {ZR} , {w} >."

    inj = f"( x e. {dom} |-> {pair('x')} )"
    f1 = f"( {proj} |` {XY} )"
    base = "X" if proj == "1st" else "Y"
    same = (proj == "1st") == left
    val = "y" if same else z
    target = f"( _I |` {dom} )" if same else f"( {dom} X. {{ {z} }} )"
    cx = f"( {CG} /\\ x e. {dom} )"
    cy = f"( {CG} /\\ y e. {dom} )"
    a, b = ("y", z) if left else (z, "y")
    opg = "op1stg" if proj == "1st" else "op2ndg"
    if same:
        tgt = ("tg", "mptresid", "", f"|- {target} = ( y e. {dom} |-> y )")
    else:
        tgt = ("tg", "fconstmpt", "",
               f"|- {target} = ( y e. {dom} |-> {z} )")
    other = "the identity map" if same else "the constant map to the identity"
    return dict(
        label=label, lean=lean, module=PROD,
        text=f"The {'first' if proj == '1st' else 'second'} projection of a "
        f"binary product of groups after the embedding of the "
        f"{'first' if left else 'second'} factor is {other}.  Compare "
        "~ xpsfstprd .",
        hyps=[HX, HY],
        concl=f"|- ( {CG} -> ( {f1} o. {inj} ) = {target} )",
        dvlines=dvs(("x", "y"), ("R", "S", "X", "Y")),
        steps=[
            eqid("zoe", z),
            ("zc0", "grpidcl", f"{zh} zoe", f"|- ( {zg} e. Grp -> {z} e. "
             f"{zb} )"),
            ("gg", "simpr" if left else "simpl", "",
             f"|- ( {CG} -> {zg} e. Grp )"),
            ("zc", "syl", "gg zc0"),
            ("zx", "adantr", "zc", f"|- ( {cx} -> {z} e. {zb} )"),
            ("xx", "simpr", "", f"|- ( {cx} -> x e. {dom} )"),
            ("cp", "opelxpd", "xx zx" if left else "zx xx",
             f"|- ( {cx} -> {pair('x')} e. {XY} )"),
            eqid("ie", inj),
            ("fi", "fmptd", "cp ie", f"|- ( {CG} -> {inj} : {dom} --> "
             f"{XY} )"),
            ("fr0", "f1stres" if proj == "1st" else "f2ndres", "",
             f"|- {f1} : {XY} --> {base}"),
            ("fr", "a1i", "fr0", f"|- ( {CG} -> {f1} : {XY} --> {base} )"),
            ("co0", "fcompt", "", f"|- ( ( {f1} : {XY} --> {base} /\\ "
             f"{inj} : {dom} --> {XY} ) -> ( {f1} o. {inj} ) = "
             f"( y e. {dom} |-> ( {f1} ` ( {inj} ` y ) ) ) )"),
            ("co", "syl2anc", "fr fi co0"),
            ("yy", "simpr", "", f"|- ( {cy} -> y e. {dom} )"),
            ("zy", "adantr", "zc", f"|- ( {cy} -> {z} e. {zb} )"),
            ("idd", "eqidd", "", f"|- ( {cy} -> {inj} = {inj} )"),
            ("hq", "simpr", "", f"|- ( ( {cy} /\\ x = y ) -> x = y )"),
            ("hp", "opeq1d" if left else "opeq2d", "hq",
             f"|- ( ( {cy} /\\ x = y ) -> {pair('x')} = {pair('y')} )"),
            ("he", "opex", "", f"|- {pair('y')} e. _V"),
            ("hv", "a1i", "he", f"|- ( {cy} -> {pair('y')} e. _V )"),
            ("v1", "fvmptd", "idd hp yy hv",
             f"|- ( {cy} -> ( {inj} ` y ) = {pair('y')} )"),
            ("v2", "fveq2d", "v1", f"|- ( {cy} -> ( {f1} ` ( {inj} ` y ) ) "
             f"= ( {f1} ` {pair('y')} ) )"),
            ("py", "opelxpd", "yy zy" if left else "zy yy",
             f"|- ( {cy} -> {pair('y')} e. {XY} )"),
            ("v30", "fvres", "", f"|- ( {pair('y')} e. {XY} -> "
             f"( {f1} ` {pair('y')} ) = ( {proj} ` {pair('y')} ) )"),
            ("v3", "syl", "py v30"),
            ("v40", opg, "", f"|- ( ( {a} e. _V /\\ {b} e. _V ) -> "
             f"( {proj} ` {pair('y')} ) = {val} )"),
            ("yv", "elexd", "yy"),
            ("zv", "elexd", "zy"),
            ("v4", "syl2anc", ("yv zv" if left else "zv yv") + " v40"),
            ("v5", "eqtrd", "v2 v3"),
            ("v6", "eqtrd", "v5 v4"),
            ("m", "mpteq2dva", "v6"),
            ("e", "eqtrd", "co m"),
            tgt,
            ("qed", "eqtr4di", "e tg"),
        ],
    )


xpsfstinl = projinj("xpsfstinl", "MonoidHom.fst__comp__inl", "1st", True)
xpssndinl = projinj("xpssndinl", "MonoidHom.snd__comp__inl", "2nd", True)
xpsfstinr = projinj("xpsfstinr", "MonoidHom.fst__comp__inr", "1st", False)
xpssndinr = projinj("xpssndinr", "MonoidHom.snd__comp__inr", "2nd", False)

FG = "( F e. ( R GrpHom K ) /\\ G e. ( S GrpHom L ) )"
F1 = f"( 1st |` {XY} )"
F2 = f"( 2nd |` {XY} )"
BT = "( Base ` T )"
M0 = (f"( x e. {BT} |-> <. ( ( F o. {F1} ) ` x ) , "
      f"( ( G o. {F2} ) ` x ) >. )")
M = f"( x e. {XY} |-> <. ( F ` ( 1st ` x ) ) , ( G ` ( 2nd ` x ) ) >. )"
CX = f"( {FG} /\\ x e. {BT} )"
xpsmapghm = dict(
    label="xpsmapghm", lean=None, module=PROD,
    text="Two group homomorphisms combine into a group homomorphism between "
    "the binary products, acting on each component.  This ports the "
    "construction \"MonoidHom.prodMap\" in Lean's Mathlib (" + PROD + "), "
    "using \"MonoidHom.prodMap__def\".  Compare ~ xpsprdghm .",
    hyps=[HT, HX, HY, ("u", "|- U = ( K Xs. L )")],
    concl=f"|- ( {FG} -> {M} e. ( T GrpHom U ) )",
    dvlines=dvs(("x",), ("F", "G", "K", "L", "R", "S", "T", "U", "X", "Y")),
    steps=[
        ("fh", "simpl", "", f"|- ( {FG} -> F e. ( R GrpHom K ) )"),
        ("gh", "simpr", "", f"|- ( {FG} -> G e. ( S GrpHom L ) )"),
        ("rg0", "ghmgrp1", "", "|- ( F e. ( R GrpHom K ) -> R e. Grp )"),
        ("rg", "syl", "fh rg0"),
        ("sg0", "ghmgrp1", "", "|- ( G e. ( S GrpHom L ) -> S e. Grp )"),
        ("sg", "syl", "gh sg0"),
        ("p10", "xpsfstghm", "t x y",
         f"|- ( {CG} -> {F1} e. ( T GrpHom R ) )"),
        ("p1", "syl2anc", "rg sg p10"),
        ("p20", "xpssndghm", "t x y",
         f"|- ( {CG} -> {F2} e. ( T GrpHom S ) )"),
        ("p2", "syl2anc", "rg sg p20"),
        ("c10", "ghmco", "", f"|- ( ( F e. ( R GrpHom K ) /\\ "
         f"{F1} e. ( T GrpHom R ) ) -> ( F o. {F1} ) e. ( T GrpHom K ) )"),
        ("c1", "syl2anc", "fh p1 c10"),
        ("c20", "ghmco", "", f"|- ( ( G e. ( S GrpHom L ) /\\ "
         f"{F2} e. ( T GrpHom S ) ) -> ( G o. {F2} ) e. ( T GrpHom L ) )"),
        ("c2", "syl2anc", "gh p2 c20"),
        eqid("bk", "( Base ` K )"),
        eqid("bl", "( Base ` L )"),
        eqid("bt", BT),
        ("h0", "xpsprdghm", "u bk bl bt",
         f"|- ( ( ( F o. {F1} ) e. ( T GrpHom K ) /\\ ( G o. {F2} ) e. "
         f"( T GrpHom L ) ) -> {M0} e. ( T GrpHom U ) )"),
        ("h", "syl2anc", "c1 c2 h0"),
        ("bs", "xpsbas", "t x y rg sg", f"|- ( {FG} -> {XY} = {BT} )"),
        ("bs2", "eqcomd", "bs"),
        ("bx", "adantr", "bs", f"|- ( {CX} -> {XY} = {BT} )"),
        ("xb", "simpr", "", f"|- ( {CX} -> x e. {BT} )"),
        ("xx", "eleqtrrd", "xb bx"),
        ("r10", "f1stres", "", f"|- {F1} : {XY} --> X"),
        ("r1", "a1i", "r10", f"|- ( {CX} -> {F1} : {XY} --> X )"),
        ("k10", "fvco3", "", f"|- ( ( {F1} : {XY} --> X /\\ x e. {XY} ) -> "
         f"( ( F o. {F1} ) ` x ) = ( F ` ( {F1} ` x ) ) )"),
        ("k1", "syl2anc", "r1 xx k10"),
        ("k20", "fvres", "", f"|- ( x e. {XY} -> ( {F1} ` x ) = "
         "( 1st ` x ) )"),
        ("k2", "syl", "xx k20"),
        ("k3", "fveq2d", "k2", f"|- ( {CX} -> ( F ` ( {F1} ` x ) ) = "
         "( F ` ( 1st ` x ) ) )"),
        ("k4", "eqtrd", "k1 k3"),
        ("r20", "f2ndres", "", f"|- {F2} : {XY} --> Y"),
        ("r2", "a1i", "r20", f"|- ( {CX} -> {F2} : {XY} --> Y )"),
        ("l10", "fvco3", "", f"|- ( ( {F2} : {XY} --> Y /\\ x e. {XY} ) -> "
         f"( ( G o. {F2} ) ` x ) = ( G ` ( {F2} ` x ) ) )"),
        ("l1", "syl2anc", "r2 xx l10"),
        ("l20", "fvres", "", f"|- ( x e. {XY} -> ( {F2} ` x ) = "
         "( 2nd ` x ) )"),
        ("l2", "syl", "xx l20"),
        ("l3", "fveq2d", "l2", f"|- ( {CX} -> ( G ` ( {F2} ` x ) ) = "
         "( G ` ( 2nd ` x ) ) )"),
        ("l4", "eqtrd", "l1 l3"),
        ("o", "opeq12d", "k4 l4"),
        ("me", "mpteq12dva", "bs2 o", f"|- ( {FG} -> {M0} = {M} )"),
        ("qed", "eqeltrrd", "me h"),
    ],
)

ALL = [xpsfstinl, xpssndinl, xpsfstinr, xpssndinr, xpsmapghm]
