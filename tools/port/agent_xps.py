"""Binary products of monoids, from Mathlib's Algebra.Group.Prod."""
AUTHOR = "opus"
PROD = "Mathlib.Algebra.Group.Prod"
HT = ("t", "|- T = ( R Xs. S )")
HX = ("x", "|- X = ( Base ` R )")
HY = ("y", "|- Y = ( Base ` S )")
HR = ("r", "|- ( ph -> R e. Mnd )")
HS = ("s", "|- ( ph -> S e. Mnd )")
HA = ("a", "|- ( ph -> A e. X )")
HB = ("b", "|- ( ph -> B e. Y )")
HC = ("c", "|- ( ph -> C e. X )")
HD = ("d", "|- ( ph -> D e. Y )")
HM = ("m", "|- .x. = ( +g ` R )")
HN = ("n", "|- .X. = ( +g ` S )")
HP = ("p", "|- .xb = ( +g ` T )")
ZR, ZS = "( 0g ` R )", "( 0g ` S )"


def eqid(name, cls):
    """Returns a step proving that a class equals itself."""
    return (name, "eqid", "", f"|- {cls} = {cls}")


def zeros():
    """Returns steps proving that both identities are in the bases."""
    return [
        eqid("zre", ZR),
        eqid("zse", ZS),
        ("zr0", "mndidcl", "x zre", f"|- ( R e. Mnd -> {ZR} e. X )"),
        ("zr", "syl", "r zr0"),
        ("zs0", "mndidcl", "y zse", f"|- ( S e. Mnd -> {ZS} e. Y )"),
        ("zs", "syl", "s zs0"),
    ]


def cl(name, g, base, hyp, u, v, us, vs):
    """Returns steps proving ( u op v ) e. base in the factor g."""
    op = ".x." if g == "R" else ".X."
    return [
        (name + "0", "mndcl", f"{hyp} {'m' if g == 'R' else 'n'}",
         f"|- ( ( {g} e. Mnd /\\ {u} e. {base} /\\ {v} e. {base} ) -> "
         f"( {u} {op} {v} ) e. {base} )"),
        (name, "syl3anc", f"{'r' if g == 'R' else 's'} {us} {vs} {name}0"),
    ]


def add(name, a, b, c, d, steps, ac, bd):
    """Returns an xpsadd step for <. a , b >. .xb <. c , d >."""
    return (name, "xpsadd", f"t x y r s {steps} {ac} {bd} m n p",
            f"|- ( ph -> ( <. {a} , {b} >. .xb <. {c} , {d} >. ) = "
            f"<. ( {a} .x. {c} ) , ( {b} .X. {d} ) >. )")


def lid(name, g, u, us):
    """Returns steps proving ( 0 op u ) = u in the factor g."""
    base, z = ("X", ZR) if g == "R" else ("Y", ZS)
    op = ".x." if g == "R" else ".X."
    h = "x m zre" if g == "R" else "y n zse"
    return [
        (name + "0", "mndlid", h, f"|- ( ( {g} e. Mnd /\\ {u} e. {base} ) "
         f"-> ( {z} {op} {u} ) = {u} )"),
        (name, "syl2anc", f"{'r' if g == 'R' else 's'} {us} {name}0"),
    ]


def rid(name, g, u, us):
    """Returns steps proving ( u op 0 ) = u in the factor g."""
    base, z = ("X", ZR) if g == "R" else ("Y", ZS)
    op = ".x." if g == "R" else ".X."
    h = "x m zre" if g == "R" else "y n zse"
    return [
        (name + "0", "mndrid", h, f"|- ( ( {g} e. Mnd /\\ {u} e. {base} ) "
         f"-> ( {u} {op} {z} ) = {u} )"),
        (name, "syl2anc", f"{'r' if g == 'R' else 's'} {us} {name}0"),
    ]


xps0ladd = dict(
    label="xps0ladd", lean="Prod.one__mk__mul__one__mk", module=PROD,
    text="Adding two pairs whose first components are the identity.",
    hyps=[HT, HX, HY, HR, HS, HB, HD, HM, HN, HP],
    concl=f"|- ( ph -> ( <. {ZR} , B >. .xb <. {ZR} , D >. ) = "
    f"<. {ZR} , ( B .X. D ) >. )",
    steps=zeros() + [
        *cl("zz", "R", "X", "x", ZR, ZR, "zr", "zr"),
        *cl("bd", "S", "Y", "y", "B", "D", "b", "d"),
        add("e", ZR, "B", ZR, "D", "zr b zr d", "zz", "bd"),
        *lid("l", "R", ZR, "zr"),
        ("o", "opeq1d", "l", f"|- ( ph -> <. ( {ZR} .x. {ZR} ) , "
         f"( B .X. D ) >. = <. {ZR} , ( B .X. D ) >. )"),
        ("qed", "eqtrd", "e o"),
    ],
)

xps0radd = dict(
    label="xps0radd", lean="Prod.mk__one__mul__mk__one", module=PROD,
    text="Adding two pairs whose second components are the identity.",
    hyps=[HT, HX, HY, HR, HS, HA, HC, HM, HN, HP],
    concl=f"|- ( ph -> ( <. A , {ZS} >. .xb <. C , {ZS} >. ) = "
    f"<. ( A .x. C ) , {ZS} >. )",
    steps=zeros() + [
        *cl("ac", "R", "X", "x", "A", "C", "a", "c"),
        *cl("zz", "S", "Y", "y", ZS, ZS, "zs", "zs"),
        add("e", "A", ZS, "C", ZS, "a zs c zs", "ac", "zz"),
        *lid("l", "S", ZS, "zs"),
        ("o", "opeq2d", "l", f"|- ( ph -> <. ( A .x. C ) , "
         f"( {ZS} .X. {ZS} ) >. = <. ( A .x. C ) , {ZS} >. )"),
        ("qed", "eqtrd", "e o"),
    ],
)

Z1, Z2 = "( 1st ` Z )", "( 2nd ` Z )"
xpsaddsplit = dict(
    label="xpsaddsplit", lean="Prod.fst__mul__snd", module=PROD,
    text="Every element of a binary product of monoids is the sum of its "
    "first component paired with the identity and the identity paired "
    "with its second component.",
    hyps=[HT, HX, HY, HR, HS, ("z", "|- ( ph -> Z e. ( X X. Y ) )"), HM, HN,
          HP],
    concl=f"|- ( ph -> ( <. {Z1} , {ZS} >. .xb <. {ZR} , {Z2} >. ) = Z )",
    steps=zeros() + [
        ("f0", "xp1st", "", f"|- ( Z e. ( X X. Y ) -> {Z1} e. X )"),
        ("f", "syl", "z f0"),
        ("g0", "xp2nd", "", f"|- ( Z e. ( X X. Y ) -> {Z2} e. Y )"),
        ("g", "syl", "z g0"),
        *rid("l1", "R", Z1, "f"),
        *lid("l2", "S", Z2, "g"),
        ("c1", "eqeltrd", "l1 f", f"|- ( ph -> ( {Z1} .x. {ZR} ) e. X )"),
        ("c2", "eqeltrd", "l2 g", f"|- ( ph -> ( {ZS} .X. {Z2} ) e. Y )"),
        add("e", Z1, ZS, ZR, Z2, "f zs zr g", "c1", "c2"),
        ("o", "opeq12d", "l1 l2"),
        ("e2", "eqtrd", "e o"),
        ("sp0", "1st2nd2", "", f"|- ( Z e. ( X X. Y ) -> Z = <. {Z1} , "
         f"{Z2} >. )"),
        ("sp", "syl", "z sp0"),
        ("qed", "eqtr4d", "e2 sp"),
    ],
)

AB, CD = "<. A , B >.", "<. C , D >."
xpscomm = dict(
    label="xpscomm", lean="Prod.commute__iff", module=PROD,
    text="Two elements of a binary product of monoids commute iff their "
    "components commute.",
    hyps=[HT, HX, HY, HR, HS, HA, HB, HC, HD, HM, HN, HP],
    concl=f"|- ( ph -> ( ( {AB} .xb {CD} ) = ( {CD} .xb {AB} ) <-> "
    "( ( A .x. C ) = ( C .x. A ) /\\ ( B .X. D ) = ( D .X. B ) ) ) )",
    steps=[
        *cl("ac", "R", "X", "x", "A", "C", "a", "c"),
        *cl("bd", "S", "Y", "y", "B", "D", "b", "d"),
        *cl("ca", "R", "X", "x", "C", "A", "c", "a"),
        *cl("db", "S", "Y", "y", "D", "B", "d", "b"),
        add("e1", "A", "B", "C", "D", "a b c d", "ac", "bd"),
        add("e2", "C", "D", "A", "B", "c d a b", "ca", "db"),
        ("e", "eqeq12d", "e1 e2"),
        ("o0", "opthg", "", "|- ( ( ( A .x. C ) e. X /\\ ( B .X. D ) e. Y ) "
         "-> ( <. ( A .x. C ) , ( B .X. D ) >. = <. ( C .x. A ) , "
         "( D .X. B ) >. <-> ( ( A .x. C ) = ( C .x. A ) /\\ "
         "( B .X. D ) = ( D .X. B ) ) ) )"),
        ("o", "syl2anc", "ac bd o0"),
        ("qed", "bitrd", "e o"),
    ],
)

xpsinlinr = dict(
    label="xpsinlinr", lean="MonoidHom.commute__inl__inr", module=PROD,
    text="In a binary product of monoids, an element of the first factor "
    "commutes with an element of the second factor, both embedded with "
    "the identity in the other component.",
    hyps=[HT, HX, HY, HR, HS, HA, HB, HM, HN, HP],
    concl=f"|- ( ph -> ( <. A , {ZS} >. .xb <. {ZR} , B >. ) = "
    f"( <. {ZR} , B >. .xb <. A , {ZS} >. ) )",
    steps=zeros() + [
        *rid("l1", "R", "A", "a"),
        *lid("l2", "S", "B", "b"),
        *lid("l3", "R", "A", "a"),
        *rid("l4", "S", "B", "b"),
        ("c1", "eqeltrd", "l1 a", f"|- ( ph -> ( A .x. {ZR} ) e. X )"),
        ("c2", "eqeltrd", "l2 b", f"|- ( ph -> ( {ZS} .X. B ) e. Y )"),
        ("c3", "eqeltrd", "l3 a", f"|- ( ph -> ( {ZR} .x. A ) e. X )"),
        ("c4", "eqeltrd", "l4 b", f"|- ( ph -> ( B .X. {ZS} ) e. Y )"),
        add("e1", "A", ZS, ZR, "B", "a zs zr b", "c1", "c2"),
        add("e2", ZR, "B", "A", ZS, "zr b a zs", "c3", "c4"),
        ("o1", "opeq12d", "l1 l2"),
        ("o2", "opeq12d", "l3 l4"),
        ("f1", "eqtrd", "e1 o1"),
        ("f2", "eqtrd", "e2 o2"),
        ("qed", "eqtr4d", "f1 f2"),
    ],
)

ALL = [xps0ladd, xps0radd, xpsaddsplit, xpscomm, xpsinlinr]
