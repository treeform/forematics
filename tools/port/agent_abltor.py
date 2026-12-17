"""Finite order of commuting elements, of multiples and of images, the order
of a sum against the lcm of the orders, and pointwise negation and
difference of homomorphisms into an Abelian group.

Mathlib's ` IsOfFinOrder x ` is written ` ( O ` A ) e. NN ` , and
` Commute a b ` is the hypothesis ` ( A .+ B ) = ( B .+ A ) ` .
"""
AUTHOR = "opus"
OOE = "Mathlib.GroupTheory.OrderOfElement"
HOM = "Mathlib.Algebra.Group.Hom.Basic"
NAMES = {
    "b": "|- X = ( Base ` G )",
    "o": "|- O = ( od ` G )",
    "t": "|- .x. = ( .g ` G )",
    "z": "|- .0. = ( 0g ` G )",
    "p": "|- .+ = ( +g ` G )",
    "q": "|- P = ( od ` H )",
    "y": "|- Y = ( Base ` H )",
}
OA, OB = "( O ` A )", "( O ` B )"
AB = "( A .+ B )"
OAB = f"( O ` {AB} )"
TG, ZG = "( .g ` G )", "( 0g ` G )"
IV = "( invg ` G )"


def thm(label, lean, module, text, hyps, concl, steps, dv=None):
    """Packs one theorem with hypotheses named by single letters."""
    out = dict(
        label=label, lean=lean, module=module, text=text,
        hyps=[(c, NAMES[c]) for c in hyps], concl=concl, steps=steps,
    )
    if dv:
        out["dvlines"] = dv
    return out


def eqid(name, cls):
    """Returns an ` eqid ` step for a class."""
    return (name, "eqid", "", f"|- {cls} = {cls}")


def dvs(bound, names):
    """Returns distinct variable lines for bound variables."""
    lines = [f"$d {' '.join(bound)} {v} $." for v in names]
    if len(bound) > 1:
        lines.append(f"$d {' '.join(bound)} $.")
    return lines


def posit(ctx, m, k, ms, ks, ds):
    """Steps proving ` ( ctx -> m e. NN ) ` from ` m e. NN0 ` (step ms),
    ` k e. NN ` (step ks) and ` m || k ` (step ds); the last is pqed."""
    return [
        ("pe1", "breq1", "", f"|- ( {m} = 0 -> ( {m} || {k} <-> "
         f"0 || {k} ) )"),
        ("pe2", "syl5ibcom", f"{ds} pe1"),
        ("pkz", "nnzd", ks),
        ("pe3", "0dvds", "", f"|- ( {k} e. ZZ -> ( 0 || {k} <-> "
         f"{k} = 0 ) )"),
        ("pe4", "syl", "pkz pe3"),
        ("pe5", "sylibd", "pe2 pe4"),
        ("pe6", "necon3d", "pe5"),
        ("pkn", "nnne0d", ks),
        ("pe7", "mpd", "pkn pe6"),
        ("pe8", "elnnne0", "", f"|- ( {m} e. NN <-> ( {m} e. NN0 /\\ "
         f"{m} =/= 0 ) )"),
        ("pqed", "sylanbrc", f"{ms} pe7 pe8"),
    ]


# IsOfFinOrder.mono.
PC = "( P ` C )"
MO = f"( C e. Y /\\ {OA} e. NN /\\ {PC} || {OA} )"
odnndvds = thm(
    "odnndvds", "IsOfFinOrder.mono", OOE,
    "An element whose order divides the order of an element of finite "
    "order has finite order.  Finite order is written as a positive order.",
    "oyq", f"|- ( {MO} -> {PC} e. NN )",
    [
        ("c", "simp1", "", f"|- ( {MO} -> C e. Y )"),
        ("m0", "odcl", "y q", f"|- ( C e. Y -> {PC} e. NN0 )"),
        ("m", "syl", "c m0"),
        ("k", "simp2", "", f"|- ( {MO} -> {OA} e. NN )"),
        ("d", "simp3", "", f"|- ( {MO} -> {PC} || {OA} )"),
    ] + posit(MO, PC, OA, "m", "k", "d"),
)

# IsOfFinOrder.pow.
NA = "( N .x. A )"
ONA = f"( O ` {NA} )"


def powthm(label, lean, grp, num, clref, dvref, text):
    """Builds the finite order of a multiple, for monoids or groups."""
    c = f"( ( G e. {grp} /\\ A e. X /\\ N e. {num} ) /\\ {OA} e. NN )"
    return thm(
        label, lean, OOE, text, "bot", f"|- ( {c} -> {ONA} e. NN )",
        [
            ("g", "simpl1", "", f"|- ( {c} -> G e. {grp} )"),
            ("a", "simpl2", "", f"|- ( {c} -> A e. X )"),
            ("n", "simpl3", "", f"|- ( {c} -> N e. {num} )"),
            ("k", "simpr", "", f"|- ( {c} -> {OA} e. NN )"),
            ("c0", clref, "b t", f"|- ( ( G e. {grp} /\\ N e. {num} /\\ "
             f"A e. X ) -> {NA} e. X )"),
            ("cl", "syl3anc", "g n a c0"),
            ("d0", dvref, "b o t", f"|- ( ( G e. {grp} /\\ A e. X /\\ "
             f"N e. {num} ) -> {ONA} || {OA} )"),
            ("d", "adantr", "d0", f"|- ( {c} -> {ONA} || {OA} )"),
            ("q0", "odnndvds", "o b o", f"|- ( ( {NA} e. X /\\ {OA} e. NN "
             f"/\\ {ONA} || {OA} ) -> {ONA} e. NN )"),
            ("qed", "syl3anc", "cl k d q0"),
        ],
    )


odnnmulg = powthm(
    "odnnmulg", "IsOfFinOrder.pow", "Mnd", "NN0", "mulgnn0cl", "mndodmulg2",
    "A multiple of an element of finite order of a monoid has finite order.  "
    "Compare ~ mndodmulg2 .")
odnnmulgz = powthm(
    "odnnmulgz", "IsOfFinOrder.zpow", "Grp", "ZZ", "mulgcl", "odmulg2",
    "An integer multiple of an element of finite order of a group has "
    "finite order.  Compare ~ odmulg2 .")

# MonoidHom.isOfFinOrder.
YB = "( Base ` H )"
FA = "( F ` A )"
PF = f"( P ` {FA} )"
HC = f"( F e. ( G MndHom H ) /\\ A e. X /\\ {OA} e. NN )"
odnnmhm = thm(
    "odnnmhm", "MonoidHom.isOfFinOrder", OOE,
    "The image of an element of finite order under a monoid homomorphism "
    "has finite order.  Compare ~ odmhmdvds .",
    "boq", f"|- ( {HC} -> {PF} e. NN )",
    [
        ("f", "simp1", "", f"|- ( {HC} -> F e. ( G MndHom H ) )"),
        ("a", "simp2", "", f"|- ( {HC} -> A e. X )"),
        ("k", "simp3", "", f"|- ( {HC} -> {OA} e. NN )"),
        eqid("yb", YB),
        ("ff0", "mhmf", "b yb", f"|- ( F e. ( G MndHom H ) -> "
         f"F : X --> {YB} )"),
        ("ff", "syl", "f ff0"),
        ("fa0", "ffvelcdm", "", f"|- ( ( F : X --> {YB} /\\ A e. X ) -> "
         f"{FA} e. {YB} )"),
        ("fa", "syl2anc", "ff a fa0"),
        ("d0", "odmhmdvds", "b o q", f"|- ( ( F e. ( G MndHom H ) /\\ "
         f"A e. X ) -> {PF} || {OA} )"),
        ("d", "syl2anc", "f a d0"),
        ("q0", "odnndvds", "o yb q", f"|- ( ( {FA} e. {YB} /\\ {OA} e. NN "
         f"/\\ {PF} || {OA} ) -> {PF} e. NN )"),
        ("qed", "syl3anc", "fa k d q0"),
    ],
)

# Commute.orderOf_mul_dvd_lcm.
CM = f"( ( G e. Mnd /\\ A e. X /\\ B e. X ) /\\ {AB} = ( B .+ A ) )"
L = f"( {OA} lcm {OB} )"


def basics(c, grp):
    """Steps for the parts of a context ` ( ( G e. grp /\\ A e. X /\\
    B e. X ) /\\ comm ) ` and the integer orders of ` A ` and ` B ` ."""
    return [
        ("ga", "simpl1", "", f"|- ( {c} -> G e. {grp} )"),
        ("xa", "simpl2", "", f"|- ( {c} -> A e. X )"),
        ("xb", "simpl3", "", f"|- ( {c} -> B e. X )"),
        ("cm", "simpr", "", f"|- ( {c} -> {AB} = ( B .+ A ) )"),
        ("oa0", "odcl", "b o", f"|- ( A e. X -> {OA} e. NN0 )"),
        ("oa", "syl", "xa oa0"),
        ("oaz", "nn0zd", "oa"),
        ("ob0", "odcl", "b o", f"|- ( B e. X -> {OB} e. NN0 )"),
        ("ob", "syl", "xb ob0"),
        ("obz", "nn0zd", "ob"),
    ]


def anni(tag, e):
    """Steps proving ` ( L .x. e ) = .0. ` from ` ( O ` e ) || L ` ."""
    return [
        (tag + "0", "oddvdsnn0", "b o tg zg", f"|- ( ( G e. Mnd /\\ {e} e. X "
         f"/\\ {L} e. NN0 ) -> ( ( O ` {e} ) || {L} <-> ( {L} {TG} {e} ) = "
         f"{ZG} ) )"),
    ]


odaddlcm = thm(
    "odaddlcm", "Commute.orderOf__mul__dvd__lcm", OOE,
    "The order of a sum of two commuting elements of a monoid divides the "
    "least common multiple of their orders.  Compare ~ odadd1 , which is "
    "stated for Abelian groups.",
    "bop", f"|- ( {CM} -> {OAB} || {L} )",
    basics(CM, "Mnd") + [
        ("l0", "lcmcl", "", f"|- ( ( {OA} e. ZZ /\\ {OB} e. ZZ ) -> "
         f"{L} e. NN0 )"),
        ("l", "syl2anc", "oaz obz l0"),
        ("dl0", "dvdslcm", "", f"|- ( ( {OA} e. ZZ /\\ {OB} e. ZZ ) -> "
         f"( {OA} || {L} /\\ {OB} || {L} ) )"),
        ("dl", "syl2anc", "oaz obz dl0"),
        ("da", "simpld", "dl"),
        ("db", "simprd", "dl"),
        eqid("tg", TG), eqid("zg", ZG),
    ] + anni("ea", "A") + [
        ("ea1", "syl3anc", "ga xa l ea0"),
        ("ea", "mpbid", "da ea1"),
    ] + anni("eb", "B") + [
        ("eb1", "syl3anc", "ga xb l eb0"),
        ("eb", "mpbid", "db eb1"),
        ("di0", "mndmulgdi", "b tg p", f"|- ( ( G e. Mnd /\\ ( {L} e. NN0 /\\ "
         f"A e. X /\\ B e. X ) /\\ {AB} = ( B .+ A ) ) -> ( {L} {TG} {AB} ) "
         f"= ( ( {L} {TG} A ) .+ ( {L} {TG} B ) ) )"),
        ("di", "syl131anc", "ga l xa xb cm di0"),
        ("s", "oveq12d", "ea eb", f"|- ( {CM} -> ( ( {L} {TG} A ) .+ "
         f"( {L} {TG} B ) ) = ( {ZG} .+ {ZG} ) )"),
        ("zc0", "mndidcl", "b zg", f"|- ( G e. Mnd -> {ZG} e. X )"),
        ("zc", "syl", "ga zc0"),
        ("zz0", "mndlid", "b p zg", f"|- ( ( G e. Mnd /\\ {ZG} e. X ) -> "
         f"( {ZG} .+ {ZG} ) = {ZG} )"),
        ("zz", "syl2anc", "ga zc zz0"),
        ("e3", "3eqtrd", "di s zz"),
        ("ab0", "mndcl", "b p", f"|- ( ( G e. Mnd /\\ A e. X /\\ B e. X ) -> "
         f"{AB} e. X )"),
        ("ab", "adantr", "ab0", f"|- ( {CM} -> {AB} e. X )"),
    ] + anni("q", AB) + [
        ("q1", "syl3anc", "ga ab l q0"),
        ("qed", "mpbird", "e3 q1"),
    ],
)

# Commute.orderOf_mul_dvd_mul_orderOf.
PR = f"( {OA} x. {OB} )"
odaddmul = thm(
    "odaddmul", "Commute.orderOf__mul__dvd__mul__orderOf", OOE,
    "The order of a sum of two commuting elements of a monoid divides the "
    "product of their orders.",
    "bop", f"|- ( {CM} -> {OAB} || {PR} )",
    basics(CM, "Mnd") + [
        ("t5", "odaddlcm", "b o p", f"|- ( {CM} -> {OAB} || {L} )"),
        ("pr", "zmulcld", "oaz obz"),
        ("l0", "lcmcl", "", f"|- ( ( {OA} e. ZZ /\\ {OB} e. ZZ ) -> "
         f"{L} e. NN0 )"),
        ("l", "syl2anc", "oaz obz l0"),
        ("lz", "nn0zd", "l"),
        ("ab0", "mndcl", "b p", f"|- ( ( G e. Mnd /\\ A e. X /\\ B e. X ) -> "
         f"{AB} e. X )"),
        ("ab", "adantr", "ab0", f"|- ( {CM} -> {AB} e. X )"),
        ("abo0", "odcl", "b o", f"|- ( {AB} e. X -> {OAB} e. NN0 )"),
        ("abo", "syl", "ab abo0"),
        ("aboz", "nn0zd", "abo"),
        ("m10", "dvdsmul1", "", f"|- ( ( {OA} e. ZZ /\\ {OB} e. ZZ ) -> "
         f"{OA} || {PR} )"),
        ("m1", "syl2anc", "oaz obz m10"),
        ("m20", "dvdsmul2", "", f"|- ( ( {OA} e. ZZ /\\ {OB} e. ZZ ) -> "
         f"{OB} || {PR} )"),
        ("m2", "syl2anc", "oaz obz m20"),
        ("lc0", "lcmdvds", "", f"|- ( ( {PR} e. ZZ /\\ {OA} e. ZZ /\\ "
         f"{OB} e. ZZ ) -> ( ( {OA} || {PR} /\\ {OB} || {PR} ) -> "
         f"{L} || {PR} ) )"),
        ("lc1", "syl3anc", "pr oaz obz lc0"),
        ("lc", "mp2and", "m1 m2 lc1"),
        ("tr0", "dvdstr", "", f"|- ( ( {OAB} e. ZZ /\\ {L} e. ZZ /\\ "
         f"{PR} e. ZZ ) -> ( ( {OAB} || {L} /\\ {L} || {PR} ) -> "
         f"{OAB} || {PR} ) )"),
        ("tr1", "syl3anc", "aboz lz pr tr0"),
        ("qed", "mp2and", "t5 lc tr1"),
    ],
)

# Commute.isOfFinOrder_mul.
FIN = f"( {OA} e. NN /\\ {OB} e. NN )"
C7 = f"( {CM} /\\ {FIN} )"
odaddnn = thm(
    "odaddnn", "Commute.isOfFinOrder__mul", OOE,
    "The sum of two commuting elements of finite order of a monoid has "
    "finite order.  Compare ~ torsubg .",
    "bop", f"|- ( {C7} -> {OAB} e. NN )",
    [
        ("c", "simpl", "", f"|- ( {C7} -> {CM} )"),
        ("t6", "odaddmul", "b o p", f"|- ( {CM} -> {OAB} || {PR} )"),
        ("d", "syl", "c t6"),
        ("ka", "simprl", "", f"|- ( {C7} -> {OA} e. NN )"),
        ("kb", "simprr", "", f"|- ( {C7} -> {OB} e. NN )"),
        ("k", "nnmulcld", "ka kb"),
        ("ab0", "mndcl", "b p", f"|- ( ( G e. Mnd /\\ A e. X /\\ B e. X ) -> "
         f"{AB} e. X )"),
        ("ab1", "adantr", "ab0", f"|- ( {CM} -> {AB} e. X )"),
        ("ab", "syl", "c ab1"),
        ("m0", "odcl", "b o", f"|- ( {AB} e. X -> {OAB} e. NN0 )"),
        ("m", "syl", "ab m0"),
    ] + posit(C7, OAB, PR, "m", "k", "d"),
)

# IsOfFinOrder.mul.
C8 = f"( ( G e. CMnd /\\ A e. X /\\ B e. X ) /\\ {FIN} )"
odcmnaddnn = thm(
    "odcmnaddnn", "IsOfFinOrder.mul", OOE,
    "The sum of two elements of finite order of a commutative monoid has "
    "finite order.  Compare ~ odaddnn .",
    "bop", f"|- ( {C8} -> {OAB} e. NN )",
    [
        ("g0", "simpl1", "", f"|- ( {C8} -> G e. CMnd )"),
        ("gm0", "cmnmnd", "", "|- ( G e. CMnd -> G e. Mnd )"),
        ("gm", "syl", "g0 gm0"),
        ("xa", "simpl2", "", f"|- ( {C8} -> A e. X )"),
        ("xb", "simpl3", "", f"|- ( {C8} -> B e. X )"),
        ("cm0", "cmncom", "b p", f"|- ( ( G e. CMnd /\\ A e. X /\\ "
         f"B e. X ) -> {AB} = ( B .+ A ) )"),
        ("cm", "syl3anc", "g0 xa xb cm0"),
        ("k", "simpr", "", f"|- ( {C8} -> {FIN} )"),
        ("j3", "3jca", "gm xa xb"),
        ("jc", "jca", "j3 cm"),
        ("jj", "jca", "jc k"),
        ("t7", "odaddnn", "b o p", f"|- ( {C7} -> {OAB} e. NN )"),
        ("qed", "syl", "jj t7"),
    ],
)

# Commute.orderOf_dvd_lcm_mul, stated for groups.
C9 = f"( ( G e. Grp /\\ A e. X /\\ B e. X ) /\\ {AB} = ( B .+ A ) )"
NA1 = f"( {IV} ` A )"
U = f"( {AB} .+ {NA1} )"
odlcmadd = thm(
    "odlcmadd", "Commute.orderOf__dvd__lcm__mul", OOE,
    "The order of the second of two commuting elements of a group divides "
    "the least common multiple of the orders of the first and of the sum.  "
    "Mathlib states this for monoids.",
    "bop", f"|- ( {C9} -> {OB} || ( {OA} lcm {OAB} ) )",
    basics(C9, "Grp") + [
        ("gm0", "grpmnd", "", "|- ( G e. Grp -> G e. Mnd )"),
        ("gm", "syl", "ga gm0"),
        eqid("iv", IV),
        ("ab0", "grpcl", "b p", f"|- ( ( G e. Grp /\\ A e. X /\\ B e. X ) -> "
         f"{AB} e. X )"),
        ("ab", "syl3anc", "ga xa xb ab0"),
        ("ia0", "grpinvcl", "b iv", f"|- ( ( G e. Grp /\\ A e. X ) -> "
         f"{NA1} e. X )"),
        ("ia", "syl2anc", "ga xa ia0"),
        ("xab", "jca", "xa xb"),
        ("c10", "grpcomcan1", "b p iv", f"|- ( ( G e. Grp /\\ ( A e. X /\\ "
         f"B e. X ) /\\ {AB} = ( B .+ A ) ) -> {U} = B )"),
        ("c1", "syl3anc", "ga xab cm c10"),
        ("c40", "grpcomcan4", "b p iv", f"|- ( ( G e. Grp /\\ ( A e. X /\\ "
         f"B e. X ) /\\ {AB} = ( B .+ A ) ) -> ( {NA1} .+ ( B .+ A ) ) "
         "= B )"),
        ("c4", "syl3anc", "ga xab cm c40"),
        ("c5", "oveq2d", "cm", f"|- ( {C9} -> ( {NA1} .+ {AB} ) = "
         f"( {NA1} .+ ( B .+ A ) ) )"),
        ("c6", "eqtrd", "c5 c4"),
        ("cuv", "eqtr4d", "c1 c6"),
        ("t50", "odaddlcm", "b o p", f"|- ( ( ( G e. Mnd /\\ {AB} e. X /\\ "
         f"{NA1} e. X ) /\\ {U} = ( {NA1} .+ {AB} ) ) -> ( O ` {U} ) || "
         f"( {OAB} lcm ( O ` {NA1} ) ) )"),
        ("j3", "3jca", "gm ab ia"),
        ("jj", "jca", "j3 cuv"),
        ("t5", "syl", "jj t50"),
        ("f1", "fveq2d", "c1", f"|- ( {C9} -> ( O ` {U} ) = {OB} )"),
        ("oi0", "odinv", "o iv b", f"|- ( ( G e. Grp /\\ A e. X ) -> "
         f"( O ` {NA1} ) = {OA} )"),
        ("oi", "syl2anc", "ga xa oi0"),
        ("l1", "oveq2d", "oi", f"|- ( {C9} -> ( {OAB} lcm ( O ` {NA1} ) ) "
         f"= ( {OAB} lcm {OA} ) )"),
        ("abo0", "odcl", "b o", f"|- ( {AB} e. X -> {OAB} e. NN0 )"),
        ("abo", "syl", "ab abo0"),
        ("aboz", "nn0zd", "abo"),
        ("lc0", "lcmcom", "", f"|- ( ( {OAB} e. ZZ /\\ {OA} e. ZZ ) -> "
         f"( {OAB} lcm {OA} ) = ( {OA} lcm {OAB} ) )"),
        ("lc", "syl2anc", "aboz oaz lc0"),
        ("l2", "eqtrd", "l1 lc"),
        ("t2", "breqtrd", "t5 l2"),
        ("qed", "eqbrtrrd", "f1 t2"),
    ],
)

# isOfFinOrder_iff_pow_eq_one.
ALLY = "A. y e. NN ( y .x. A ) =/= .0."
EXY = "E. y e. NN ( y .x. A ) = .0."
DVY = dvs(("y",), ("A", "G", "O", "X", ".x.", ".0."))
odnnrex = thm(
    "odnnrex", "isOfFinOrder__iff__pow__eq__one", OOE,
    "An element has finite order exactly when some positive multiple of it "
    "is the identity.  Compare ~ odeq0 .",
    "botz", f"|- ( A e. X -> ( {OA} e. NN <-> {EXY} ) )",
    [
        ("a", "odeq0", "b o t z", f"|- ( A e. X -> ( {OA} = 0 <-> "
         f"{ALLY} ) )"),
        ("a1", "necon3abid", "a"),
        ("r1", "nne", "", "|- ( -. ( y .x. A ) =/= .0. <-> "
         "( y .x. A ) = .0. )"),
        ("r2", "rexbii", "r1", "|- ( E. y e. NN -. ( y .x. A ) =/= .0. <-> "
         f"{EXY} )"),
        ("r3", "rexnal", "", "|- ( E. y e. NN -. ( y .x. A ) =/= .0. <-> "
         f"-. {ALLY} )"),
        ("r4", "bitr3i", "r3 r2"),
        ("c", "bitrdi", "a1 r4"),
        ("d", "odcl", "b o", f"|- ( A e. X -> {OA} e. NN0 )"),
        ("e", "elnnne0", "", f"|- ( {OA} e. NN <-> ( {OA} e. NN0 /\\ "
         f"{OA} =/= 0 ) )"),
        ("e1", "baib", "e"),
        ("e2", "syl", "d e1"),
        ("qed", "bitrd", "e2 c"),
    ],
    DVY,
)

# isOfFinOrder_iff_zpow_eq_one.
EXZ = "E. y e. ZZ ( y =/= 0 /\\ ( y .x. A ) = .0. )"
PG = "( G e. Grp /\\ A e. X )"
QG = f"( {PG} /\\ {OA} e. NN )"
ODA = f"( {OA} =/= 0 /\\ ( {OA} .x. A ) = .0. )"
odnnrexz = thm(
    "odnnrexz", "isOfFinOrder__iff__zpow__eq__one", OOE,
    "An element of a group has finite order exactly when some nonzero "
    "integer multiple of it is the identity.  Compare ~ odnnrex .",
    "botz", f"|- ( {PG} -> ( {OA} e. NN <-> {EXZ} ) )",
    [
        ("k", "simpr", "", f"|- ( {QG} -> {OA} e. NN )"),
        ("kz", "nnzd", "k"),
        ("kn", "nnne0d", "k"),
        ("xa", "simplr", "", f"|- ( {QG} -> A e. X )"),
        ("i0", "odid", "b o t z", f"|- ( A e. X -> ( {OA} .x. A ) = .0. )"),
        ("i", "syl", "xa i0"),
        ("ka", "jca", "kn i"),
        ("s1", "neeq1", "", f"|- ( y = {OA} -> ( y =/= 0 <-> "
         f"{OA} =/= 0 ) )"),
        ("s2", "oveq1", "", f"|- ( y = {OA} -> ( y .x. A ) = "
         f"( {OA} .x. A ) )"),
        ("s3", "eqeq1d", "s2", f"|- ( y = {OA} -> ( ( y .x. A ) = .0. <-> "
         f"( {OA} .x. A ) = .0. ) )"),
        ("s4", "anbi12d", "s1 s3"),
        ("rs", "rspcev", "s4", f"|- ( ( {OA} e. ZZ /\\ {ODA} ) -> {EXZ} )"),
        ("fw0", "syl2anc", "kz ka rs"),
        ("fw", "ex", "fw0"),
        ("n0", "odnncl", "b o t z", "|- ( ( ( G e. Grp /\\ A e. X /\\ "
         "y e. ZZ ) /\\ ( y =/= 0 /\\ ( y .x. A ) = .0. ) ) -> "
         f"{OA} e. NN )"),
        ("n1", "ex", "n0"),
        ("n2", "3expa", "n1"),
        ("bw", "rexlimdva", "n2"),
        ("qed", "impbid", "fw bw"),
    ],
    DVY,
)

# Inv and Div instances on MonoidHom.
HI = ("i", "|- I = ( invg ` T )")
HM = ("m", "|- .- = ( -g ` N )")
NC = "( T e. Abel /\\ F e. ( S GrpHom T ) )"
ghmneg = dict(
    label="ghmneg", lean=None, module=HOM,
    text="The pointwise negation of a group homomorphism into an Abelian "
    "group is a group homomorphism.  This is the Inv instance on "
    "homomorphisms into a commutative group, see MonoidHom.inv__apply in "
    "Lean's Mathlib.  Compare ~ invghm .",
    hyps=[HI], concl=f"|- ( {NC} -> ( I o. F ) e. ( S GrpHom T ) )",
    steps=[
        eqid("tb", "( Base ` T )"),
        ("v0", "invghm", "tb i", "|- ( T e. Abel <-> "
         "I e. ( T GrpHom T ) )"),
        ("v1", "biimpi", "v0"),
        ("ab", "simpl", "", f"|- ( {NC} -> T e. Abel )"),
        ("v", "syl", "ab v1"),
        ("f", "simpr", "", f"|- ( {NC} -> F e. ( S GrpHom T ) )"),
        ("co", "ghmco", "", "|- ( ( I e. ( T GrpHom T ) /\\ "
         "F e. ( S GrpHom T ) ) -> ( I o. F ) e. ( S GrpHom T ) )"),
        ("qed", "syl2anc", "v f co"),
    ],
)

XM, YN = "( Base ` M )", "( Base ` N )"
PM, PN = "( +g ` M )", "( +g ` N )"
DC = ("( N e. Abel /\\ F e. ( M GrpHom N ) /\\ "
      "G e. ( M GrpHom N ) )")
SF = "( F oF .- G )"
DX = f"( {DC} /\\ ( x e. {XM} /\\ y e. {XM} ) )"
XY = f"( x {PM} y )"


def fv(name, f, a, ctxs, aname):
    """Steps proving ` ( f ` a ) e. YN ` in context DX."""
    return [(name, "ffvelcdm", "", f"|- ( ( {f} : {XM} --> {YN} /\\ "
             f"{a} e. {XM} ) -> ( {f} ` {a} ) e. {YN} )"),
            (name + "s", "syl2anc", f"{ctxs} {aname} {name}")]


def ofv(name, a, aname):
    """Steps proving the value of ` ( F oF .- G ) ` at ` a ` in DX."""
    return [(name, "fnfvof", "", f"|- ( ( ( F Fn {XM} /\\ G Fn {XM} ) /\\ "
             f"( {XM} e. _V /\\ {a} e. {XM} ) ) -> ( {SF} ` {a} ) = "
             f"( ( F ` {a} ) .- ( G ` {a} ) ) )"),
            (name + "s", "syl22anc", f"fnx gnx xvx {aname} {name}")]


def gl(name, f):
    """Steps proving that ` f ` maps sums to sums in DX."""
    return [(name, "ghmlin", "xm pm pn", f"|- ( ( {f} e. ( M GrpHom N ) /\\ "
             f"x e. {XM} /\\ y e. {XM} ) -> ( {f} ` {XY} ) = "
             f"( ( {f} ` x ) {PN} ( {f} ` y ) ) )")]


FX, FY, GX, GY = "( F ` x )", "( F ` y )", "( G ` x )", "( G ` y )"
ghmminusg = dict(
    label="ghmminusg", lean=None, module=HOM,
    text="The pointwise difference of two group homomorphisms into an "
    "Abelian group is a group homomorphism.  This is the Div instance on "
    "homomorphisms into a commutative group, see MonoidHom.div__apply in "
    "Lean's Mathlib.  Compare ~ ghmplusg .",
    hyps=[HM], concl=f"|- ( {DC} -> {SF} e. ( M GrpHom N ) )",
    steps=[
        eqid("xm", XM), eqid("yn", YN), eqid("pm", PM), eqid("pn", PN),
        ("ab", "simp1", "", f"|- ( {DC} -> N e. Abel )"),
        ("f", "simp2", "", f"|- ( {DC} -> F e. ( M GrpHom N ) )"),
        ("g", "simp3", "", f"|- ( {DC} -> G e. ( M GrpHom N ) )"),
        ("sg0", "ghmgrp1", "", "|- ( F e. ( M GrpHom N ) -> M e. Grp )"),
        ("sg", "syl", "f sg0"),
        ("tg0", "ablgrp", "", "|- ( N e. Abel -> N e. Grp )"),
        ("tg", "syl", "ab tg0"),
        ("ff0", "ghmf", "xm yn", f"|- ( F e. ( M GrpHom N ) -> "
         f"F : {XM} --> {YN} )"),
        ("ff", "syl", "f ff0"),
        ("gf0", "ghmf", "xm yn", f"|- ( G e. ( M GrpHom N ) -> "
         f"G : {XM} --> {YN} )"),
        ("gf", "syl", "g gf0"),
        ("cl0", "grpsubcl", "yn m", f"|- ( ( N e. Grp /\\ x e. {YN} /\\ "
         f"y e. {YN} ) -> ( x .- y ) e. {YN} )"),
        ("cl1", "3expb", "cl0"),
        ("cl", "sylan", "tg cl1"),
        ("xv", "fvexd", "", f"|- ( {DC} -> {XM} e. _V )"),
        ("in", "inidm", "", f"|- ( {XM} i^i {XM} ) = {XM}"),
        ("o", "off", "cl ff gf xv xv in"),
        # Linearity, in the context DX.
        ("abx", "adantr", "ab", f"|- ( {DX} -> N e. Abel )"),
        ("fx", "adantr", "f", f"|- ( {DX} -> F e. ( M GrpHom N ) )"),
        ("gx", "adantr", "g", f"|- ( {DX} -> G e. ( M GrpHom N ) )"),
        ("sgx", "adantr", "sg", f"|- ( {DX} -> M e. Grp )"),
        ("ffx", "adantr", "ff", f"|- ( {DX} -> F : {XM} --> {YN} )"),
        ("gfx", "adantr", "gf", f"|- ( {DX} -> G : {XM} --> {YN} )"),
        ("fnx", "ffnd", "ffx"),
        ("gnx", "ffnd", "gfx"),
        ("xvx", "fvexd", "", f"|- ( {DX} -> {XM} e. _V )"),
        ("xx", "simprl", "", f"|- ( {DX} -> x e. {XM} )"),
        ("yy", "simprr", "", f"|- ( {DX} -> y e. {XM} )"),
        ("xy0", "grpcl", "xm pm", f"|- ( ( M e. Grp /\\ x e. {XM} /\\ "
         f"y e. {XM} ) -> {XY} e. {XM} )"),
        ("xy", "syl3anc", "sgx xx yy xy0"),
    ] + ofv("v1", XY, "xy") + gl("lf0", "F") + [
        ("lf", "syl3anc", "fx xx yy lf0"),
    ] + gl("lg0", "G") + [
        ("lg", "syl3anc", "gx xx yy lg0"),
        ("o2", "oveq12d", "lf lg", f"|- ( {DX} -> ( ( F ` {XY} ) .- "
         f"( G ` {XY} ) ) = ( ( {FX} {PN} {FY} ) .- ( {GX} {PN} {GY} ) ) )"),
    ] + fv("fxa", "F", "x", "ffx", "xx") + fv("fya", "F", "y", "ffx", "yy")
    + fv("gxa", "G", "x", "gfx", "xx") + fv("gya", "G", "y", "gfx", "yy")
    + [
        ("s40", "ablsub4", "yn pn m", f"|- ( ( N e. Abel /\\ ( {FX} e. {YN} "
         f"/\\ {FY} e. {YN} ) /\\ ( {GX} e. {YN} /\\ {GY} e. {YN} ) ) -> "
         f"( ( {FX} {PN} {FY} ) .- ( {GX} {PN} {GY} ) ) = "
         f"( ( {FX} .- {GX} ) {PN} ( {FY} .- {GY} ) ) )"),
        ("s4", "syl122anc", "abx fxas fyas gxas gyas s40"),
    ] + ofv("vx", "x", "xx") + ofv("vy", "y", "yy") + [
        ("o3", "oveq12d", "vxs vys", f"|- ( {DX} -> ( ( {SF} ` x ) {PN} "
         f"( {SF} ` y ) ) = ( ( {FX} .- {GX} ) {PN} ( {FY} .- {GY} ) ) )"),
        ("e1", "eqtrd", "v1s o2"),
        ("e2", "eqtrd", "e1 s4"),
        ("lin", "eqtr4d", "e2 o3"),
        ("qed", "isghmd", "xm yn pm pn sg tg o lin"),
    ],
    dvlines=dvs(("x", "y"), ("F", "G", "M", "N", ".-")),
)

ALL = [
    odnndvds, odnnmulg, odnnmulgz, odnnmhm, odaddlcm, odaddmul, odaddnn,
    odcmnaddnn, odlcmadd, odnnrex, odnnrexz, ghmneg, ghmminusg,
]
