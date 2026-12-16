"""Fractional parts of sums and negatives, and reduction modulo products."""
AUTHOR = "opus"
MRING = "Mathlib.Algebra.Order.Floor.Ring"
MMOD = "Mathlib.Data.Int.ModEq"

P = "( A e. RR /\\ B e. RR )"
FA = "( |_ ` A )"
FB = "( |_ ` B )"
FAB = "( |_ ` ( A + B ) )"
MA = "( A mod 1 )"
MB = "( B mod 1 )"
MAB = "( ( A + B ) mod 1 )"
SF = f"( {FA} + {FB} )"
SM = f"( {MA} + {MB} )"
DF = f"( ( A - {FA} ) + ( B - {FB} ) )"


def thm(label, lean, module, text, concl, steps):
    """Packs one closed form theorem."""
    return dict(
        label=label, lean=lean, module=module, text=text, hyps=[],
        concl=concl, steps=steps,
    )


def closed(name, ref, hyps, ctx, stmt):
    """Returns steps applying a closed theorem ` stmt ` in context ` ctx `."""
    via = {1: "syl", 2: "syl2anc", 3: "syl3anc"}[len(hyps.split())]
    return [
        (name + "i", ref, "", f"|- {stmt}"),
        (name, via, f"{hyps} {name}i"),
    ]


def one(ctx):
    """Returns steps giving ` 1 e. RR+ ` and ` 1 e. RR ` in context."""
    return [
        ("rpi", "1rp", ""),
        ("rp", "a1i", "rpi", f"|- ( {ctx} -> 1 e. RR+ )"),
        ("o", "1red", "", f"|- ( {ctx} -> 1 e. RR )"),
    ]


def common():
    """Returns the shared floor and fractional part steps over ` P `."""
    return [
        ("a", "simpl", "", f"|- ( {P} -> A e. RR )"),
        ("b", "simpr", "", f"|- ( {P} -> B e. RR )"),
        ("ab", "readdcld", "a b"),
        ("fa", "flcld", "a"),
        ("fb", "flcld", "b"),
        ("fab", "flcld", "ab"),
        ("rfa", "zred", "fa"),
        ("rfb", "zred", "fb"),
        ("rfab", "zred", "fab"),
        ("s", "readdcld", "rfa rfb"),
        ("ca", "recnd", "a"),
        ("cb", "recnd", "b"),
        ("cfa", "zcnd", "fa"),
        ("cfb", "zcnd", "fb"),
        ("e1", "addsub4d", "ca cb cfa cfb"),
        *closed("e2", "modfrac", "ab", P, "( ( A + B ) e. RR -> "
                f"{MAB} = ( ( A + B ) - {FAB} ) )"),
        *closed("ea", "modfrac", "a", P, f"( A e. RR -> {MA} = "
                f"( A - {FA} ) )"),
        *closed("eb", "modfrac", "b", P, f"( B e. RR -> {MB} = "
                f"( B - {FB} ) )"),
        ("e3", "oveq12d", "ea eb", f"|- ( {P} -> {SM} = {DF} )"),
    ]


fracaddle = thm(
    "fracaddle", "Int.fract__add__le", MRING,
    "The fractional part of a sum is at most the sum of the fractional "
    "parts.  Compare ~ fladdle .",
    f"|- ( {P} -> {MAB} <_ {SM} )",
    [
        *common(),
        ("l1", "fladdle", "", f"|- ( {P} -> {SF} <_ {FAB} )"),
        ("l2", "lesub2d", "s rfab ab"),
        ("l3", "mpbid", "l1 l2"),
        ("l4", "breqtrd", "l3 e1"),
        ("q", "3brtr4d", "l4 e2 e3"),
    ],
)

fracaddlep1 = thm(
    "fracaddlep1", "Int.fract__add__fract__le", MRING,
    "The sum of the fractional parts of two real numbers is at most the "
    "fractional part of their sum plus one.  Compare ~ fladdm1le .",
    f"|- ( {P} -> {SM} <_ ( {MAB} + 1 ) )",
    [
        *common(),
        ("o", "1red", "", f"|- ( {P} -> 1 e. RR )"),
        ("l1", "fladdm1le", "", f"|- ( {P} -> ( {FAB} - 1 ) <_ {SF} )"),
        ("fab1", "resubcld", "rfab o"),
        ("l2", "lesub2d", "fab1 s ab"),
        ("l3", "mpbid", "l1 l2"),
        ("cab", "recnd", "ab"),
        ("cfab", "zcnd", "fab"),
        ("c1", "1cnd", "", f"|- ( {P} -> 1 e. CC )"),
        ("e4", "subsubd", "cab cfab c1"),
        ("e5", "eqtr4d", "e3 e1"),
        ("e6", "oveq1d", "e2", f"|- ( {P} -> ( {MAB} + 1 ) = "
         f"( ( ( A + B ) - {FAB} ) + 1 ) )"),
        ("e7", "eqtr4d", "e6 e4"),
        ("q", "3brtr4d", "l3 e5 e7"),
    ],
)

K = SF
FS = f"( |_ ` {SM} )"
fladdbi = thm(
    "fladdbi", "Int.floor__add__eq__add__iff", MRING,
    "The floor of a sum is the sum of the floors iff the fractional parts "
    "add up to less than one.  Compare ~ fladdle .",
    f"|- ( {P} -> ( {FAB} = {K} <-> {SM} < 1 ) )",
    [
        ("a", "simpl", "", f"|- ( {P} -> A e. RR )"),
        ("b", "simpr", "", f"|- ( {P} -> B e. RR )"),
        *one(P),
        ("ma", "modcld", "a rp"),
        ("mb", "modcld", "b rp"),
        ("sm", "readdcld", "ma mb"),
        ("fa", "flcld", "a"),
        ("fb", "flcld", "b"),
        ("k", "zaddcld", "fa fb"),
        ("cfa", "zcnd", "fa"),
        ("cfb", "zcnd", "fb"),
        ("cma", "recnd", "ma"),
        ("cmb", "recnd", "mb"),
        ("ck", "zcnd", "k"),
        ("csm", "recnd", "sm"),
        *closed("ea", "intfrac", "a", P, f"( A e. RR -> A = "
                f"( {FA} + {MA} ) )"),
        *closed("eb", "intfrac", "b", P, f"( B e. RR -> B = "
                f"( {FB} + {MB} ) )"),
        ("e1", "oveq12d", "ea eb", f"|- ( {P} -> ( A + B ) = "
         f"( ( {FA} + {MA} ) + ( {FB} + {MB} ) ) )"),
        ("e2", "add4d", "cfa cma cfb cmb"),
        ("e3", "addcomd", "ck csm"),
        ("e4", "3eqtrd", "e1 e2 e3"),
        ("e5", "fveq2d", "e4",
         f"|- ( {P} -> {FAB} = ( |_ ` ( {SM} + {K} ) ) )"),
        *closed("e6", "fladdz", "sm k", P, f"( ( {SM} e. RR /\\ {K} e. ZZ ) "
                f"-> ( |_ ` ( {SM} + {K} ) ) = ( {FS} + {K} ) )"),
        ("fs", "flcld", "sm"),
        ("cfs", "zcnd", "fs"),
        ("e7", "addcomd", "cfs ck"),
        ("e8", "3eqtrd", "e5 e6 e7"),
        ("b1", "eqeq1d", "e8", f"|- ( {P} -> ( {FAB} = {K} <-> "
         f"( {K} + {FS} ) = {K} ) )"),
        *closed("b2", "addid0", "ck cfs", P, f"( ( {K} e. CC /\\ {FS} e. CC ) "
                f"-> ( ( {K} + {FS} ) = {K} <-> {FS} = 0 ) )"),
        ("b3", "bitrd", "b1 b2"),
        ("z", "0z", ""),
        ("zz", "a1i", "z", f"|- ( {P} -> 0 e. ZZ )"),
        *closed("b4", "flbi", "sm zz", P, f"( ( {SM} e. RR /\\ 0 e. ZZ ) -> "
                f"( {FS} = 0 <-> ( 0 <_ {SM} /\\ {SM} < ( 0 + 1 ) ) ) )"),
        ("b5", "bitrd", "b3 b4"),
        ("n", "0p1e1", ""),
        ("n2", "breq2i", "n", f"|- ( {SM} < ( 0 + 1 ) <-> {SM} < 1 )"),
        ("n3", "anbi2i", "n2", f"|- ( ( 0 <_ {SM} /\\ {SM} < ( 0 + 1 ) ) "
         f"<-> ( 0 <_ {SM} /\\ {SM} < 1 ) )"),
        ("b6", "bitrdi", "b5 n3"),
        *closed("ga", "modge0", "a rp", P, f"( ( A e. RR /\\ 1 e. RR+ ) -> "
                f"0 <_ {MA} )"),
        *closed("gb", "modge0", "b rp", P, f"( ( B e. RR /\\ 1 e. RR+ ) -> "
                f"0 <_ {MB} )"),
        ("g", "addge0d", "ma mb ga gb"),
        ("b7", "biantrurd", "g", f"|- ( {P} -> ( {SM} < 1 <-> "
         f"( 0 <_ {SM} /\\ {SM} < 1 ) ) )"),
        ("q", "bitr4d", "b6 b7"),
    ],
)

H = f"{MA} = {MB}"
Q = f"( {P} /\\ {H} )"
R = f"( {P} /\\ ( A - B ) e. ZZ )"
fraceqb = thm(
    "fraceqb", "Int.fract__eq__fract", MRING,
    "Two real numbers have the same fractional part iff their difference "
    "is an integer.  Compare ~ mod1eq0b .",
    f"|- ( {P} -> ( {H} <-> ( A - B ) e. ZZ ) )",
    [
        ("fa", "simpll", "", f"|- ( {Q} -> A e. RR )"),
        ("fb", "simplr", "", f"|- ( {Q} -> B e. RR )"),
        ("fh", "simpr", "", f"|- ( {Q} -> {H} )"),
        ("frpi", "1rp", ""),
        ("frp", "a1i", "frpi", f"|- ( {Q} -> 1 e. RR+ )"),
        ("fhb", "eqidd", "", f"|- ( {Q} -> {MB} = {MB} )"),
        ("f1", "modsub12d", "fa fb fb fb frp fh fhb"),
        ("fcb", "recnd", "fb"),
        ("f2", "subidd", "fcb"),
        ("f3", "oveq1d", "f2", f"|- ( {Q} -> ( ( B - B ) mod 1 ) = "
         "( 0 mod 1 ) )"),
        ("f4i", "0mod", "", "|- ( 1 e. RR+ -> ( 0 mod 1 ) = 0 )"),
        ("f4", "syl", "frp f4i"),
        ("f5", "3eqtrd", "f1 f3 f4"),
        ("fs", "resubcld", "fa fb"),
        ("f6i", "mod1eq0b", "", "|- ( ( A - B ) e. RR -> "
         "( ( ( A - B ) mod 1 ) = 0 <-> ( A - B ) e. ZZ ) )"),
        ("f6", "syl", "fs f6i"),
        ("f7", "mpbid", "f5 f6"),
        ("fw", "ex", "f7"),
        ("ga", "simpll", "", f"|- ( {R} -> A e. RR )"),
        ("gb", "simplr", "", f"|- ( {R} -> B e. RR )"),
        ("gz", "simpr", "", f"|- ( {R} -> ( A - B ) e. ZZ )"),
        ("grp", "a1i", "frpi", f"|- ( {R} -> 1 e. RR+ )"),
        ("gs", "resubcld", "ga gb"),
        ("g1", "syl", "gs f6i"),
        ("g2", "mpbird", "gz g1"),
        ("g3", "syl", "grp f4i"),
        ("g4", "eqtr4d", "g2 g3"),
        ("g0", "0red", "", f"|- ( {R} -> 0 e. RR )"),
        ("ghb", "eqidd", "", f"|- ( {R} -> {MB} = {MB} )"),
        ("g5", "modadd12d", "gs g0 gb gb grp g4 ghb"),
        ("gca", "recnd", "ga"),
        ("gcb", "recnd", "gb"),
        ("g6", "npcand", "gca gcb"),
        ("g7", "oveq1d", "g6", f"|- ( {R} -> ( ( ( A - B ) + B ) mod 1 ) = "
         f"{MA} )"),
        ("g8", "addlidd", "gcb"),
        ("g9", "oveq1d", "g8", f"|- ( {R} -> ( ( 0 + B ) mod 1 ) = {MB} )"),
        ("g10", "3eqtr3d", "g5 g7 g9"),
        ("bw", "ex", "g10"),
        ("q", "impbid", "fw bw"),
    ],
)

N = f"( A e. RR /\\ {MA} =/= 0 )"
G = f"( 1 - {MA} )"
fracneg = thm(
    "fracneg", "Int.fract__neg", MRING,
    "The fractional part of the negative of a real number that is not an "
    "integer is one minus its fractional part.  Compare ~ negmod .",
    f"|- ( {N} -> ( -u A mod 1 ) = {G} )",
    [
        ("a", "simpl", "", f"|- ( {N} -> A e. RR )"),
        ("h", "simpr", "", f"|- ( {N} -> {MA} =/= 0 )"),
        *one(N),
        ("f", "modcld", "a rp"),
        ("fa", "flcld", "a"),
        ("cfa", "zcnd", "fa"),
        ("cf", "recnd", "f"),
        ("c1", "1cnd", "", f"|- ( {N} -> 1 e. CC )"),
        *closed("e1", "negmod", "a rp", N, "( ( A e. RR /\\ 1 e. RR+ ) -> "
                "( -u A mod 1 ) = ( ( 1 - A ) mod 1 ) )"),
        *closed("e2", "intfrac", "a", N, f"( A e. RR -> A = "
                f"( {FA} + {MA} ) )"),
        ("e3", "addcomd", "cfa cf"),
        ("e4", "eqtrd", "e2 e3"),
        ("e5", "oveq2d", "e4", f"|- ( {N} -> ( 1 - A ) = "
         f"( 1 - ( {MA} + {FA} ) ) )"),
        ("e6", "subsub4d", "c1 cf cfa"),
        ("e6r", "eqcomd", "e6"),
        ("e7", "mullidd", "cfa"),
        ("e8", "oveq2d", "e7", f"|- ( {N} -> ( {G} - ( 1 x. {FA} ) ) = "
         f"( {G} - {FA} ) )"),
        ("e8r", "eqcomd", "e8"),
        ("e9", "3eqtrd", "e5 e6r e8r"),
        ("e10", "oveq1d", "e9", f"|- ( {N} -> ( ( 1 - A ) mod 1 ) = "
         f"( ( {G} - ( 1 x. {FA} ) ) mod 1 ) )"),
        ("g", "resubcld", "o f"),
        *closed("e11", "modcyc2", "g rp fa", N, f"( ( {G} e. RR /\\ "
                f"1 e. RR+ /\\ {FA} e. ZZ ) -> ( ( {G} - ( 1 x. {FA} ) ) "
                f"mod 1 ) = ( {G} mod 1 ) )"),
        *closed("lt", "modlt", "a rp", N, f"( ( A e. RR /\\ 1 e. RR+ ) -> "
                f"{MA} < 1 )"),
        ("le", "ltled", "f o lt"),
        ("u1", "subge0d", "o f"),
        ("u2", "mpbird", "le u1"),
        ("z", "0red", "", f"|- ( {N} -> 0 e. RR )"),
        *closed("ge", "modge0", "a rp", N, f"( ( A e. RR /\\ 1 e. RR+ ) -> "
                f"0 <_ {MA} )"),
        ("v1", "leltned", "z f ge"),
        ("v2", "mpbird", "h v1"),
        ("v3", "ltsubposd", "f o"),
        ("v4", "mpbid", "v2 v3"),
        ("e12i", "modid", "", f"|- ( ( ( {G} e. RR /\\ 1 e. RR+ ) /\\ "
         f"( 0 <_ {G} /\\ {G} < 1 ) ) -> ( {G} mod 1 ) = {G} )"),
        ("e12", "syl22anc", "g rp u2 v4 e12i"),
        ("e13", "eqtrd", "e1 e10"),
        ("q", "3eqtrd", "e13 e11 e12"),
    ],
)

P3 = "( A e. RR /\\ B e. NN /\\ C e. RR+ )"
modmul2mod = thm(
    "modmul2mod", "Int.mod__mul__left__mod", MMOD,
    "Reducing modulo a positive integer multiple of a positive real and "
    "then modulo the real is the same as reducing modulo the real.  "
    "Commuted form of ~ modmodmul .",
    f"|- ( {P3} -> ( ( A mod ( B x. C ) ) mod C ) = ( A mod C ) )",
    [
        ("a", "simp1", "", f"|- ( {P3} -> A e. RR )"),
        ("b", "simp2", "", f"|- ( {P3} -> B e. NN )"),
        ("c", "simp3", "", f"|- ( {P3} -> C e. RR+ )"),
        ("cb", "nncnd", "b"),
        ("cc", "rpcnd", "c"),
        ("m", "mulcomd", "cb cc"),
        ("e1", "oveq2d", "m", f"|- ( {P3} -> ( A mod ( B x. C ) ) = "
         "( A mod ( C x. B ) ) )"),
        ("e2", "oveq1d", "e1", f"|- ( {P3} -> ( ( A mod ( B x. C ) ) mod C ) "
         "= ( ( A mod ( C x. B ) ) mod C ) )"),
        *closed("t", "modmodmul", "a c b", P3, "( ( A e. RR /\\ C e. RR+ /\\ "
                "B e. NN ) -> ( ( A mod ( C x. B ) ) mod C ) = ( A mod C ) )"),
        ("q", "eqtrd", "e2 t"),
    ],
)

PS = "( A e. RR /\\ B e. RR /\\ B < A )"
D = "( A - B )"
modeqsub = thm(
    "modeqsub", "Int.modEq__sub", MMOD,
    "A real number is congruent to a smaller one modulo their difference.  "
    "Compare ~ modcyc .",
    f"|- ( {PS} -> ( A mod {D} ) = ( B mod {D} ) )",
    [
        ("a", "simp1", "", f"|- ( {PS} -> A e. RR )"),
        ("b", "simp2", "", f"|- ( {PS} -> B e. RR )"),
        ("lt", "simp3", "", f"|- ( {PS} -> B < A )"),
        *closed("dp", "difrp", "b a", PS, "( ( B e. RR /\\ A e. RR ) -> "
                f"( B < A <-> {D} e. RR+ ) )"),
        ("d", "mpbid", "lt dp"),
        ("zi", "1z", ""),
        ("z", "a1i", "zi", f"|- ( {PS} -> 1 e. ZZ )"),
        *closed("t", "modcyc", "b d z", PS, f"( ( B e. RR /\\ {D} e. RR+ /\\ "
                f"1 e. ZZ ) -> ( ( B + ( 1 x. {D} ) ) mod {D} ) = "
                f"( B mod {D} ) )"),
        ("cd", "rpcnd", "d"),
        ("e1", "mullidd", "cd"),
        ("e2", "oveq2d", "e1", f"|- ( {PS} -> ( B + ( 1 x. {D} ) ) = "
         f"( B + {D} ) )"),
        ("ca", "recnd", "a"),
        ("cb", "recnd", "b"),
        ("e3", "pncan3d", "cb ca"),
        ("e4", "eqtrd", "e2 e3"),
        ("e5", "oveq1d", "e4",
         f"|- ( {PS} -> ( ( B + ( 1 x. {D} ) ) mod {D} ) "
         f"= ( A mod {D} ) )"),
        ("q", "eqtr3d", "e5 t"),
    ],
)

ALL = [fracaddle, fracaddlep1, fladdbi, fraceqb, fracneg, modmul2mod, modeqsub]
