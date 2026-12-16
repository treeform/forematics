"""Conjugation in groups, from Mathlib's Algebra.Group.Conj.

Mathlib's ` b * a * b⁻¹ ` is written ` ( ( A .+ B ) .- A ) ` , the
conjugation map of ~ conjghm .
"""
AUTHOR = "opus"
CONJ = "Mathlib.Algebra.Group.Conj"
HX = ("x", "|- X = ( Base ` G )")
HP = ("p", "|- .+ = ( +g ` G )")
HM = ("m", "|- .- = ( -g ` G )")
HI = ("i", "|- I = ( invg ` G )")
HT = ("t", "|- .x. = ( .g ` G )")


def cj(a):
    """Returns the conjugate of ` a ` by ` A ` ."""
    return f"( ( A .+ {a} ) .- A )"


C3 = "( G e. Grp /\\ A e. X /\\ B e. X )"
conjinv = dict(
    label="conjinv", lean="conj__inv", module=CONJ,
    text="The inverse of a conjugate is the conjugate of the inverse.",
    hyps=[HX, HP, HM, HI],
    concl=f"|- ( {C3} -> ( I ` {cj('B')} ) = {cj('( I ` B )')} )",
    steps=[
        ("g", "simp1", "", f"|- ( {C3} -> G e. Grp )"),
        ("a", "simp2", "", f"|- ( {C3} -> A e. X )"),
        ("b", "simp3", "", f"|- ( {C3} -> B e. X )"),
        ("ab0", "grpcl", "x p",
         "|- ( ( G e. Grp /\\ A e. X /\\ B e. X ) -> ( A .+ B ) e. X )"),
        ("ab", "syl3anc", "g a b ab0"),
        ("s10", "grpinvsub", "x m i",
         f"|- ( ( G e. Grp /\\ ( A .+ B ) e. X /\\ A e. X ) -> "
         f"( I ` {cj('B')} ) = ( A .- ( A .+ B ) ) )"),
        ("s1", "syl3anc", "g ab a s10"),
        ("s20", "grpsubsub4", "x p m",
         "|- ( ( G e. Grp /\\ ( A e. X /\\ B e. X /\\ A e. X ) ) -> "
         "( ( A .- B ) .- A ) = ( A .- ( A .+ B ) ) )"),
        ("s2", "syl13anc", "g a b a s20"),
        ("s30", "grpsubval", "x p i m",
         "|- ( ( A e. X /\\ B e. X ) -> ( A .- B ) = ( A .+ ( I ` B ) ) )"),
        ("s31", "syl2anc", "a b s30"),
        ("s3", "oveq1d", "s31",
         f"|- ( {C3} -> ( ( A .- B ) .- A ) = {cj('( I ` B )')} )"),
        ("e", "eqtr4d", "s1 s2"),
        ("qed", "eqtrd", "e s3"),
    ],
)

C4 = "( G e. Grp /\\ A e. X /\\ ( B e. X /\\ C e. X ) )"
U = cj("B")
CA = "( C .- A )"
conjadd = dict(
    label="conjadd", lean="conj__mul", module=CONJ,
    text="The sum of two conjugates by the same element is the conjugate of "
    "the sum.",
    hyps=[HX, HP, HM],
    concl=f"|- ( {C4} -> ( {U} .+ {cj('C')} ) = {cj('( B .+ C )')} )",
    steps=[
        ("g", "simp1", "", f"|- ( {C4} -> G e. Grp )"),
        ("a", "simp2", "", f"|- ( {C4} -> A e. X )"),
        ("b", "simp3l", "", f"|- ( {C4} -> B e. X )"),
        ("c", "simp3r", "", f"|- ( {C4} -> C e. X )"),
        ("ab0", "grpcl", "x p",
         "|- ( ( G e. Grp /\\ A e. X /\\ B e. X ) -> ( A .+ B ) e. X )"),
        ("ab", "syl3anc", "g a b ab0"),
        ("u0", "grpsubcl", "x m",
         f"|- ( ( G e. Grp /\\ ( A .+ B ) e. X /\\ A e. X ) -> {U} e. X )"),
        ("u", "syl3anc", "g ab a u0"),
        ("ca0", "grpsubcl", "x m",
         f"|- ( ( G e. Grp /\\ C e. X /\\ A e. X ) -> {CA} e. X )"),
        ("ca", "syl3anc", "g c a ca0"),
        ("t10", "grpaddsubass", "x p m",
         f"|- ( ( G e. Grp /\\ ( A e. X /\\ C e. X /\\ A e. X ) ) -> "
         f"{cj('C')} = ( A .+ {CA} ) )"),
        ("t11", "syl13anc", "g a c a t10"),
        ("t1", "oveq2d", "t11",
         f"|- ( {C4} -> ( {U} .+ {cj('C')} ) = ( {U} .+ ( A .+ {CA} ) ) )"),
        ("t20", "grpass", "x p",
         f"|- ( ( G e. Grp /\\ ( {U} e. X /\\ A e. X /\\ {CA} e. X ) ) -> "
         f"( ( {U} .+ A ) .+ {CA} ) = ( {U} .+ ( A .+ {CA} ) ) )"),
        ("t2", "syl13anc", "g u a ca t20"),
        ("t30", "grpnpcan", "x p m",
         f"|- ( ( G e. Grp /\\ ( A .+ B ) e. X /\\ A e. X ) -> "
         f"( {U} .+ A ) = ( A .+ B ) )"),
        ("t31", "syl3anc", "g ab a t30"),
        ("t3", "oveq1d", "t31",
         f"|- ( {C4} -> ( ( {U} .+ A ) .+ {CA} ) = "
         f"( ( A .+ B ) .+ {CA} ) )"),
        ("t40", "grpaddsubass", "x p m",
         f"|- ( ( G e. Grp /\\ ( ( A .+ B ) e. X /\\ C e. X /\\ A e. X ) ) "
         f"-> ( ( ( A .+ B ) .+ C ) .- A ) = ( ( A .+ B ) .+ {CA} ) )"),
        ("t4", "syl13anc", "g ab c a t40"),
        ("t50", "grpass", "x p",
         "|- ( ( G e. Grp /\\ ( A e. X /\\ B e. X /\\ C e. X ) ) -> "
         "( ( A .+ B ) .+ C ) = ( A .+ ( B .+ C ) ) )"),
        ("t51", "syl13anc", "g a b c t50"),
        ("t5", "oveq1d", "t51",
         f"|- ( {C4} -> ( ( ( A .+ B ) .+ C ) .- A ) = "
         f"{cj('( B .+ C )')} )"),
        ("e1", "eqtr4d", "t1 t2"),
        ("e2", "eqtrd", "e1 t3"),
        ("e3", "eqtr4d", "e2 t4"),
        ("qed", "eqtrd", "e3 t5"),
    ],
)

MPT = "( x e. X |-> ( ( A .+ x ) .- A ) )"
CZ = "( G e. Grp /\\ N e. ZZ /\\ ( A e. X /\\ B e. X ) )"
NB = "( N .x. B )"


def evaluate(tag, v):
    """Returns steps evaluating the conjugation map at ` v ` ."""
    return [
        (tag + "1", "oveq2", "", f"|- ( x = {v} -> ( A .+ x ) = ( A .+ {v} ) )"),
        (tag + "2", "oveq1d", tag + "1",
         f"|- ( x = {v} -> ( ( A .+ x ) .- A ) = {cj(v)} )"),
        (tag + "3", "ovex", "", f"|- {cj(v)} e. _V"),
        (tag, "fvmpt", f"{tag}2 fe {tag}3",
         f"|- ( {v} e. X -> ( {MPT} ` {v} ) = {cj(v)} )"),
    ]


conjmulg = dict(
    label="conjmulg", lean="conj__zpow", module=CONJ,
    text="A multiple of a conjugate is the conjugate of the multiple.",
    hyps=[HX, HP, HM, HT],
    concl=f"|- ( {CZ} -> ( N .x. {cj('B')} ) = {cj(NB)} )",
    steps=[
        ("g", "simp1", "", f"|- ( {CZ} -> G e. Grp )"),
        ("n", "simp2", "", f"|- ( {CZ} -> N e. ZZ )"),
        ("a", "simp3l", "", f"|- ( {CZ} -> A e. X )"),
        ("b", "simp3r", "", f"|- ( {CZ} -> B e. X )"),
        ("fe", "eqid", "", f"|- {MPT} = {MPT}"),
        ("h0", "conjghm", "x p m fe",
         f"|- ( ( G e. Grp /\\ A e. X ) -> ( {MPT} e. ( G GrpHom G ) /\\ "
         f"{MPT} : X -1-1-onto-> X ) )"),
        ("h1", "simpld", "h0"),
        ("h", "syl2anc", "g a h1"),
        ("nb0", "mulgcl", "x t",
         f"|- ( ( G e. Grp /\\ N e. ZZ /\\ B e. X ) -> {NB} e. X )"),
        ("nb", "syl3anc", "g n b nb0"),
        ("k0", "ghmmulg", "x t t",
         f"|- ( ( {MPT} e. ( G GrpHom G ) /\\ N e. ZZ /\\ B e. X ) -> "
         f"( {MPT} ` {NB} ) = ( N .x. ( {MPT} ` B ) ) )"),
        ("k", "syl3anc", "h n b k0"),
    ]
    + evaluate("eb", "B")
    + evaluate("en", NB)
    + [
        ("e1", "syl", "b eb"),
        ("e2", "oveq2d", "e1",
         f"|- ( {CZ} -> ( N .x. ( {MPT} ` B ) ) = ( N .x. {cj('B')} ) )"),
        ("e3", "syl", "nb en"),
        ("qed", "3eqtr3rd", "k e3 e2"),
    ],
    dvlines=[f"$d x {v} $." for v in ("A", "B", "G", "N", "X", ".+", ".-",
                                      ".x.")],
)

CN = "( G e. Grp /\\ N e. NN0 /\\ ( A e. X /\\ B e. X ) )"
conjmulgnn0 = dict(
    label="conjmulgnn0", lean="conj__pow", module=CONJ,
    text="A nonnegative multiple of a conjugate is the conjugate of the "
    "multiple.",
    hyps=[HX, HP, HM, HT],
    concl=f"|- ( {CN} -> ( N .x. {cj('B')} ) = {cj(NB)} )",
    steps=[
        ("z", "nn0z", "", "|- ( N e. NN0 -> N e. ZZ )"),
        ("c", "conjmulg", "x p m t",
         f"|- ( {CZ} -> ( N .x. {cj('B')} ) = {cj(NB)} )"),
        ("qed", "syl3an2", "z c"),
    ],
)

ALL = [conjinv, conjadd, conjmulg, conjmulgnn0]
