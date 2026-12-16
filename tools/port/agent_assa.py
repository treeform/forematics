"""The algebra scalar map of an associative algebra."""
AUTHOR = "opus"
ADEFS = "Mathlib.Algebra.Algebra.Defs"
ABASIC = "Mathlib.Algebra.Algebra.Basic"
HYPS = {
    "a": "|- A = ( algSc ` W )",
    "f": "|- F = ( Scalar ` W )",
    "k": "|- K = ( Base ` F )",
    "v": "|- V = ( Base ` W )",
    "t": "|- .X. = ( .r ` W )",
    "m": "|- .- = ( -g ` W )",
    "p": "|- .+ = ( +g ` F )",
    "q": "|- .+^ = ( +g ` W )",
    "ms": "|- .- = ( -g ` F )",
    "n": "|- N = ( -g ` W )",
    "e": "|- .^ = ( .g ` ( mulGrp ` W ) )",
    "d": "|- .* = ( .g ` ( mulGrp ` F ) )",
    "l": "|- L = ( ZRHom ` F )",
    "z": "|- M = ( ZRHom ` W )",
    "lw": "|- ( ph -> W e. LMod )",
    "rw": "|- ( ph -> W e. Ring )",
    "r": "|- ( ph -> R e. K )",
    "s": "|- ( ph -> S e. K )",
}


def hyps(names):
    """Returns the hypotheses with the given short names."""
    return [(h, HYPS[h]) for h in names.split()]


AR = "( A ` R )"
SW = "( .s ` W )"
C3 = "( W e. AssAlg /\\ R e. K /\\ X e. V )"
CY = "( W e. AssAlg /\\ ( R e. K /\\ X e. V /\\ Y e. V ) )"
SEQ = ("sw", "eqid", "", f"|- {SW} = {SW}")


def mul1(name, x, ctx=C3, refs="w r x"):
    """Steps for `asclmul1` at the vector `x`, in the context `ctx`."""
    return [
        (name + "i", "asclmul1", "a f k v t sw",
         f"|- ( ( W e. AssAlg /\\ R e. K /\\ {x} e. V ) -> "
         f"( {AR} .X. {x} ) = ( R {SW} {x} ) )"),
        (name, "syl3anc", refs + " " + name + "i"),
    ]


def mul2(name, x, ctx=C3, refs="w r x"):
    """Steps for `asclmul2` at the vector `x`."""
    return [
        (name + "i", "asclmul2", "a f k v t sw",
         f"|- ( ( W e. AssAlg /\\ R e. K /\\ {x} e. V ) -> "
         f"( {x} .X. {AR} ) = ( R {SW} {x} ) )"),
        (name, "syl3anc", refs + " " + name + "i"),
    ]


asclmulcom = dict(
    label="asclmulcom", lean="Algebra.commutes", module=ADEFS,
    text="A lifted scalar commutes with every element of an associative "
    "algebra.  Compare ~ asclcntr in a mathbox.",
    hyps=hyps("a f k v t"),
    concl=f"|- ( {C3} -> ( {AR} .X. X ) = ( X .X. {AR} ) )",
    steps=[
        SEQ,
        ("m1", "asclmul1", "a f k v t sw",
         f"|- ( {C3} -> ( {AR} .X. X ) = ( R {SW} X ) )"),
        ("m2", "asclmul2", "a f k v t sw",
         f"|- ( {C3} -> ( X .X. {AR} ) = ( R {SW} X ) )"),
        ("qed", "eqtr4d", "m1 m2"),
    ],
)

YSTEPS = [
    SEQ,
    ("w", "simpl", "", f"|- ( {CY} -> W e. AssAlg )"),
    ("r", "simpr1", "", f"|- ( {CY} -> R e. K )"),
    ("x", "simpr2", "", f"|- ( {CY} -> X e. V )"),
    ("y", "simpr3", "", f"|- ( {CY} -> Y e. V )"),
    ("rgi", "assaring", "", "|- ( W e. AssAlg -> W e. Ring )"),
    ("rg", "syl", "w rgi"),
    ("xyi", "ringcl", "v t",
     "|- ( ( W e. Ring /\\ X e. V /\\ Y e. V ) -> ( X .X. Y ) e. V )"),
    ("xy", "syl3anc", "rg x y xyi"),
]

asclmul12 = dict(
    label="asclmul12", lean="Algebra.left__comm", module=ADEFS,
    text="A lifted scalar can be moved to the front of a product in an "
    "associative algebra.  Compare ~ asclmulcom .",
    hyps=hyps("a f k v t"),
    concl=f"|- ( {CY} -> ( X .X. ( {AR} .X. Y ) ) = "
    f"( {AR} .X. ( X .X. Y ) ) )",
    steps=YSTEPS + mul1("m1", "Y", CY, "w r y") + [
        ("e1", "oveq2d", "m1",
         f"|- ( {CY} -> ( X .X. ( {AR} .X. Y ) ) = "
         f"( X .X. ( R {SW} Y ) ) )"),
        ("as", "assaassr", "v f k sw t",
         f"|- ( {CY} -> ( X .X. ( R {SW} Y ) ) = "
         f"( R {SW} ( X .X. Y ) ) )"),
        ("e2", "eqtrd", "e1 as"),
    ] + mul1("m2", "( X .X. Y )", CY, "w r xy") + [
        ("qed", "eqtr4d", "e2 m2"),
    ],
)

asclmul32 = dict(
    label="asclmul32", lean="Algebra.right__comm", module=ADEFS,
    text="A lifted scalar can be moved to the end of a product in an "
    "associative algebra.  Compare ~ asclmulcom .",
    hyps=hyps("a f k v t"),
    concl=f"|- ( {CY} -> ( ( X .X. {AR} ) .X. Y ) = "
    f"( ( X .X. Y ) .X. {AR} ) )",
    steps=YSTEPS + mul2("m1", "X", CY, "w r x") + [
        ("e1", "oveq1d", "m1",
         f"|- ( {CY} -> ( ( X .X. {AR} ) .X. Y ) = "
         f"( ( R {SW} X ) .X. Y ) )"),
        ("as", "assaass", "v f k sw t",
         f"|- ( {CY} -> ( ( R {SW} X ) .X. Y ) = "
         f"( R {SW} ( X .X. Y ) ) )"),
        ("e2", "eqtrd", "e1 as"),
    ] + mul2("m2", "( X .X. Y )", CY, "w r xy") + [
        ("qed", "eqtr4d", "e2 m2"),
    ],
)

GHM = ("g", "asclghm", "a f rw lw")
ascladd = dict(
    label="ascladd", lean="algebraMap.coe__add", module=ADEFS,
    text="The algebra scalar lifting function maps a sum to the sum of the "
    "lifted scalars.  Compare ~ asclghm .",
    hyps=hyps("a f k p q lw rw r s"),
    concl="|- ( ph -> ( A ` ( R .+ S ) ) = ( ( A ` R ) .+^ ( A ` S ) ) )",
    steps=[
        GHM,
        ("li", "ghmlin", "k p q",
         "|- ( ( A e. ( F GrpHom W ) /\\ R e. K /\\ S e. K ) -> "
         "( A ` ( R .+ S ) ) = ( ( A ` R ) .+^ ( A ` S ) ) )"),
        ("qed", "syl3anc", "g r s li"),
    ],
)

asclsub = dict(
    label="asclsub", lean="algebraMap.coe__sub", module=ADEFS,
    text="The algebra scalar lifting function maps a difference to the "
    "difference of the lifted scalars.  Compare ~ asclinvg .",
    hyps=hyps("a f k ms n lw rw r s"),
    concl="|- ( ph -> ( A ` ( R .- S ) ) = ( ( A ` R ) N ( A ` S ) ) )",
    steps=[
        GHM,
        ("li", "ghmsub", "k ms n",
         "|- ( ( A e. ( F GrpHom W ) /\\ R e. K /\\ S e. K ) -> "
         "( A ` ( R .- S ) ) = ( ( A ` R ) N ( A ` S ) ) )"),
        ("qed", "syl3anc", "g r s li"),
    ],
)

CE = "( W e. AssAlg /\\ N e. NN0 /\\ X e. K )"
asclexp = dict(
    label="asclexp", lean="algebraMap.coe__pow", module=ADEFS,
    text="The algebra scalar lifting function maps a power of a scalar to "
    "the power of the lifted scalar.  Compare ~ asclmulg .",
    hyps=hyps("a f k e d"),
    concl=f"|- ( {CE} -> ( A ` ( N .* X ) ) = ( N .^ ( A ` X ) ) )",
    steps=[
        ("hi", "asclrhm", "a f"),
        ("h", "3ad2ant1", "hi", f"|- ( {CE} -> A e. ( F RingHom W ) )"),
        ("n", "simp2", "", f"|- ( {CE} -> N e. NN0 )"),
        ("x", "simp3", "", f"|- ( {CE} -> X e. K )"),
        ("ei", "rhmexp", "k d e",
         "|- ( ( A e. ( F RingHom W ) /\\ N e. NN0 /\\ X e. K ) -> "
         "( A ` ( N .* X ) ) = ( N .^ ( A ` X ) ) )"),
        ("qed", "syl3anc", "h n x ei"),
    ],
)

CZ = "( W e. AssAlg /\\ N e. ZZ )"
AL = "( A o. L )"
asclzrh = dict(
    label="asclzrh", lean="algebraMap.coe__natCast", module=ADEFS,
    text="The algebra scalar lifting function maps the image of an integer "
    "in the scalar ring to the image of that integer in the algebra.  "
    "Stated for integers, which generalizes the Mathlib statement for "
    "natural numbers.",
    hyps=hyps("a f k l z"),
    concl=f"|- ( {CZ} -> ( A ` ( L ` N ) ) = ( M ` N ) )",
    steps=[
        ("w", "simpl", "", f"|- ( {CZ} -> W e. AssAlg )"),
        ("n", "simpr", "", f"|- ( {CZ} -> N e. ZZ )"),
        ("hi", "asclrhm", "a f"),
        ("h", "syl", "w hi"),
        ("fri", "assasca", "f"),
        ("fr", "syl", "w fri"),
        ("zli", "zrhrhm", "l",
         "|- ( F e. Ring -> L e. ( ZZring RingHom F ) )"),
        ("zl", "syl", "fr zli"),
        ("coi", "rhmco", "",
         f"|- ( ( A e. ( F RingHom W ) /\\ L e. ( ZZring RingHom F ) ) -> "
         f"{AL} e. ( ZZring RingHom W ) )"),
        ("co", "syl2anc", "h zl coi"),
        ("wri", "assaring", "", "|- ( W e. AssAlg -> W e. Ring )"),
        ("wr", "syl", "w wri"),
        ("bii", "zrhrhmb", "z",
         f"|- ( W e. Ring -> ( {AL} e. ( ZZring RingHom W ) <-> "
         f"{AL} = M ) )"),
        ("bi", "syl", "wr bii"),
        ("eq", "mpbid", "co bi"),
        ("fv", "fveq1d", "eq",
         f"|- ( {CZ} -> ( {AL} ` N ) = ( M ` N ) )"),
        ("zb", "zringbas", ""),
        ("lfi", "rhmf", "zb k",
         "|- ( L e. ( ZZring RingHom F ) -> L : ZZ --> K )"),
        ("lf", "syl", "zl lfi"),
        ("c3i", "fvco3", "",
         f"|- ( ( L : ZZ --> K /\\ N e. ZZ ) -> "
         f"( {AL} ` N ) = ( A ` ( L ` N ) ) )"),
        ("c3", "syl2anc", "lf n c3i"),
        ("qed", "eqtr3d", "c3 fv"),
    ],
)

XS = "( X .- ( A ` R ) )"
ARV = [
    ("w", "simp1", "", f"|- ( {C3} -> W e. AssAlg )"),
    ("r", "simp2", "", f"|- ( {C3} -> R e. K )"),
    ("x", "simp3", "", f"|- ( {C3} -> X e. V )"),
    ("rgi", "assaring", "", "|- ( W e. AssAlg -> W e. Ring )"),
    ("rg", "syl", "w rgi"),
    ("lmi", "assalmod", "", "|- ( W e. AssAlg -> W e. LMod )"),
    ("lm", "syl", "w lmi"),
    ("af", "asclf", "a f rg lm k v", f"|- ( {C3} -> A : K --> V )"),
    ("ar", "ffvelcdmd", "af r"),
]
asclmulsubcom = dict(
    label="asclmulsubcom", lean="Algebra.mul__sub__algebraMap__commutes",
    module=ABASIC,
    text="An element of an associative algebra commutes with its difference "
    "from a lifted scalar.  Compare ~ asclmulcom .",
    hyps=hyps("a f k v t m"),
    concl=f"|- ( {C3} -> ( X .X. {XS} ) = ( {XS} .X. X ) )",
    steps=ARV + [
        ("xx", "eqidd", "", f"|- ( {C3} -> ( X .X. X ) = ( X .X. X ) )"),
        ("com", "asclmulcom", "a f k v t",
         f"|- ( {C3} -> ( {AR} .X. X ) = ( X .X. {AR} ) )"),
        ("comr", "eqcomd", "com"),
        ("qed", "ringcomsubr", "v m t rg x x ar xx comr"),
    ],
)

C4 = "( W e. AssAlg /\\ ( N e. NN0 /\\ R e. K /\\ X e. V ) )"
MG = "( mulGrp ` W )"
ZX = "( ( Cntz ` ( mulGrp ` W ) ) ` { X } )"
PY = f"( N .^ {XS} )"
asclmulsubexpcom = dict(
    label="asclmulsubexpcom",
    lean="Algebra.mul__sub__algebraMap__pow__commutes", module=ABASIC,
    text="An element of an associative algebra commutes with every power "
    "of its difference from a lifted scalar.  Compare ~ asclmulsubcom .",
    hyps=hyps("a f k v t m e"),
    concl=f"|- ( {C4} -> ( X .X. {PY} ) = ( {PY} .X. X ) )",
    steps=[
        ("w", "simpl", "", f"|- ( {C4} -> W e. AssAlg )"),
        ("n", "simpr1", "", f"|- ( {C4} -> N e. NN0 )"),
        ("r", "simpr2", "", f"|- ( {C4} -> R e. K )"),
        ("x", "simpr3", "", f"|- ( {C4} -> X e. V )"),
        ("sci", "asclmulsubcom", "a f k v t m",
         f"|- ( {C3} -> ( X .X. {XS} ) = ( {XS} .X. X ) )"),
        ("sc", "syl3anc", "w r x sci"),
        ("scr", "eqcomd", "sc"),
        ("rgi", "assaring", "", "|- ( W e. AssAlg -> W e. Ring )"),
        ("rg", "syl", "w rgi"),
        ("lmi", "assalmod", "", "|- ( W e. AssAlg -> W e. LMod )"),
        ("lm", "syl", "w lmi"),
        ("af", "asclf", "a f rg lm k v", f"|- ( {C4} -> A : K --> V )"),
        ("ar", "ffvelcdmd", "af r"),
        ("ggi", "ringgrp", "", "|- ( W e. Ring -> W e. Grp )"),
        ("gg", "syl", "rg ggi"),
        ("yvi", "grpsubcl", "v m",
         f"|- ( ( W e. Grp /\\ X e. V /\\ ( A ` R ) e. V ) -> {XS} e. V )"),
        ("yv", "syl3anc", "gg x ar yvi"),
        ("mg", "eqid", "", f"|- {MG} = {MG}"),
        ("zq", "eqid", "",
         "|- ( Cntz ` ( mulGrp ` W ) ) = ( Cntz ` ( mulGrp ` W ) )"),
        ("mb", "mgpbas", "mg v"),
        ("mp", "mgpplusg", "mg t"),
        ("ein", "elcntzsn", "mb mp zq",
         f"|- ( X e. V -> ( {XS} e. {ZX} <-> "
         f"( {XS} e. V /\\ ( {XS} .X. X ) = ( X .X. {XS} ) ) ) )"),
        ("ei", "syl", "x ein"),
        ("jc", "jca", "yv scr"),
        ("yz", "mpbird", "jc ei"),
        ("mdi", "ringmgp", "mg", f"|- ( W e. Ring -> {MG} e. Mnd )"),
        ("md", "syl", "rg mdi"),
        ("sn", "snssd", "x", f"|- ( {C4} -> {{ X }} C_ V )"),
        ("smi", "cntzsubm", "mb zq",
         f"|- ( ( {MG} e. Mnd /\\ {{ X }} C_ V ) -> "
         f"{ZX} e. ( SubMnd ` {MG} ) )"),
        ("sm", "syl2anc", "md sn smi"),
        ("pci", "submmulgcl", "e",
         f"|- ( ( {ZX} e. ( SubMnd ` {MG} ) /\\ N e. NN0 /\\ "
         f"{XS} e. {ZX} ) -> {PY} e. {ZX} )"),
        ("pc", "syl3anc", "sm n yz pci"),
        ("ein2", "elcntzsn", "mb mp zq",
         f"|- ( X e. V -> ( {PY} e. {ZX} <-> "
         f"( {PY} e. V /\\ ( {PY} .X. X ) = ( X .X. {PY} ) ) ) )"),
        ("ei2", "syl", "x ein2"),
        ("pb", "mpbid", "pc ei2"),
        ("pe", "simprd", "pb"),
        ("qed", "eqcomd", "pe"),
    ],
)

LHYPS = {
    "a": "|- A = ( algSc ` W )",
    "c": "|- C = ( algSc ` U )",
    "s": "|- S = ( Scalar ` W )",
    "k": "|- K = ( Base ` S )",
    "v": "|- V = ( Base ` W )",
    "t": "|- .X. = ( .r ` W )",
    "u": "|- .xb = ( .r ` U )",
    "h": "|- ( ph -> F e. ( W LMHom U ) )",
    "w": "|- ( ph -> W e. AssAlg )",
    "wu": "|- ( ph -> U e. AssAlg )",
    "r": "|- ( ph -> R e. K )",
    "x": "|- ( ph -> X e. V )",
}
SU = "( .s ` U )"
SCU = "( Scalar ` U )"
BSU = "( Base ` SCU )".replace("SCU", SCU)
BU = "( Base ` U )"
FX = "( F ` X )"


def lmhm(label, lean, which):
    """Packs `map_algebraMap_mul` (1) or `map_mul_algebraMap` (2)."""
    ref = "asclmul1" if which == 1 else "asclmul2"

    def prod(m, a, b, l):
        """Renders the product of a lifted scalar and a vector."""
        return f"( ( {l} ` R ) {m} {b} )" if which == 1 else \
            f"( {b} {m} ( {l} ` R ) )"

    lhs = prod(".X.", "A", "X", "A")
    rhs = prod(".xb", "C", FX, "C")
    return dict(
        label=label, lean=lean, module=ABASIC,
        text="A homomorphism of left modules between two associative "
        "algebras over the same scalars commutes with multiplication by a "
        f"lifted scalar on the {'left' if which == 1 else 'right'}.",
        hyps=[(n, LHYPS[n]) for n in "a c s k v t u h w wu r x".split()],
        concl=f"|- ( ph -> ( F ` {lhs} ) = {rhs} )",
        steps=[
            SEQ,
            ("su", "eqid", "", f"|- {SU} = {SU}"),
            ("m1i", ref, "a s k v t sw",
             f"|- ( ( W e. AssAlg /\\ R e. K /\\ X e. V ) -> "
             f"{lhs} = ( R {SW} X ) )"),
            ("m1", "syl3anc", "w r x m1i"),
            ("e1", "fveq2d", "m1",
             f"|- ( ph -> ( F ` {lhs} ) = ( F ` ( R {SW} X ) ) )"),
            ("lii", "lmhmlin", "s k v sw su",
             f"|- ( ( F e. ( W LMHom U ) /\\ R e. K /\\ X e. V ) -> "
             f"( F ` ( R {SW} X ) ) = ( R {SU} {FX} ) )"),
            ("li", "syl3anc", "h r x lii"),
            ("e2", "eqtrd", "e1 li"),
            ("scu", "eqid", "", f"|- {SCU} = {SCU}"),
            ("sci", "lmhmsca", "s scu",
             f"|- ( F e. ( W LMHom U ) -> {SCU} = S )"),
            ("sc", "syl", "h sci"),
            ("bs", "fveq2d", "sc", f"|- ( ph -> {BSU} = ( Base ` S ) )"),
            ("bk", "eqtr4di", "bs k"),
            ("ru", "eleqtrrd", "r bk"),
            ("bsu", "eqid", "", f"|- {BSU} = {BSU}"),
            ("bu", "eqid", "", f"|- {BU} = {BU}"),
            ("ffi", "lmhmf", "v bu",
             f"|- ( F e. ( W LMHom U ) -> F : V --> {BU} )"),
            ("ff", "syl", "h ffi"),
            ("fx", "ffvelcdmd", "ff x"),
            ("m2i", ref, "c scu bsu bu u su",
             f"|- ( ( U e. AssAlg /\\ R e. {BSU} /\\ {FX} e. {BU} ) -> "
             f"{rhs} = ( R {SU} {FX} ) )"),
            ("m2", "syl3anc", "wu ru fx m2i"),
            ("qed", "eqtr4d", "e2 m2"),
        ],
    )


asclmul1lmhm = lmhm(
    "asclmul1lmhm", "LinearMap.map__algebraMap__mul", 1)
asclmul2lmhm = lmhm(
    "asclmul2lmhm", "LinearMap.map__mul__algebraMap", 2)

ALL = [
    asclmulcom, asclmul12, asclmul32, ascladd, asclsub, asclexp, asclzrh,
    asclmulsubcom, asclmulsubexpcom, asclmul1lmhm, asclmul2lmhm,
]
