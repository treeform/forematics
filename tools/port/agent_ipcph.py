"""Inner products and norms in subcomplex pre-Hilbert spaces: negation,
positivity, real parts, expansions of squared norms, from Mathlib."""
AUTHOR = "opus"
BASIC = "Mathlib.Analysis.InnerProductSpace.Basic"
HYPS = {
    "v": "|- V = ( Base ` W )",
    "h": "|- ., = ( .i ` W )",
    "p": "|- .+ = ( +g ` W )",
    "m": "|- .- = ( -g ` W )",
    "n": "|- N = ( norm ` W )",
    "i": "|- M = ( invg ` W )",
    "z": "|- .0. = ( 0g ` W )",
    "w": "|- ( ph -> W e. CPreHil )",
    "a": "|- ( ph -> A e. V )",
    "b": "|- ( ph -> B e. V )",
}


def hyps(names):
    """Returns the hypotheses with the given short names."""
    return [(h, HYPS[h]) for h in names.split()]


P = "( W e. CPreHil /\\ A e. V /\\ B e. V )"
MW = "( -g ` W )"
ZW = "( 0g ` W )"
UNPACK = [
    ("w", "simp1", "", f"|- ( {P} -> W e. CPreHil )"),
    ("a", "simp2", "", f"|- ( {P} -> A e. V )"),
    ("b", "simp3", "", f"|- ( {P} -> B e. V )"),
]


def neg(label, lean, text, right):
    """Packs the rule for a negated argument on one side."""
    x = "B" if right else "A"
    sub = f"( {ZW} {MW} {x} )"
    if right:
        lhs, mid = "( A ., ( M ` B ) )", f"( A ., {sub} )"
        exp = f"( ( A ., {ZW} ) - ( A ., B ) )"
        tri = ("tri", "3jca", "a z0 b",
               f"|- ( {P} -> ( A e. V /\\ {ZW} e. V /\\ B e. V ) )")
        dist = ("di", "cphsubdi", "h v eqm",
                f"|- ( ( W e. CPreHil /\\ ( A e. V /\\ {ZW} e. V /\\ "
                f"B e. V ) ) -> {mid} = {exp} )")
        zero = ("zi", "cphip0r", "h v eqz",
                f"|- ( ( W e. CPreHil /\\ A e. V ) -> ( A ., {ZW} ) = 0 )")
        zargs, cong = "w a zi", "oveq2d"
    else:
        lhs, mid = "( ( M ` A ) ., B )", f"( {sub} ., B )"
        exp = f"( ( {ZW} ., B ) - ( A ., B ) )"
        tri = ("tri", "3jca", "z0 a b",
               f"|- ( {P} -> ( {ZW} e. V /\\ A e. V /\\ B e. V ) )")
        dist = ("di", "cphsubdir", "h v eqm",
                f"|- ( ( W e. CPreHil /\\ ( {ZW} e. V /\\ A e. V /\\ "
                f"B e. V ) ) -> {mid} = {exp} )")
        zero = ("zi", "cphip0l", "h v eqz",
                f"|- ( ( W e. CPreHil /\\ B e. V ) -> ( {ZW} ., B ) = 0 )")
        zargs, cong = "w b zi", "oveq1d"
    return dict(
        label=label, lean=lean, module=BASIC, text=text,
        hyps=hyps("h v i"),
        concl=f"|- ( {P} -> {lhs} = -u ( A ., B ) )",
        steps=UNPACK + [
            ("eqm", "eqid", "", f"|- {MW} = {MW}"),
            ("eqz", "eqid", "", f"|- {ZW} = {ZW}"),
            ("lmi", "cphlmod", "", "|- ( W e. CPreHil -> W e. LMod )"),
            ("lm", "syl", "w lmi"),
            ("gi", "lmodgrp", "", "|- ( W e. LMod -> W e. Grp )"),
            ("g", "syl", "lm gi"),
            ("z0i", "lmod0vcl", "v eqz", f"|- ( W e. LMod -> {ZW} e. V )"),
            ("z0", "syl", "lm z0i"),
            ("x", "simp3" if right else "simp2", "", f"|- ( {P} -> {x} e. V )"),
            ("e1i", "grpinvval2", "v eqm i eqz",
             f"|- ( ( W e. Grp /\\ {x} e. V ) -> ( M ` {x} ) = {sub} )"),
            ("e1", "syl2anc", "g x e1i"),
            ("c1", cong, "e1", f"|- ( {P} -> {lhs} = {mid} )"),
            tri,
            dist,
            ("e2", "syl2anc", "w tri di"),
            zero,
            ("zz", "syl2anc", zargs),
            ("c2", "oveq1d", "zz",
             f"|- ( {P} -> {exp} = ( 0 - ( A ., B ) ) )"),
            ("t", "3eqtrd", "c1 e2 c2",
             f"|- ( {P} -> {lhs} = ( 0 - ( A ., B ) ) )"),
            ("dn", "df-neg", "", "|- -u ( A ., B ) = ( 0 - ( A ., B ) )"),
            ("qed", "eqtr4di", "t dn"),
        ],
    )


cphneg1 = neg(
    "cphneg1", "inner__neg__left",
    "The inner product with a negated left argument is the negative of the "
    "inner product.  Compare ~ cphsubdir .",
    False,
)

cphneg2 = neg(
    "cphneg2", "inner__neg__right",
    "The inner product with a negated right argument is the negative of the "
    "inner product.  Compare ~ cphsubdi .",
    True,
)

P2 = "( W e. CPreHil /\\ A e. V )"
AA = "( A ., A )"
ipgt0 = dict(
    label="ipgt0", lean="re__inner__self__pos", module=BASIC,
    text="The inner product of a vector with itself is positive iff the "
    "vector is nonzero.  Mathlib takes the real part, which is not needed "
    "here by ~ reipcl .",
    hyps=hyps("v h z"),
    concl=f"|- ( {P2} -> ( 0 < {AA} <-> A =/= .0. ) )",
    steps=[
        ("r", "reipcl", "v h", f"|- ( {P2} -> {AA} e. RR )"),
        ("g", "ipge0", "v h", f"|- ( {P2} -> 0 <_ {AA} )"),
        ("ngi", "ne0gt0", "",
         f"|- ( ( {AA} e. RR /\\ 0 <_ {AA} ) -> ( {AA} =/= 0 <-> 0 < {AA} ) )"),
        ("ng", "syl2anc", "r g ngi"),
        ("e0", "cphipeq0", "h v z",
         f"|- ( {P2} -> ( {AA} = 0 <-> A = .0. ) )"),
        ("ne", "necon3bid", "e0",
         f"|- ( {P2} -> ( {AA} =/= 0 <-> A =/= .0. ) )"),
        ("qed", "bitr3d", "ng ne"),
    ],
)

AB = "( A ., B )"
NAB = "( ( N ` A ) x. ( N ` B ) )"
reipcau = dict(
    label="reipcau", lean="re__inner__le__norm", module=BASIC,
    text="The real part of an inner product is at most the product of the "
    "norms.  Compare ~ ipcau .",
    hyps=hyps("v h n"),
    concl=f"|- ( {P} -> ( Re ` {AB} ) <_ {NAB} )",
    steps=UNPACK + [
        ("c", "cphipcl", "v h", f"|- ( {P} -> {AB} e. CC )"),
        ("re", "recld", "c", f"|- ( {P} -> ( Re ` {AB} ) e. RR )"),
        ("ab", "abscld", "c", f"|- ( {P} -> ( abs ` {AB} ) e. RR )"),
        ("gi", "cphngp", "", "|- ( W e. CPreHil -> W e. NrmGrp )"),
        ("g", "syl", "w gi"),
        ("nai", "nmcl", "v n",
         "|- ( ( W e. NrmGrp /\\ A e. V ) -> ( N ` A ) e. RR )"),
        ("na", "syl2anc", "g a nai"),
        ("nbi", "nmcl", "v n",
         "|- ( ( W e. NrmGrp /\\ B e. V ) -> ( N ` B ) e. RR )"),
        ("nb", "syl2anc", "g b nbi"),
        ("nn", "remulcld", "na nb", f"|- ( {P} -> {NAB} e. RR )"),
        ("l1i", "releabs", "",
         f"|- ( {AB} e. CC -> ( Re ` {AB} ) <_ ( abs ` {AB} ) )"),
        ("l1", "syl", "c l1i"),
        ("l2", "ipcau", "v h n",
         f"|- ( {P} -> ( abs ` {AB} ) <_ {NAB} )"),
        ("qed", "letrd", "re ab nn l1 l2"),
    ],
)

reipcom = dict(
    label="reipcom", lean="inner__re__symm", module=BASIC,
    text="The real part of an inner product does not depend on the order of "
    "the arguments.  Compare ~ cphipcj .",
    hyps=hyps("h v"),
    concl=f"|- ( {P} -> ( Re ` {AB} ) = ( Re ` ( B ., A ) ) )",
    steps=[
        ("c", "cphipcl", "v h", f"|- ( {P} -> {AB} e. CC )"),
        ("rji", "recj", "",
         f"|- ( {AB} e. CC -> ( Re ` ( * ` {AB} ) ) = ( Re ` {AB} ) )"),
        ("rj", "syl", "c rji"),
        ("cj", "cphipcj", "h v",
         f"|- ( {P} -> ( * ` {AB} ) = ( B ., A ) )"),
        ("f", "fveq2d", "cj",
         f"|- ( {P} -> ( Re ` ( * ` {AB} ) ) = ( Re ` ( B ., A ) ) )"),
        ("qed", "eqtr3d", "rj f"),
    ],
)

SQA = "( ( N ` A ) ^ 2 )"
SQB = "( ( N ` B ) ^ 2 )"
TR = f"( 2 x. ( Re ` {AB} ) )"
BA = "( B ., A )"
BB = "( B ., B )"
SUMC = f"( {AB} + {BA} )"


def sqsteps():
    """Returns steps shared by the expansions of squared norms."""
    return UNPACK + [
        ("lmi", "cphlmod", "", "|- ( W e. CPreHil -> W e. LMod )"),
        ("lm", "syl", "w lmi"),
        ("caai", "cphipcl", "v h",
         f"|- ( ( W e. CPreHil /\\ A e. V /\\ A e. V ) -> {AA} e. CC )"),
        ("caa", "syl3anc", "w a a caai"),
        ("cbbi", "cphipcl", "v h",
         f"|- ( ( W e. CPreHil /\\ B e. V /\\ B e. V ) -> {BB} e. CC )"),
        ("cbb", "syl3anc", "w b b cbbi"),
        ("cab", "cphipcl", "v h", f"|- ( {P} -> {AB} e. CC )"),
        ("cbai", "cphipcl", "v h",
         f"|- ( ( W e. CPreHil /\\ B e. V /\\ A e. V ) -> {BA} e. CC )"),
        ("cba", "syl3anc", "w b a cbai"),
        ("csum", "addcld", "cab cba", f"|- ( {P} -> {SUMC} e. CC )"),
        ("cj", "cphipcj", "h v", f"|- ( {P} -> ( * ` {AB} ) = {BA} )"),
        ("cj2", "oveq2d", "cj",
         f"|- ( {P} -> ( {AB} + ( * ` {AB} ) ) = {SUMC} )"),
        ("adi", "addcj", "",
         f"|- ( {AB} e. CC -> ( {AB} + ( * ` {AB} ) ) = {TR} )"),
        ("ad", "syl", "cab adi"),
        ("tr", "eqtr3d", "cj2 ad", f"|- ( {P} -> {SUMC} = {TR} )"),
        ("sai", "nmsq", "v h n", f"|- ( {P2} -> {SQA} = {AA} )"),
        ("sa", "syl2anc", "w a sai"),
        ("sa2", "eqcomd", "sa", f"|- ( {P} -> {AA} = {SQA} )"),
        ("sbi", "nmsq", "v h n",
         f"|- ( ( W e. CPreHil /\\ B e. V ) -> {SQB} = {BB} )"),
        ("sb", "syl2anc", "w b sbi"),
        ("sb2", "eqcomd", "sb", f"|- ( {P} -> {BB} = {SQB} )"),
    ]


SA = "( A .+ B )"
nmaddsq = dict(
    label="nmaddsq", lean="norm__add__sq", module=BASIC,
    text="Expansion of the square of the norm of a sum.  Compare ~ nmpar "
    "and ~ cphpyth .",
    hyps=hyps("v h p n"),
    concl=f"|- ( {P} -> ( ( N ` {SA} ) ^ 2 ) = "
    f"( ( {SQA} + {TR} ) + {SQB} ) )",
    steps=sqsteps() + [
        ("vai", "lmodvacl", "v p",
         f"|- ( ( W e. LMod /\\ A e. V /\\ B e. V ) -> {SA} e. V )"),
        ("va", "syl3anc", "lm a b vai"),
        ("s1i", "nmsq", "v h n",
         f"|- ( ( W e. CPreHil /\\ {SA} e. V ) -> "
         f"( ( N ` {SA} ) ^ 2 ) = ( {SA} ., {SA} ) )"),
        ("s1", "syl2anc", "w va s1i"),
        ("t1", "cph2di", "h v p w a b a b",
         f"|- ( {P} -> ( {SA} ., {SA} ) = ( ( {AA} + {BB} ) + {SUMC} ) )"),
        ("t2", "add32d", "caa cbb csum",
         f"|- ( {P} -> ( ( {AA} + {BB} ) + {SUMC} ) = "
         f"( ( {AA} + {SUMC} ) + {BB} ) )"),
        ("u1", "oveq12d", "sa2 tr",
         f"|- ( {P} -> ( {AA} + {SUMC} ) = ( {SQA} + {TR} ) )"),
        ("t3", "oveq12d", "u1 sb2",
         f"|- ( {P} -> ( ( {AA} + {SUMC} ) + {BB} ) = "
         f"( ( {SQA} + {TR} ) + {SQB} ) )"),
        ("t4", "3eqtrd", "s1 t1 t2",
         f"|- ( {P} -> ( ( N ` {SA} ) ^ 2 ) = "
         f"( ( {AA} + {SUMC} ) + {BB} ) )"),
        ("qed", "eqtrd", "t4 t3"),
    ],
)

SD = "( A .- B )"
nmsubsq = dict(
    label="nmsubsq", lean="norm__sub__sq", module=BASIC,
    text="Expansion of the square of the norm of a difference.  Compare "
    "~ nmaddsq .",
    hyps=hyps("v h m n"),
    concl=f"|- ( {P} -> ( ( N ` {SD} ) ^ 2 ) = "
    f"( ( {SQA} - {TR} ) + {SQB} ) )",
    steps=sqsteps() + [
        ("vai", "lmodvsubcl", "v m",
         f"|- ( ( W e. LMod /\\ A e. V /\\ B e. V ) -> {SD} e. V )"),
        ("va", "syl3anc", "lm a b vai"),
        ("s1i", "nmsq", "v h n",
         f"|- ( ( W e. CPreHil /\\ {SD} e. V ) -> "
         f"( ( N ` {SD} ) ^ 2 ) = ( {SD} ., {SD} ) )"),
        ("s1", "syl2anc", "w va s1i"),
        ("t1", "cph2subdi", "h v m w a b a b",
         f"|- ( {P} -> ( {SD} ., {SD} ) = ( ( {AA} + {BB} ) - {SUMC} ) )"),
        ("t2", "addsubd", "caa cbb csum",
         f"|- ( {P} -> ( ( {AA} + {BB} ) - {SUMC} ) = "
         f"( ( {AA} - {SUMC} ) + {BB} ) )"),
        ("u1", "oveq12d", "sa2 tr",
         f"|- ( {P} -> ( {AA} - {SUMC} ) = ( {SQA} - {TR} ) )"),
        ("t3", "oveq12d", "u1 sb2",
         f"|- ( {P} -> ( ( {AA} - {SUMC} ) + {BB} ) = "
         f"( ( {SQA} - {TR} ) + {SQB} ) )"),
        ("t4", "3eqtrd", "s1 t1 t2",
         f"|- ( {P} -> ( ( N ` {SD} ) ^ 2 ) = "
         f"( ( {AA} - {SUMC} ) + {BB} ) )"),
        ("qed", "eqtrd", "t4 t3"),
    ],
)

Q = f"( ph /\\ {AB} = 0 )"
cphpyth2 = dict(
    label="cphpyth2", lean=None, module=BASIC,
    text="The Pythagorean theorem for the difference of two orthogonal "
    "vectors.  Mathlib has it for real inner product spaces as "
    "norm__sub__sq__eq__norm__sq__add__norm__sq__real .  Compare ~ cphpyth .",
    hyps=hyps("v h m n w a b"),
    concl=f"|- ( {Q} -> ( ( N ` {SD} ) ^ 2 ) = ( {SQA} + {SQB} ) )",
    steps=[
        ("ei", "nmsubsq", "v h m n",
         f"|- ( {P} -> ( ( N ` {SD} ) ^ 2 ) = "
         f"( ( {SQA} - {TR} ) + {SQB} ) )"),
        ("e0", "syl3anc", "w a b ei",
         f"|- ( ph -> ( ( N ` {SD} ) ^ 2 ) = "
         f"( ( {SQA} - {TR} ) + {SQB} ) )"),
        ("e", "adantr", "e0", f"|- ( {Q} -> ( ( N ` {SD} ) ^ 2 ) = "
         f"( ( {SQA} - {TR} ) + {SQB} ) )"),
        ("z", "simpr", "", f"|- ( {Q} -> {AB} = 0 )"),
        ("rz", "fveq2d", "z", f"|- ( {Q} -> ( Re ` {AB} ) = ( Re ` 0 ) )"),
        ("r0", "re0", "", "|- ( Re ` 0 ) = 0"),
        ("r", "eqtrdi", "rz r0", f"|- ( {Q} -> ( Re ` {AB} ) = 0 )"),
        ("m2", "oveq2d", "r", f"|- ( {Q} -> {TR} = ( 2 x. 0 ) )"),
        ("m0", "2t0e0", "", "|- ( 2 x. 0 ) = 0"),
        ("mz", "eqtrdi", "m2 m0", f"|- ( {Q} -> {TR} = 0 )"),
        ("s", "oveq2d", "mz", f"|- ( {Q} -> ( {SQA} - {TR} ) = ( {SQA} - 0 ) )"),
        ("sai", "nmsq", "v h n", f"|- ( {P2} -> {SQA} = {AA} )"),
        ("sa", "syl2anc", "w a sai", f"|- ( ph -> {SQA} = {AA} )"),
        ("cai", "cphipcl", "v h",
         f"|- ( ( W e. CPreHil /\\ A e. V /\\ A e. V ) -> {AA} e. CC )"),
        ("ca", "syl3anc", "w a a cai"),
        ("cs", "eqeltrd", "sa ca", f"|- ( ph -> {SQA} e. CC )"),
        ("cs2", "adantr", "cs", f"|- ( {Q} -> {SQA} e. CC )"),
        ("s0", "subid1d", "cs2", f"|- ( {Q} -> ( {SQA} - 0 ) = {SQA} )"),
        ("s1", "eqtrd", "s s0", f"|- ( {Q} -> ( {SQA} - {TR} ) = {SQA} )"),
        ("s2", "oveq1d", "s1", f"|- ( {Q} -> ( ( {SQA} - {TR} ) + {SQB} ) "
         f"= ( {SQA} + {SQB} ) )"),
        ("qed", "eqtrd", "e s2"),
    ],
)

SP = f"( ( N ` {SA} ) ^ 2 )"
SM = f"( ( N ` {SD} ) ^ 2 )"
RE = f"( Re ` {AB} )"
X1 = f"( ( {SQA} + {TR} ) + {SQB} )"
X2 = f"( ( {SQA} - {TR} ) + {SQB} )"
cphreipval = dict(
    label="cphreipval",
    lean="re__inner__eq__norm__add__mul__self__sub__norm__sub__mul__self"
    "__div__four",
    module=BASIC,
    text="Polarization identity for the real part of an inner product.  "
    "Mathlib writes the squares as products.  Compare ~ cphipval2 .",
    hyps=hyps("v h p m n"),
    concl=f"|- ( {P} -> {RE} = ( ( {SP} - {SM} ) / 4 ) )",
    steps=UNPACK + [
        ("ep", "nmaddsq", "v h p n", f"|- ( {P} -> {SP} = {X1} )"),
        ("em", "nmsubsq", "v h m n", f"|- ( {P} -> {SM} = {X2} )"),
        ("d1", "oveq12d", "ep em",
         f"|- ( {P} -> ( {SP} - {SM} ) = ( {X1} - {X2} ) )"),
        ("sai", "nmsq", "v h n", f"|- ( {P2} -> {SQA} = {AA} )"),
        ("sa", "syl2anc", "w a sai"),
        ("caai", "cphipcl", "v h",
         f"|- ( ( W e. CPreHil /\\ A e. V /\\ A e. V ) -> {AA} e. CC )"),
        ("caa", "syl3anc", "w a a caai"),
        ("ca", "eqeltrd", "sa caa", f"|- ( {P} -> {SQA} e. CC )"),
        ("sbi", "nmsq", "v h n",
         f"|- ( ( W e. CPreHil /\\ B e. V ) -> {SQB} = {BB} )"),
        ("sb", "syl2anc", "w b sbi"),
        ("cbbi", "cphipcl", "v h",
         f"|- ( ( W e. CPreHil /\\ B e. V /\\ B e. V ) -> {BB} e. CC )"),
        ("cbb", "syl3anc", "w b b cbbi"),
        ("cb", "eqeltrd", "sb cbb", f"|- ( {P} -> {SQB} e. CC )"),
        ("cab", "cphipcl", "v h", f"|- ( {P} -> {AB} e. CC )"),
        ("rr", "recld", "cab", f"|- ( {P} -> {RE} e. RR )"),
        ("rc", "recnd", "rr", f"|- ( {P} -> {RE} e. CC )"),
        ("c2", "2cnd", "", f"|- ( {P} -> 2 e. CC )"),
        ("ct", "mulcld", "c2 rc", f"|- ( {P} -> {TR} e. CC )"),
        ("ca1", "addcld", "ca ct", f"|- ( {P} -> ( {SQA} + {TR} ) e. CC )"),
        ("ca2", "subcld", "ca ct", f"|- ( {P} -> ( {SQA} - {TR} ) e. CC )"),
        ("d2", "pnpcan2d", "ca1 ca2 cb",
         f"|- ( {P} -> ( {X1} - {X2} ) = "
         f"( ( {SQA} + {TR} ) - ( {SQA} - {TR} ) ) )"),
        ("d3", "pnncand", "ca ct ct",
         f"|- ( {P} -> ( ( {SQA} + {TR} ) - ( {SQA} - {TR} ) ) = "
         f"( {TR} + {TR} ) )"),
        ("d4", "2timesd", "ct", f"|- ( {P} -> ( 2 x. {TR} ) = "
         f"( {TR} + {TR} ) )"),
        ("d5", "mulassd", "c2 c2 rc",
         f"|- ( {P} -> ( ( 2 x. 2 ) x. {RE} ) = ( 2 x. {TR} ) )"),
        ("f4", "2t2e4", "", "|- ( 2 x. 2 ) = 4"),
        ("d6", "oveq1i", "f4",
         f"|- ( ( 2 x. 2 ) x. {RE} ) = ( 4 x. {RE} )"),
        ("d7", "eqtr3id", "d6 d5",
         f"|- ( {P} -> ( 4 x. {RE} ) = ( 2 x. {TR} ) )"),
        ("d8", "eqtrd", "d7 d4",
         f"|- ( {P} -> ( 4 x. {RE} ) = ( {TR} + {TR} ) )"),
        ("d9", "3eqtrd", "d1 d2 d3",
         f"|- ( {P} -> ( {SP} - {SM} ) = ( {TR} + {TR} ) )"),
        ("d10", "eqtr4d", "d9 d8",
         f"|- ( {P} -> ( {SP} - {SM} ) = ( 4 x. {RE} ) )"),
        ("q1", "oveq1d", "d10",
         f"|- ( {P} -> ( ( {SP} - {SM} ) / 4 ) = ( ( 4 x. {RE} ) / 4 ) )"),
        ("c4i", "4cn", "", "|- 4 e. CC"),
        ("c4", "a1i", "c4i", f"|- ( {P} -> 4 e. CC )"),
        ("n4i", "4ne0", "", "|- 4 =/= 0"),
        ("n4", "a1i", "n4i", f"|- ( {P} -> 4 =/= 0 )"),
        ("q2", "divcan3d", "rc c4 n4",
         f"|- ( {P} -> ( ( 4 x. {RE} ) / 4 ) = {RE} )"),
        ("q3", "eqtrd", "q1 q2",
         f"|- ( {P} -> ( ( {SP} - {SM} ) / 4 ) = {RE} )"),
        ("qed", "eqcomd", "q3"),
    ],
)

# cphreipval is verified but left out: its Mathlib name does not fit on a
# 79 character comment line of set.mm.
ALL = [cphneg1, cphneg2, ipgt0, reipcau, reipcom, nmaddsq, nmsubsq,
       cphpyth2]
