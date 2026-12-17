"""Inner products in subcomplex pre-Hilbert spaces: symmetry of the
imaginary part and the absolute value, nonpositivity, polarization of the
real part and the Pythagorean equivalences, from Mathlib."""
import agent_ipcph as ipcph
from agent_ipcph import hyps, UNPACK, P, P2, AA, AB, BA, SQA, SQB, TR, RE
from agent_ipcph import SP, SM, X1, X2

AUTHOR = "opus"
BASIC = "Mathlib.Analysis.InnerProductSpace.Basic"


def swap(label, lean, text, fn, cj):
    """Packs a symmetry rule from the conjugate symmetry of the product."""
    lhs = f"( {fn} ` {AB} )"
    if fn == "Im":
        rhs = f"-u ( Im ` {BA} )"
    else:
        rhs = f"( {fn} ` {BA} )"
    return dict(
        label=label, lean=lean, module=BASIC, text=text,
        hyps=hyps("h v"),
        concl=f"|- ( {P} -> {lhs} = {rhs} )",
        steps=UNPACK + [
            ("cbai", "cphipcl", "v h",
             f"|- ( ( W e. CPreHil /\\ B e. V /\\ A e. V ) -> {BA} e. CC )"),
            ("cba", "syl3anc", "w b a cbai"),
            ("ci", cj, "",
             f"|- ( {BA} e. CC -> ( {fn} ` ( * ` {BA} ) ) = {rhs} )"),
            ("c", "syl", "cba ci"),
            ("jci", "cphipcj", "h v",
             f"|- ( ( W e. CPreHil /\\ B e. V /\\ A e. V ) -> "
             f"( * ` {BA} ) = {AB} )"),
            ("jc", "syl3anc", "w b a jci"),
            ("f", "fveq2d", "jc",
             f"|- ( {P} -> ( {fn} ` ( * ` {BA} ) ) = {lhs} )"),
            ("qed", "eqtr3d", "f c"),
        ],
    )


imipcom = swap(
    "imipcom", "inner__im__symm",
    "Swapping the arguments of an inner product negates its imaginary "
    "part.  Compare ~ reipcom .",
    "Im", "imcj",
)

absipcom = swap(
    "absipcom", "norm__inner__symm",
    "The absolute value of an inner product does not depend on the order "
    "of the arguments.  Compare ~ reipcom .",
    "abs", "abscj",
)

iple0 = dict(
    label="iple0", lean="re__inner__self__nonpos", module=BASIC,
    text="The inner product of a vector with itself is at most zero iff the "
    "vector is zero.  Mathlib takes the real part, which is not needed here "
    "by ~ reipcl .",
    hyps=hyps("v h z"),
    concl=f"|- ( {P2} -> ( {AA} <_ 0 <-> A = .0. ) )",
    steps=[
        ("r", "reipcl", "v h", f"|- ( {P2} -> {AA} e. RR )"),
        ("g", "ipge0", "v h", f"|- ( {P2} -> 0 <_ {AA} )"),
        ("zr", "0red", "", f"|- ( {P2} -> 0 e. RR )"),
        ("l3", "letri3d", "r zr",
         f"|- ( {P2} -> ( {AA} = 0 <-> ( {AA} <_ 0 /\\ 0 <_ {AA} ) ) )"),
        ("bt", "biantrud", "g",
         f"|- ( {P2} -> ( {AA} <_ 0 <-> ( {AA} <_ 0 /\\ 0 <_ {AA} ) ) )"),
        ("e1", "bitr4d", "bt l3"),
        ("e0", "cphipeq0", "h v z",
         f"|- ( {P2} -> ( {AA} = 0 <-> A = .0. ) )"),
        ("qed", "bitrd", "e1 e0"),
    ],
)

cphreipval = dict(
    ipcph.cphreipval, lean=None,
    text="Polarization identity for the real part of an inner product.  "
    "This is the Mathlib lemma in Mathlib.Analysis.InnerProductSpace.Basic "
    "whose name begins with re__inner__eq__norm__add__mul__self .  Mathlib "
    "writes the squares as products.  Compare ~ cphipval2 .",
)

# Steps shared by the two Pythagorean equivalences.
CORE = UNPACK + [
    ("sai", "nmsq", "v h n", f"|- ( {P2} -> {SQA} = {AA} )"),
    ("sa", "syl2anc", "w a sai"),
    ("caai", "cphipcl", "v h",
     f"|- ( ( W e. CPreHil /\\ A e. V /\\ A e. V ) -> {AA} e. CC )"),
    ("caa", "syl3anc", "w a a caai"),
    ("ca", "eqeltrd", "sa caa", f"|- ( {P} -> {SQA} e. CC )"),
    ("sbi", "nmsq", "v h n",
     f"|- ( ( W e. CPreHil /\\ B e. V ) -> {SQB} = ( B ., B ) )"),
    ("sb", "syl2anc", "w b sbi"),
    ("cbbi", "cphipcl", "v h",
     f"|- ( ( W e. CPreHil /\\ B e. V /\\ B e. V ) -> ( B ., B ) e. CC )"),
    ("cbb", "syl3anc", "w b b cbbi"),
    ("cb", "eqeltrd", "sb cbb", f"|- ( {P} -> {SQB} e. CC )"),
    ("cab", "cphipcl", "v h", f"|- ( {P} -> {AB} e. CC )"),
    ("rr", "recld", "cab", f"|- ( {P} -> {RE} e. RR )"),
    ("rc", "recnd", "rr", f"|- ( {P} -> {RE} e. CC )"),
    ("c2", "2cnd", "", f"|- ( {P} -> 2 e. CC )"),
    ("ct", "mulcld", "c2 rc", f"|- ( {P} -> {TR} e. CC )"),
    ("z0", "0cnd", "", f"|- ( {P} -> 0 e. CC )"),
    ("n2i", "2ne0", "", "|- 2 =/= 0"),
    ("n2", "a1i", "n2i", f"|- ( {P} -> 2 =/= 0 )"),
    ("e4", "mulcand", "rc z0 c2 n2",
     f"|- ( {P} -> ( {TR} = ( 2 x. 0 ) <-> {RE} = 0 ) )"),
    ("f0", "2t0e0", "", "|- ( 2 x. 0 ) = 0"),
    ("f1", "eqeq2i", "f0", f"|- ( {TR} = ( 2 x. 0 ) <-> {TR} = 0 )"),
    ("e5", "bitr3id", "f1 e4", f"|- ( {P} -> ( {TR} = 0 <-> {RE} = 0 ) )"),
]
SUM = f"( {SQA} + {SQB} )"
A1 = f"( {SQA} + {TR} )"
A2 = f"( {SQA} - {TR} )"

cphpythre = dict(
    label="cphpythre", lean=None, module=BASIC,
    text="The Pythagorean theorem as an equivalence: the squared norms add "
    "iff the real part of the inner product is zero.  Mathlib has it for "
    "real inner product spaces as "
    "norm__add__sq__eq__norm__sq__add__norm__sq__iff__real__inner__eq__zero "
    ".  Compare ~ cphpyth and ~ nmaddsq .",
    hyps=hyps("v h p n"),
    concl=f"|- ( {P} -> ( {SP} = {SUM} <-> {RE} = 0 ) )",
    steps=CORE + [
        ("ep", "nmaddsq", "v h p n", f"|- ( {P} -> {SP} = {X1} )"),
        ("e1", "eqeq1d", "ep",
         f"|- ( {P} -> ( {SP} = {SUM} <-> {X1} = {SUM} ) )"),
        ("ca1", "addcld", "ca ct", f"|- ( {P} -> {A1} e. CC )"),
        ("e2", "addcan2d", "ca1 ca cb",
         f"|- ( {P} -> ( {X1} = {SUM} <-> {A1} = {SQA} ) )"),
        ("e3i", "addid0", "",
         f"|- ( ( {SQA} e. CC /\\ {TR} e. CC ) -> "
         f"( {A1} = {SQA} <-> {TR} = 0 ) )"),
        ("e3", "syl2anc", "ca ct e3i"),
        ("t", "3bitrd", "e1 e2 e3",
         f"|- ( {P} -> ( {SP} = {SUM} <-> {TR} = 0 ) )"),
        ("qed", "bitrd", "t e5"),
    ],
)

cphpyth2re = dict(
    label="cphpyth2re", lean=None, module=BASIC,
    text="The Pythagorean theorem for a difference as an equivalence: the "
    "squared norms add iff the real part of the inner product is zero.  "
    "Mathlib has it for real inner product spaces as "
    "norm__sub__sq__eq__norm__sq__add__norm__sq__iff__real__inner__eq__zero "
    ".  Compare ~ cphpyth2 and ~ nmsubsq .",
    hyps=hyps("v h m n"),
    concl=f"|- ( {P} -> ( {SM} = {SUM} <-> {RE} = 0 ) )",
    steps=CORE + [
        ("em", "nmsubsq", "v h m n", f"|- ( {P} -> {SM} = {X2} )"),
        ("e1", "eqeq1d", "em",
         f"|- ( {P} -> ( {SM} = {SUM} <-> {X2} = {SUM} ) )"),
        ("ca2", "subcld", "ca ct", f"|- ( {P} -> {A2} e. CC )"),
        ("e2", "addcan2d", "ca2 ca cb",
         f"|- ( {P} -> ( {X2} = {SUM} <-> {A2} = {SQA} ) )"),
        ("s0", "subid1d", "ca", f"|- ( {P} -> ( {SQA} - 0 ) = {SQA} )"),
        ("s1", "eqeq2d", "s0",
         f"|- ( {P} -> ( {A2} = ( {SQA} - 0 ) <-> {A2} = {SQA} ) )"),
        ("s2i", "subcan", "",
         f"|- ( ( {SQA} e. CC /\\ {TR} e. CC /\\ 0 e. CC ) -> "
         f"( {A2} = ( {SQA} - 0 ) <-> {TR} = 0 ) )"),
        ("s2", "syl3anc", "ca ct z0 s2i"),
        ("e3", "bitr3d", "s1 s2"),
        ("t", "3bitrd", "e1 e2 e3",
         f"|- ( {P} -> ( {SM} = {SUM} <-> {TR} = 0 ) )"),
        ("qed", "bitrd", "t e5"),
    ],
)

ALL = [imipcom, absipcom, iple0, cphreipval, cphpythre, cphpyth2re]
