"""Subspaces meeting the kernel of a module homomorphism only in zero."""
AUTHOR = "opus"
SKER = "Mathlib.Algebra.Module.Submodule.Ker"
C = "( F e. ( S LMHom T ) /\\ P e. L )"
K = "( `' F \" { .0. } )"
I = f"( P i^i {K} )"
FX = "( F ` x ) = .0."
RB = f"{{ x e. P | {FX} }}"
CX = f"( {C} /\\ x e. P )"
BT = "( Base ` T )"

lmhmdisjker = dict(
    label="lmhmdisjker", lean="LinearMap.disjoint__ker", module=SKER,
    text="A subspace meets the kernel of a homomorphism of left modules "
    "only in zero iff the homomorphism maps no nonzero vector of the "
    "subspace to zero.  Compare ~ kerf1ghm .",
    hyps=[("b", "|- B = ( Base ` S )"), ("l", "|- L = ( LSubSp ` S )"),
          ("z", "|- Z = ( 0g ` S )"), ("o", "|- .0. = ( 0g ` T )")],
    concl=f"|- ( {C} -> ( {I} = {{ Z }} <-> "
    f"A. x e. P ( {FX} -> x = Z ) ) )",
    dvlines=[f"$d x {v} $." for v in ("B", "F", "L", "P", "S", "T", "Z",
                                      ".0.")],
    steps=[
        ("h", "simpl", "", f"|- ( {C} -> F e. ( S LMHom T ) )"),
        ("p", "simpr", "", f"|- ( {C} -> P e. L )"),
        ("ct", "eqid", "", f"|- {BT} = {BT}"),
        ("f0", "lmhmf", "b ct",
         f"|- ( F e. ( S LMHom T ) -> F : B --> {BT} )"),
        ("f", "syl", "h f0"),
        ("fn0", "ffn", "", f"|- ( F : B --> {BT} -> F Fn B )"),
        ("fn", "syl", "f fn0"),
        ("pb0", "lssss", "b l", "|- ( P e. L -> P C_ B )"),
        ("pb", "syl", "p pb0"),
        ("i1", "dfin5", "", f"|- {I} = {{ x e. P | x e. {K} }}"),
        ("xb", "sselda", "pb", f"|- ( {CX} -> x e. B )"),
        ("fnx", "adantr", "fn", f"|- ( {CX} -> F Fn B )"),
        ("fi", "fniniseg", "",
         f"|- ( F Fn B -> ( x e. {K} <-> ( x e. B /\\ {FX} ) ) )"),
        ("fi2", "syl", "fnx fi"),
        ("bt", "biantrurd", "xb",
         f"|- ( {CX} -> ( {FX} <-> ( x e. B /\\ {FX} ) ) )"),
        ("e", "bitr4d", "fi2 bt"),
        ("rb", "rabbidva", "e",
         f"|- ( {C} -> {{ x e. P | x e. {K} }} = {RB} )"),
        ("i2", "eqtrid", "i1 rb"),
        ("s", "lmhmlmod1", "", f"|- ( F e. ( S LMHom T ) -> S e. LMod )"),
        ("s2", "syl", "h s"),
        ("zp0", "lss0cl", "z l",
         "|- ( ( S e. LMod /\\ P e. L ) -> Z e. P )"),
        ("zp", "syl2anc", "s2 p zp0"),
        ("zb0", "lmod0vcl", "b z", "|- ( S e. LMod -> Z e. B )"),
        ("zb", "syl", "s2 zb0"),
        ("f00", "lmhm0", "z o",
         "|- ( F e. ( S LMHom T ) -> ( F ` Z ) = .0. )"),
        ("f0z", "syl", "h f00"),
        ("zki", "fniniseg", "",
         f"|- ( F Fn B -> ( Z e. {K} <-> ( Z e. B /\\ ( F ` Z ) = .0. ) ) )"),
        ("zk1", "syl", "fn zki"),
        ("zk2", "jca", "zb f0z"),
        ("zk", "mpbird", "zk2 zk1"),
        ("zi", "elind", "zp zk"),
        ("sn", "snssd", "zi"),
        ("eq", "eqss", "",
         f"|- ( {I} = {{ Z }} <-> ( {I} C_ {{ Z }} /\\ {{ Z }} C_ {I} ) )"),
        ("bd", "biantrud", "sn",
         f"|- ( {C} -> ( {I} C_ {{ Z }} <-> "
         f"( {I} C_ {{ Z }} /\\ {{ Z }} C_ {I} ) ) )"),
        ("e3", "bitr4id", "eq bd"),
        ("ss", "sseq1d", "i2",
         f"|- ( {C} -> ( {I} C_ {{ Z }} <-> {RB} C_ {{ Z }} ) )"),
        ("rs", "rabss", "",
         f"|- ( {RB} C_ {{ Z }} <-> A. x e. P ( {FX} -> x e. {{ Z }} ) )"),
        ("vs", "velsn", "", "|- ( x e. { Z } <-> x = Z )"),
        ("vi", "imbi2i", "vs",
         f"|- ( ( {FX} -> x e. {{ Z }} ) <-> ( {FX} -> x = Z ) )"),
        ("vr", "ralbii", "vi",
         f"|- ( A. x e. P ( {FX} -> x e. {{ Z }} ) <-> "
         f"A. x e. P ( {FX} -> x = Z ) )"),
        ("r2", "bitri", "rs vr"),
        ("e4", "bitrd", "e3 ss"),
        ("qed", "bitrdi", "e4 r2"),
    ],
)

ALL = [lmhmdisjker]
