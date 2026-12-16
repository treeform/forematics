"""Column forms of the alternating and zero row determinant theorems."""
AUTHOR = "opus"
DET = "Mathlib.LinearAlgebra.Matrix.Determinant.Basic"
HD = ("d", "|- D = ( N maDet R )")
HZ = ("z", "|- .0. = ( 0g ` R )")
HR = ("r", "|- ( ph -> R e. CRing )")
HI = ("i", "|- ( ph -> I e. N )")
EQ = "A. a e. N ( a X I ) = ( a X J )"
TQ = "A. a e. N ( I tpos X a ) = ( J tpos X a )"

mdetcalt = dict(
    label="mdetcalt", lean="Matrix.det__zero__of__column__eq", module=DET,
    text="The determinant of a matrix with two equal columns is zero.  "
    "Compare ~ mdetralt .",
    hyps=[HD, ("a", "|- A = ( N Mat R )"), ("b", "|- B = ( Base ` A )"),
          HZ, HR, ("x", "|- ( ph -> X e. B )"), HI,
          ("j", "|- ( ph -> J e. N )"), ("ij", "|- ( ph -> I =/= J )"),
          ("eq", f"|- ( ph -> {EQ} )")],
    concl="|- ( ph -> ( D ` X ) = .0. )",
    dvlines=["$d a I $.", "$d a J $.", "$d a N $.", "$d a X $."],
    steps=[
        ("tx", "mattposcl", "a b", "|- ( X e. B -> tpos X e. B )"),
        ("tx2", "syl", "x tx"),
        ("o1", "ovtpos", "", "|- ( I tpos X a ) = ( a X I )"),
        ("o2", "ovtpos", "", "|- ( J tpos X a ) = ( a X J )"),
        ("o3", "eqeq12i", "o1 o2"),
        ("o4", "ralbii", "o3", f"|- ( {TQ} <-> {EQ} )"),
        ("o5", "sylibr", "eq o4"),
        ("al", "mdetralt", "d a b z r tx2 i j ij o5",
         "|- ( ph -> ( D ` tpos X ) = .0. )"),
        ("tp", "mdettpos", "d a b",
         "|- ( ( R e. CRing /\\ X e. B ) -> "
         "( D ` tpos X ) = ( D ` X ) )"),
        ("tp2", "syl2anc", "r x tp"),
        ("qed", "eqtr3d", "tp2 al"),
    ],
)

M = "( i e. N , j e. N |-> if ( j = I , .0. , X ) )"
MT = "( j e. N , i e. N |-> if ( j = I , .0. , X ) )"
BA = "( Base ` ( N Mat R ) )"
C3 = "( ph /\\ i e. N /\\ j e. N )"
mdetc0 = dict(
    label="mdetc0", lean="Matrix.det__eq__zero__of__column__eq__zero",
    module=DET,
    text="The determinant of a matrix with a column containing only zeros "
    "is zero.  Compare ~ mdetr0 .",
    hyps=[HD, ("k", "|- K = ( Base ` R )"), HZ, HR,
          ("n", "|- ( ph -> N e. Fin )"),
          ("x", f"|- ( {C3} -> X e. K )"), HI],
    concl=f"|- ( ph -> ( D ` {M} ) = .0. )",
    dvlines=["$d i j $."] + [f"$d i j {v} $." for v in
                              ("ph", "I", "K", "N", "R", ".0.")],
    steps=[
        ("ae", "eqid", "", "|- ( N Mat R ) = ( N Mat R )"),
        ("be", "eqid", "", f"|- {BA} = {BA}"),
        ("rr", "crngring", "", "|- ( R e. CRing -> R e. Ring )"),
        ("r2", "syl", "r rr"),
        ("zk", "ring0cl", "k z", "|- ( R e. Ring -> .0. e. K )"),
        ("zk2", "syl", "r2 zk"),
        ("zk3", "3ad2ant1", "zk2", f"|- ( {C3} -> .0. e. K )"),
        ("ic", "ifcld", "zk3 x",
         f"|- ( {C3} -> if ( j = I , .0. , X ) e. K )"),
        ("mb", "matbas2d", "ae k be n r ic", f"|- ( ph -> {M} e. {BA} )"),
        ("tp", "mdettpos", "d ae be",
         f"|- ( ( R e. CRing /\\ {M} e. {BA} ) -> "
         f"( D ` tpos {M} ) = ( D ` {M} ) )"),
        ("tp2", "syl2anc", "r mb tp"),
        ("mi", "eqid", "", f"|- {M} = {M}"),
        ("tm", "tposmpo", "mi", f"|- tpos {M} = {MT}"),
        ("tf", "fveq2i", "tm", f"|- ( D ` tpos {M} ) = ( D ` {MT} )"),
        ("x2", "3com23", "x", "|- ( ( ph /\\ j e. N /\\ i e. N ) -> X e. K )"),
        ("r0", "mdetr0", "d k z r n x2 i",
         f"|- ( ph -> ( D ` {MT} ) = .0. )"),
        ("e1", "eqtrid", "tf r0"),
        ("qed", "eqtr3d", "tp2 e1"),
    ],
)

ALL = [mdetcalt, mdetc0]
