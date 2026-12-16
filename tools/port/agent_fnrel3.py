"""Function update, from Mathlib.Logic.Function.Basic.  Mathlib's
Function.update f a b is written ( F sSet <. X , Y >. ) here, see ~ setsval ;
update_self is ~ fvsetsid , update_eq_self is ~ setsidvald (with a slot),
update_idem is ~ setsabs and update_comm is ~ setscom ."""
AUTHOR = "opus"
BASIC = "Mathlib.Logic.Function.Basic"


def thm(label, lean, text, concl, steps, hyps=(), module=BASIC, dv=()):
    """Packs one theorem."""
    return dict(
        label=label, lean=lean, module=module, text=text, hyps=list(hyps),
        concl=concl, steps=list(steps), dvlines=list(dv),
    )


UPD = "( F sSet <. X , Y >. )"
RES = "( F |` ( _V \\ { X } ) )"
UN = f"( {RES} u. {{ <. X , Y >. }} )"
P1 = "( F e. V /\\ Y e. W /\\ Z =/= X )"
C1 = f"( {P1} /\\ Z e. _V )"
fvsetsne = thm(
    "fvsetsne", "Function.update__of__ne",
    "The value of the structure replacement function at an argument other "
    "than the replaced one is the old value.  Compare ~ fvsetsid .",
    f"|- ( {P1} -> ( {UPD} ` Z ) = ( F ` Z ) )",
    [
        ("a1", "simp1", "", f"|- ( {P1} -> F e. V )"),
        ("a2", "simp2", "", f"|- ( {P1} -> Y e. W )"),
        ("a3", "setsval", "", f"|- ( ( F e. V /\\ Y e. W ) -> "
         f"{UPD} = {UN} )"),
        ("a", "syl2anc", "a1 a2 a3"),
        ("b", "fveq1d", "a", f"|- ( {P1} -> ( {UPD} ` Z ) = "
         f"( {UN} ` Z ) )"),
        ("c1", "simp3", "", f"|- ( {P1} -> Z =/= X )"),
        ("c2", "necomd", "c1"),
        ("c3", "fvunsn", "", f"|- ( X =/= Z -> ( {UN} ` Z ) = "
         f"( {RES} ` Z ) )"),
        ("c", "syl", "c2 c3"),
        ("d", "eqtrd", "b c"),
        ("e1", "simpr", "", f"|- ( {C1} -> Z e. _V )"),
        ("e2", "simpl3", "", f"|- ( {C1} -> Z =/= X )"),
        ("e3", "eldifsn", "", "|- ( Z e. ( _V \\ { X } ) <-> "
         "( Z e. _V /\\ Z =/= X ) )"),
        ("e4", "sylanbrc", "e1 e2 e3"),
        ("e5", "fvres", "", "|- ( Z e. ( _V \\ { X } ) -> "
         f"( {RES} ` Z ) = ( F ` Z ) )"),
        ("e6", "syl", "e4 e5"),
        ("e", "ex", "e6"),
        ("f1", "fvprc", "", f"|- ( -. Z e. _V -> ( {RES} ` Z ) = (/) )"),
        ("f2", "fvprc", "", "|- ( -. Z e. _V -> ( F ` Z ) = (/) )"),
        ("f3", "eqtr4d", "f1 f2"),
        ("f", "a1i", "f3", f"|- ( {P1} -> ( -. Z e. _V -> "
         f"( {RES} ` Z ) = ( F ` Z ) ) )"),
        ("g", "pm2.61d", "e f"),
        ("qed", "eqtrd", "d g"),
    ],
)

FX = "( F ` X )"
UPX = f"( F sSet <. X , {FX} >. )"
P2 = "( F e. V /\\ Fun F /\\ X e. dom F )"
UPZ = "( F sSet <. X , Z >. )"
P3 = "( ( F e. V /\\ X e. U ) /\\ ( Y e. W /\\ Z e. T ) )"
setsinj = thm(
    "setsinj", "Function.update__injective",
    "The structure replacement function is one-to-one in the new value.  "
    "Compare ~ fvsetsid .",
    f"|- ( {P3} -> ( {UPD} = {UPZ} -> Y = Z ) )",
    [
        ("a", "fveq1", "", f"|- ( {UPD} = {UPZ} -> ( {UPD} ` X ) = "
         f"( {UPZ} ` X ) )"),
        ("b1", "simpll", "", f"|- ( {P3} -> F e. V )"),
        ("b2", "simplr", "", f"|- ( {P3} -> X e. U )"),
        ("b3", "simprl", "", f"|- ( {P3} -> Y e. W )"),
        ("b4", "simprr", "", f"|- ( {P3} -> Z e. T )"),
        ("b5", "fvsetsid", "", "|- ( ( F e. V /\\ X e. U /\\ Y e. W ) -> "
         f"( {UPD} ` X ) = Y )"),
        ("b", "syl3anc", "b1 b2 b3 b5"),
        ("c5", "fvsetsid", "", "|- ( ( F e. V /\\ X e. U /\\ Z e. T ) -> "
         f"( {UPZ} ` X ) = Z )"),
        ("c", "syl3anc", "b1 b2 b4 c5"),
        ("d", "eqeq12d", "b c"),
        ("qed", "imbitrid", "a d"),
    ],
)

P4 = f"( {P2} /\\ Y e. W )"
setsfvidb = thm(
    "setsfvidb", "Function.update__eq__self__iff",
    "Replacing the value of a function at a point of its domain leaves the "
    "function unchanged iff the new value is the old one.  Compare "
    "~ setsidvald and ~ fvsetsid .",
    f"|- ( {P4} -> ( {UPD} = F <-> Y = {FX} ) )",
    [
        ("a1", "fveq1", "", f"|- ( {UPD} = F -> ( {UPD} ` X ) = {FX} )"),
        ("a2", "simpl1", "", f"|- ( {P4} -> F e. V )"),
        ("a3", "simpl3", "", f"|- ( {P4} -> X e. dom F )"),
        ("a4", "simpr", "", f"|- ( {P4} -> Y e. W )"),
        ("a5", "fvsetsid", "", "|- ( ( F e. V /\\ X e. dom F /\\ Y e. W ) "
         f"-> ( {UPD} ` X ) = Y )"),
        ("a6", "syl3anc", "a2 a3 a4 a5"),
        ("a7", "eqeq1d", "a6", f"|- ( {P4} -> ( ( {UPD} ` X ) = {FX} <-> "
         f"Y = {FX} ) )"),
        ("a", "imbitrid", "a1 a7"),
        ("b1", "opeq2", "", f"|- ( Y = {FX} -> <. X , Y >. = "
         f"<. X , {FX} >. )"),
        ("b2", "oveq2d", "b1", f"|- ( Y = {FX} -> {UPD} = {UPX} )"),
        ("c1", "eqid", "", "|- Slot X = Slot X"),
        ("c2", "simp1", "", f"|- ( {P2} -> F e. V )"),
        ("c3", "simp2", "", f"|- ( {P2} -> Fun F )"),
        ("c4", "simp3", "", f"|- ( {P2} -> X e. dom F )"),
        ("c5", "setsidvald", "c1 c2 c3 c4", f"|- ( {P2} -> F = "
         "( F sSet <. X , ( Slot X ` F ) >. ) )"),
        ("c6", "strfvnd", "c1 c2", f"|- ( {P2} -> ( Slot X ` F ) = {FX} )"),
        ("c7", "opeq2d", "c6", f"|- ( {P2} -> <. X , ( Slot X ` F ) >. = "
         f"<. X , {FX} >. )"),
        ("c8", "oveq2d", "c7", f"|- ( {P2} -> "
         f"( F sSet <. X , ( Slot X ` F ) >. ) = {UPX} )"),
        ("c9", "eqtr2d", "c5 c8"),
        ("b4", "adantr", "c9", f"|- ( {P4} -> {UPX} = F )"),
        ("b5", "eqeq1d", "b2", f"|- ( Y = {FX} -> ( {UPD} = F <-> "
         f"{UPX} = F ) )"),
        ("b", "syl5ibrcom", "b4 b5"),
        ("qed", "impbid", "a b"),
    ],
)

ALL = [fvsetsne, setsinj, setsfvidb]
