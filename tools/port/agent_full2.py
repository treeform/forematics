"""Full and faithful functors and split epimorphisms, from Mathlib."""
AUTHOR = "opus"
EM = "Mathlib.CategoryTheory.Functor.EpiMono"
FF2 = "( ( C Full D ) i^i ( C Faith D ) )"
GM = "( ( X G Y ) ` M )"
TD = "( ( F ` Y ) T ( F ` X ) )"
JD = "( ( F ` Y ) J ( F ` X ) )"
GK = "( ( Y G X ) ` k )"
QL = f"l {TD} {GM}"
QK = f"{GK} {TD} {GM}"
CX = "( ph /\\ k e. ( Y H X ) )"
RN = "ran ( Y G X )"

ffthsplitepi = dict(
    label="ffthsplitepi", lean="CategoryTheory.Functor.isSplitEpi__iff",
    module=EM,
    text="A fully faithful functor preserves and reflects split epimorphisms: "
    "the image of ` M ` has a section if and only if ` M ` has one.  "
    "Compare ~ fthsect .",
    hyps=[
        ("b", "|- B = ( Base ` C )"),
        ("h", "|- H = ( Hom ` C )"),
        ("j", "|- J = ( Hom ` D )"),
        ("f", f"|- ( ph -> F {FF2} G )"),
        ("x", "|- ( ph -> X e. B )"),
        ("y", "|- ( ph -> Y e. B )"),
        ("m", "|- ( ph -> M e. ( X H Y ) )"),
        ("s", "|- S = ( Sect ` C )"),
        ("t", "|- T = ( Sect ` D )"),
    ],
    dvlines=[
        "$d k l B $.  $d k l C $.  $d k l D $.  $d k l F $.  $d k l G $.",
        "$d k l H $.  $d k l J $.  $d k l M $.  $d k l S $.  $d k l T $.",
        "$d k l X $.  $d k l Y $.  $d k l ph $.  $d k l $.",
    ],
    concl=f"|- ( ph -> ( E. l e. {JD} {QL} <-> "
    "E. k e. ( Y H X ) k ( Y S X ) M ) )",
    steps=[
        ("bi", "brin", "", f"|- ( F {FF2} G <-> "
         "( F ( C Full D ) G /\\ F ( C Faith D ) G ) )"),
        ("fb", "sylib", "f bi"),
        ("fu", "simpld", "fb"),
        ("ft", "simprd", "fb"),
        ("fo", "fullfo", "b j h fu y x"),
        ("rn", "forn", "", f"|- ( ( Y G X ) : ( Y H X ) -onto-> {JD} -> "
         f"{RN} = {JD} )"),
        ("rn2", "syl", "fo rn"),
        ("r1", "rexeqdv", "rn2", f"|- ( ph -> ( E. l e. {RN} {QL} <-> "
         f"E. l e. {JD} {QL} ) )"),
        ("fn", "fofn", "", f"|- ( ( Y G X ) : ( Y H X ) -onto-> {JD} -> "
         "( Y G X ) Fn ( Y H X ) )"),
        ("fn2", "syl", "fo fn"),
        ("sub", "breq1", "", f"|- ( l = {GK} -> ( {QL} <-> {QK} ) )"),
        ("r2i", "rexrn", "sub", f"|- ( ( Y G X ) Fn ( Y H X ) -> "
         f"( E. l e. {RN} {QL} <-> E. k e. ( Y H X ) {QK} ) )"),
        ("r2", "syl", "fn2 r2i"),
        ("ft2", "adantr", "ft", f"|- ( {CX} -> F ( C Faith D ) G )"),
        ("x2", "adantr", "x", f"|- ( {CX} -> X e. B )"),
        ("y2", "adantr", "y", f"|- ( {CX} -> Y e. B )"),
        ("m2", "adantr", "m", f"|- ( {CX} -> M e. ( X H Y ) )"),
        ("k2", "simpr", "", f"|- ( {CX} -> k e. ( Y H X ) )"),
        ("fs", "fthsect", "b h ft2 y2 x2 k2 m2 s t"),
        ("r3", "rexbidva", "fs"),
        ("t1", "bitr3d", "r1 r2"),
        ("qed", "bitr4d", "t1 r3"),
    ],
)

ALL = [ffthsplitepi]
