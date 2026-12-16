"""Linear independence: empty families and nonzero members."""
AUTHOR = "opus"
LDEFS = "Mathlib.LinearAlgebra.LinearIndependent.Defs"
LBASIC = "Mathlib.LinearAlgebra.LinearIndependent.Basic"
BBASIC = "Mathlib.LinearAlgebra.Basis.Basic"
NZ = "( W e. LMod /\\ L e. NzRing )"
BW = "( Base ` W )"
SW = "( Scalar ` W )"
NS = f"( ( Base ` {SW} ) \\ {{ ( 0g ` {SW} ) }} )"
DV = ["$d k x V $.", "$d k x W $."]
EQIDS = [
    ("eb", "eqid", "", f"|- {BW} = {BW}"),
    ("ev", "eqid", "", "|- ( .s ` W ) = ( .s ` W )"),
    ("ek", "eqid", "", "|- ( LSpan ` W ) = ( LSpan ` W )"),
    ("es", "eqid", "", f"|- {SW} = {SW}"),
    ("en", "eqid", "", f"|- ( Base ` {SW} ) = ( Base ` {SW} )"),
    ("ez", "eqid", "", f"|- ( 0g ` {SW} ) = ( 0g ` {SW} )"),
]

lindsempty = dict(
    label="lindsempty", lean="linearIndependent__empty", module=LDEFS,
    text="The empty set is linearly independent.",
    hyps=[],
    concl="|- ( W e. V -> (/) e. ( LIndS ` W ) )",
    dvlines=DV,
    steps=EQIDS + [
        ("i", "islinds2", "eb ev ek es en ez",
         "|- ( W e. V -> ( (/) e. ( LIndS ` W ) <-> "
         f"( (/) C_ {BW} /\\ A. x e. (/) A. k e. {NS}\n"
         "-. ( k ( .s ` W ) x ) e. ( ( LSpan ` W ) ` ( (/) \\ { x } ) ) "
         ") ) )"),
        ("a", "0ss", "", f"|- (/) C_ {BW}"),
        ("r", "ral0", "",
         f"|- A. x e. (/) A. k e. {NS}\n"
         "-. ( k ( .s ` W ) x ) e. ( ( LSpan ` W ) ` ( (/) \\ { x } ) )"),
        ("c", "pm3.2i", "a r"),
        ("qed", "mpbiri", "c i"),
    ],
)

lindf0 = dict(
    label="lindf0", lean="linearIndependent__empty__type", module=LDEFS,
    text="The empty family is linearly independent.",
    hyps=[],
    concl="|- ( W e. V -> (/) LIndF W )",
    dvlines=DV,
    steps=EQIDS + [
        ("e", "0ex", ""),
        ("f", "f0", "", f"|- (/) : (/) --> {BW}"),
        ("i", "islindf2", "eb ev ek es en ez",
         f"|- ( ( W e. V /\\ (/) e. _V /\\ (/) : (/) --> {BW} ) -> "
         f"( (/) LIndF W <-> A. x e. (/) A. k e. {NS}\n"
         "-. ( k ( .s ` W ) ( (/) ` x ) ) e. ( ( LSpan ` W ) ` "
         "( (/) \" ( (/) \\ { x } ) ) ) ) )"),
        ("i2", "mp3an23", "e f i"),
        ("r", "ral0", "",
         f"|- A. x e. (/) A. k e. {NS}\n"
         "-. ( k ( .s ` W ) ( (/) ` x ) ) e. ( ( LSpan ` W ) ` "
         "( (/) \" ( (/) \\ { x } ) ) )"),
        ("qed", "mpbiri", "r i2"),
    ],
)

PF = f"( {NZ} /\\ F LIndF W /\\ E e. dom F )"
DE = "( F \" ( dom F \\ { E } ) )"
lindfn0 = dict(
    label="lindfn0", lean="LinearIndependent.ne__zero", module=LDEFS,
    text="A linearly independent family in a module over a nonzero ring "
    "has no zero member.  Compare ~ lindfind2 .",
    hyps=[("z", "|- .0. = ( 0g ` W )"), ("l", "|- L = ( Scalar ` W )")],
    concl=f"|- ( {PF} -> ( F ` E ) =/= .0. )",
    steps=[
        ("w", "simp1l", "", f"|- ( {PF} -> W e. LMod )"),
        ("li", "simp2", "", f"|- ( {PF} -> F LIndF W )"),
        ("eb", "eqid", "", f"|- {BW} = {BW}"),
        ("ek", "eqid", "", "|- ( LSpan ` W ) = ( LSpan ` W )"),
        ("es", "eqid", "", "|- ( LSubSp ` W ) = ( LSubSp ` W )"),
        ("nm", "lindfind2", "ek l",
         f"|- ( {PF} -> -. ( F ` E ) e. ( ( LSpan ` W ) ` {DE} ) )"),
        ("ff0", "lindff", "eb",
         f"|- ( ( F LIndF W /\\ W e. LMod ) -> F : dom F --> {BW} )"),
        ("ff", "syl2anc", "li w ff0"),
        ("fr0", "frn", "", f"|- ( F : dom F --> {BW} -> ran F C_ {BW} )"),
        ("fr", "syl", "ff fr0"),
        ("is", "imassrn", "", f"|- {DE} C_ ran F"),
        ("sb", "sstrid", "is fr"),
        ("sp0", "lspcl", "eb es ek",
         f"|- ( ( W e. LMod /\\ {DE} C_ {BW} ) -> "
         f"( ( LSpan ` W ) ` {DE} ) e. ( LSubSp ` W ) )"),
        ("sp", "syl2anc", "w sb sp0"),
        ("z00", "lss0cl", "z es",
         f"|- ( ( W e. LMod /\\ ( ( LSpan ` W ) ` {DE} ) e. "
         f"( LSubSp ` W ) ) -> .0. e. ( ( LSpan ` W ) ` {DE} ) )"),
        ("z0", "syl2anc", "w sp z00"),
        ("n10", "nelne2", "",
         f"|- ( ( .0. e. ( ( LSpan ` W ) ` {DE} ) /\\ "
         f"-. ( F ` E ) e. ( ( LSpan ` W ) ` {DE} ) ) -> "
         ".0. =/= ( F ` E ) )"),
        ("n1", "syl2anc", "z0 nm n10"),
        ("qed", "necomd", "n1"),
    ],
)

PS = f"( {NZ} /\\ F e. ( LIndS ` W ) /\\ E e. F )"
FE = "( F \\ { E } )"
lindsn0 = dict(
    label="lindsn0", lean="LinearIndepOn.ne__zero", module=LDEFS,
    text="A linearly independent set in a module over a nonzero ring does "
    "not contain zero.  This generalizes ~ 0nellinds from vector spaces.",
    hyps=[("z", "|- .0. = ( 0g ` W )"), ("l", "|- L = ( Scalar ` W )")],
    concl=f"|- ( {PS} -> E =/= .0. )",
    steps=[
        ("w", "simp1l", "", f"|- ( {PS} -> W e. LMod )"),
        ("li", "simp2", "", f"|- ( {PS} -> F e. ( LIndS ` W ) )"),
        ("eb", "eqid", "", f"|- {BW} = {BW}"),
        ("ek", "eqid", "", "|- ( LSpan ` W ) = ( LSpan ` W )"),
        ("es", "eqid", "", "|- ( LSubSp ` W ) = ( LSubSp ` W )"),
        ("nm", "lindsind2", "ek l",
         f"|- ( {PS} -> -. E e. ( ( LSpan ` W ) ` {FE} ) )"),
        ("fb0", "linds1", "eb",
         f"|- ( F e. ( LIndS ` W ) -> F C_ {BW} )"),
        ("fb", "syl", "li fb0"),
        ("ds", "difss", "", f"|- {FE} C_ F"),
        ("sb", "sstrid", "ds fb"),
        ("sp0", "lspcl", "eb es ek",
         f"|- ( ( W e. LMod /\\ {FE} C_ {BW} ) -> "
         f"( ( LSpan ` W ) ` {FE} ) e. ( LSubSp ` W ) )"),
        ("sp", "syl2anc", "w sb sp0"),
        ("z00", "lss0cl", "z es",
         f"|- ( ( W e. LMod /\\ ( ( LSpan ` W ) ` {FE} ) e. "
         f"( LSubSp ` W ) ) -> .0. e. ( ( LSpan ` W ) ` {FE} ) )"),
        ("z0", "syl2anc", "w sp z00"),
        ("n10", "nelne2", "",
         f"|- ( ( .0. e. ( ( LSpan ` W ) ` {FE} ) /\\ "
         f"-. E e. ( ( LSpan ` W ) ` {FE} ) ) -> .0. =/= E )"),
        ("n1", "syl2anc", "z0 nm n10"),
        ("qed", "necomd", "n1"),
    ],
)

PN = f"( {NZ} /\\ F LIndF W /\\ ( E e. dom F /\\ -. E e. S ) )"
SD = "( S i^i dom F )"
lindfnsp = dict(
    label="lindfnsp", lean="LinearIndependent.notMem__span__image",
    module=LBASIC,
    text="In a linearly independent family over a nonzero ring, no member "
    "is in the span of the image of a set of indices not containing its "
    "own.  This extends ~ lindfind2 .",
    hyps=[("k", "|- K = ( LSpan ` W )"), ("l", "|- L = ( Scalar ` W )")],
    concl=f"|- ( {PN} -> -. ( F ` E ) e. ( K ` ( F \" S ) ) )",
    steps=[
        ("p1", "simp1", "", f"|- ( {PN} -> {NZ} )"),
        ("w", "simp1l", "", f"|- ( {PN} -> W e. LMod )"),
        ("li", "simp2", "", f"|- ( {PN} -> F LIndF W )"),
        ("e", "simp3l", "", f"|- ( {PN} -> E e. dom F )"),
        ("ns", "simp3r", "", f"|- ( {PN} -> -. E e. S )"),
        ("a0", "lindfind2", "k l",
         f"|- ( ( {NZ} /\\ F LIndF W /\\ E e. dom F ) -> "
         f"-. ( F ` E ) e. ( K ` {DE} ) )"),
        ("a1", "syl3anc", "p1 li e a0"),
        ("ii", "inss2", "", f"|- {SD} C_ dom F"),
        ("ii2", "a1i", "ii", f"|- ( {PN} -> {SD} C_ dom F )"),
        ("el", "elinel1", "", f"|- ( E e. {SD} -> E e. S )"),
        ("el2", "con3i", "el"),
        ("el3", "syl", "ns el2"),
        ("sd", "ssdifsn", "",
         f"|- ( {SD} C_ ( dom F \\ {{ E }} ) <-> "
         f"( {SD} C_ dom F /\\ -. E e. {SD} ) )"),
        ("sub", "sylanbrc", "ii2 el3 sd"),
        ("im0", "imass2", "",
         f"|- ( {SD} C_ ( dom F \\ {{ E }} ) -> "
         f"( F \" {SD} ) C_ {DE} )"),
        ("im", "syl", "sub im0"),
        ("id", "imaindm", "", f"|- ( F \" S ) = ( F \" {SD} )"),
        ("im2", "eqsstrid", "id im"),
        ("eb", "eqid", "", f"|- {BW} = {BW}"),
        ("ff0", "lindff", "eb",
         f"|- ( ( F LIndF W /\\ W e. LMod ) -> F : dom F --> {BW} )"),
        ("ff", "syl2anc", "li w ff0"),
        ("fr0", "frn", "", f"|- ( F : dom F --> {BW} -> ran F C_ {BW} )"),
        ("fr", "syl", "ff fr0"),
        ("is", "imassrn", "", f"|- {DE} C_ ran F"),
        ("sb", "sstrid", "is fr"),
        ("ls0", "lspss", "eb k",
         f"|- ( ( W e. LMod /\\ {DE} C_ {BW} /\\ ( F \" S ) C_ {DE} ) "
         f"-> ( K ` ( F \" S ) ) C_ ( K ` {DE} ) )"),
        ("ls", "syl3anc", "w sb im2 ls0"),
        ("sn", "ssneld", "ls",
         f"|- ( {PN} -> ( -. ( F ` E ) e. ( K ` {DE} ) -> "
         f"-. ( F ` E ) e. ( K ` ( F \" S ) ) ) )"),
        ("qed", "mpd", "a1 sn"),
    ],
)

PB = "( ( W e. LMod /\\ .1. =/= .0. ) /\\ B e. J /\\ E e. B )"
BE = "( B \\ { E } )"
lbsn0 = dict(
    label="lbsn0", lean="Module.Basis.ne__zero", module=BBASIC,
    text="A basis of a module over a nonzero ring does not contain zero.  "
    "Compare ~ lbsind2 .",
    hyps=[("j", "|- J = ( LBasis ` W )"), ("f", "|- F = ( Scalar ` W )"),
          ("o", "|- .1. = ( 1r ` F )"), ("z", "|- .0. = ( 0g ` F )"),
          ("y", "|- Z = ( 0g ` W )")],
    concl=f"|- ( {PB} -> E =/= Z )",
    steps=[
        ("w", "simp1l", "", f"|- ( {PB} -> W e. LMod )"),
        ("bj", "simp2", "", f"|- ( {PB} -> B e. J )"),
        ("eb", "eqid", "", f"|- {BW} = {BW}"),
        ("ek", "eqid", "", "|- ( LSpan ` W ) = ( LSpan ` W )"),
        ("es", "eqid", "", "|- ( LSubSp ` W ) = ( LSubSp ` W )"),
        ("nm", "lbsind2", "j ek f o z",
         f"|- ( {PB} -> -. E e. ( ( LSpan ` W ) ` {BE} ) )"),
        ("fb0", "lbsss", "eb j", f"|- ( B e. J -> B C_ {BW} )"),
        ("fb", "syl", "bj fb0"),
        ("ds", "difss", "", f"|- {BE} C_ B"),
        ("sb", "sstrid", "ds fb"),
        ("sp0", "lspcl", "eb es ek",
         f"|- ( ( W e. LMod /\\ {BE} C_ {BW} ) -> "
         f"( ( LSpan ` W ) ` {BE} ) e. ( LSubSp ` W ) )"),
        ("sp", "syl2anc", "w sb sp0"),
        ("z00", "lss0cl", "y es",
         f"|- ( ( W e. LMod /\\ ( ( LSpan ` W ) ` {BE} ) e. "
         f"( LSubSp ` W ) ) -> Z e. ( ( LSpan ` W ) ` {BE} ) )"),
        ("z0", "syl2anc", "w sp z00"),
        ("n10", "nelne2", "",
         f"|- ( ( Z e. ( ( LSpan ` W ) ` {BE} ) /\\ "
         f"-. E e. ( ( LSpan ` W ) ` {BE} ) ) -> Z =/= E )"),
        ("n1", "syl2anc", "z0 nm n10"),
        ("qed", "necomd", "n1"),
    ],
)

ALL = [lindsempty, lindf0, lindfn0, lindsn0, lindfnsp, lbsn0]
