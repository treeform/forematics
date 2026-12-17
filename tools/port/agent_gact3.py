"""A group element maps an orbit onto itself, from Mathlib's
Mathlib.GroupTheory.GroupAction.Basic."""
AUTHOR = "opus"
GBASIC = "Mathlib.GroupTheory.GroupAction.Basic"
HB = ("b", "|- X = ( Base ` G )")
# The newlines keep the hypothesis lines under 80 characters, as in gaorb.
HO = ("o", "|- .~ = { <. x , y >. |\n      "
      "( { x , y } C_ Y /\\ E. g e. X ( g .(+) x ) = y ) }")
GA = ".(+) e. ( G GrpAct Y )"
C2 = f"( {GA} /\\ B e. X )"
O = "[ A ] .~"
FB = "( z e. Y |-> ( B .(+) z ) )"
N = "( invg ` G )"
Z = f"( ( {N} ` B ) .(+) w )"
EX = f"E. z e. {O} w = ( B .(+) z )"
E = f"( {C2} /\\ w e. {O} )"
GC = f"( {C2} /\\ z e. {O} )"
VARS = ("A", "B", "G", "X", "Y", ".(+)", ".~")
DV = [f"$d g x y z w {v} $." for v in VARS] + ["$d g x y z w $."]

gaorbima = dict(
    label="gaorbima", lean="MulAction.smul__orbit", module=GBASIC,
    text="Acting by a fixed group element maps an orbit onto itself.  Image "
    "form of ~ gaorbcl .",
    dvlines=DV,
    hyps=[HO, HB],
    concl=f"|- ( {C2} -> ( {FB} \" {O} ) = {O} )",
    steps=[
        ("ga", "simpl", "", f"|- ( {C2} -> {GA} )"),
        ("er0", "gaorber", "o b", f"|- ( {GA} -> .~ Er Y )"),
        ("er", "syl", "ga er0"),
        ("ss", "ecss", "er", f"|- ( {C2} -> {O} C_ Y )"),
        ("i1", "mptima", "", f"|- ( {FB} \" {O} ) = "
         f"ran ( z e. ( Y i^i {O} ) |-> ( B .(+) z ) )"),
        ("in0", "sseqin2", "", f"|- ( {O} C_ Y <-> ( Y i^i {O} ) = {O} )"),
        ("in", "sylib", "ss in0"),
        ("mp", "mpteq1d", "in", f"|- ( {C2} -> "
         f"( z e. ( Y i^i {O} ) |-> ( B .(+) z ) ) = "
         f"( z e. {O} |-> ( B .(+) z ) ) )"),
        ("rn", "rneqd", "mp"),
        ("i2", "eqtrid", "i1 rn"),
        ("i3", "eqid", "", f"|- ( z e. {O} |-> ( B .(+) z ) ) = "
         f"( z e. {O} |-> ( B .(+) z ) )"),
        ("i4", "rnmpt", "i3", f"|- ran ( z e. {O} |-> ( B .(+) z ) ) = "
         f"{{ w | {EX} }}"),
        ("i5", "eqtrdi", "i2 i4"),
        ("ega", "simpll", "", f"|- ( {E} -> {GA} )"),
        ("ebx", "simplr", "", f"|- ( {E} -> B e. X )"),
        ("ey", "simpr", "", f"|- ( {E} -> w e. {O} )"),
        ("gagrp0", "gagrp", "", f"|- ( {GA} -> G e. Grp )"),
        ("eg", "syl", "ega gagrp0"),
        ("ni0", "eqid", "", f"|- {N} = {N}"),
        ("ni", "grpinvcl", "b ni0", f"|- ( ( G e. Grp /\\ B e. X ) -> "
         f"( {N} ` B ) e. X )"),
        ("en", "syl2anc", "eg ebx ni"),
        ("cl0", "gaorbcl", "o b", f"|- ( ( ( {GA} /\\ w e. {O} ) /\\ "
         f"( {N} ` B ) e. X ) -> {Z} e. {O} )"),
        ("w", "syl21anc", "ega ey en cl0"),
        ("eyy", "sselda", "ss", f"|- ( {E} -> w e. Y )"),
        ("sse", "adantr", "ss", f"|- ( {E} -> {O} C_ Y )"),
        ("ezy", "sseldd", "sse w"),
        ("iv0", "gainveq", "b ni0", f"|- ( ( {GA} /\\ ( B e. X /\\ w e. Y "
         f"/\\ {Z} e. Y ) ) -> ( {Z} = {Z} <-> w = ( B .(+) {Z} ) ) )"),
        ("iv", "syl13anc", "ega ebx eyy ezy iv0"),
        ("zz", "eqidd", "", f"|- ( {E} -> {Z} = {Z} )"),
        ("eqc", "mpbid", "zz iv"),
        ("r1", "oveq2", "", f"|- ( z = {Z} -> ( B .(+) z ) = "
         f"( B .(+) {Z} ) )"),
        ("r2", "eqeq2d", "r1", f"|- ( z = {Z} -> ( w = ( B .(+) z ) <-> "
         f"w = ( B .(+) {Z} ) ) )"),
        ("r3", "rspcev", "r2", f"|- ( ( {Z} e. {O} /\\ "
         f"w = ( B .(+) {Z} ) ) -> {EX} )"),
        ("r4", "syl2anc", "w eqc r3"),
        ("fw", "ex", "r4"),
        ("gga", "simpll", "", f"|- ( {GC} -> {GA} )"),
        ("gbx", "simplr", "", f"|- ( {GC} -> B e. X )"),
        ("gx", "simpr", "", f"|- ( {GC} -> z e. {O} )"),
        ("gcl0", "gaorbcl", "o b", f"|- ( ( ( {GA} /\\ z e. {O} ) /\\ "
         f"B e. X ) -> ( B .(+) z ) e. {O} )"),
        ("gw", "syl21anc", "gga gx gbx gcl0"),
        ("gb0", "eleq1a", "", f"|- ( ( B .(+) z ) e. {O} -> "
         f"( w = ( B .(+) z ) -> w e. {O} ) )"),
        ("gbb", "syl", "gw gb0"),
        ("bw", "rexlimdva", "gbb"),
        ("ib", "impbid", "fw bw"),
        ("ab", "eqabdv", "ib"),
        ("qed", "eqtr4d", "i5 ab"),
    ],
)

ALL = [gaorbima]
