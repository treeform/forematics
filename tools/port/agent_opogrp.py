"""Comparing a difference with its mirror in an ordered group."""
AUTHOR = "opus"
MGRP = "Mathlib.Algebra.Order.Group.Unbundled.Basic"
LT = "( lt ` G )"
PL = "( +g ` G )"
OP = "( oppG ` G )"
XX = f"( X {PL} X )"
YY = f"( Y {PL} Y )"
NX = "( I ` X )"

ogrpsubleinv = dict(
    label="ogrpsubleinv", lean="div__le__inv__mul__iff", module=MGRP,
    text="In a left and right ordered group, ` X ` minus ` Y ` is below "
    "the inverse of ` X ` plus ` Y ` iff ` X ` is below ` Y ` .  Compare "
    "~ ogrpsubleswap .",
    hyps=[
        ("b", "|- B = ( Base ` G )"),
        ("l", "|- .<_ = ( le ` G )"),
        ("m", "|- .- = ( -g ` G )"),
        ("i", "|- I = ( invg ` G )"),
        ("g", "|- ( ph -> G e. oGrp )"),
        ("o", f"|- ( ph -> {OP} e. oGrp )"),
        ("x", "|- ( ph -> X e. B )"),
        ("y", "|- ( ph -> Y e. B )"),
    ],
    concl=f"|- ( ph -> ( ( X .- Y ) .<_ ( {NX} {PL} Y ) <-> X .<_ Y ) )",
    steps=[
        ("p", "eqid", "", f"|- {PL} = {PL}"),
        ("s", "eqid", "", f"|- {LT} = {LT}"),
        ("io", "isogrp", "",
         "|- ( G e. oGrp <-> ( G e. Grp /\\ G e. oMnd ) )"),
        ("gm0", "simprbi", "io"),
        ("gm", "syl", "g gm0"),
        ("gr0", "simplbi", "io"),
        ("gr", "syl", "g gr0"),
        ("io2", "isogrp", "", f"|- ( {OP} e. oGrp <-> ( {OP} e. Grp /\\ "
         f"{OP} e. oMnd ) )"),
        ("om0", "simprbi", "io2"),
        ("om", "syl", "o om0"),
        ("ot", "omndtos", "", "|- ( G e. oMnd -> G e. Toset )"),
        ("ts", "syl", "gm ot"),
        ("tp", "tospos", "", "|- ( G e. Toset -> G e. Poset )"),
        ("po", "syl", "ts tp"),
        ("a0", "ogrpaddinvle", "b l p i", f"|- ( ( ( G e. oGrp /\\ {OP} e. "
         "oGrp ) /\\ ( X e. B /\\ Y e. B ) /\\ ( Y e. B /\\ X e. B ) ) -> "
         f"( ( X {PL} ( I ` Y ) ) .<_ ( {NX} {PL} Y ) <-> {XX} .<_ {YY} ) )"),
        ("a", "syl222anc", "g o x y y x a0"),
        ("v0", "grpsubval", "b p i m", "|- ( ( X e. B /\\ Y e. B ) -> "
         f"( X .- Y ) = ( X {PL} ( I ` Y ) ) )"),
        ("v1", "syl2anc", "x y v0"),
        ("v", "breq1d", "v1", f"|- ( ph -> ( ( X .- Y ) .<_ ( {NX} {PL} Y "
         f") <-> ( X {PL} ( I ` Y ) ) .<_ ( {NX} {PL} Y ) ) )"),
        ("c", "bitrd", "v a"),
        ("xx0", "grpcl", "b p", f"|- ( ( G e. Grp /\\ X e. B /\\ X e. B ) "
         f"-> {XX} e. B )"),
        ("xx", "syl3anc", "gr x x xx0"),
        ("yy0", "grpcl", "b p", f"|- ( ( G e. Grp /\\ Y e. B /\\ Y e. B ) "
         f"-> {YY} e. B )"),
        ("yy", "syl3anc", "gr y y yy0"),
        ("fg", "adantr", "g", f"|- ( ( ph /\\ Y {LT} X ) -> G e. oGrp )"),
        ("fo", "adantr", "o", f"|- ( ( ph /\\ Y {LT} X ) -> {OP} e. oGrp )"),
        ("fx", "adantr", "x", f"|- ( ( ph /\\ Y {LT} X ) -> X e. B )"),
        ("fy", "adantr", "y", f"|- ( ( ph /\\ Y {LT} X ) -> Y e. B )"),
        ("fh", "simpr", "", f"|- ( ( ph /\\ Y {LT} X ) -> Y {LT} X )"),
        ("f1", "ogrpadd2lt", "b s p fg fo fy fx fy fx fh fh",
         f"|- ( ( ph /\\ Y {LT} X ) -> {YY} {LT} {XX} )"),
        ("f2", "ex", "f1"),
        ("n0", "pltnle", "b l s", f"|- ( ( ( G e. Poset /\\ {YY} e. B /\\ "
         f"{XX} e. B ) /\\ {YY} {LT} {XX} ) -> -. {XX} .<_ {YY} )"),
        ("n1", "ex", "n0"),
        ("n2", "syl3anc", "po yy xx n1"),
        ("f3", "syld", "f2 n2"),
        ("t0", "tltnle", "b l s", f"|- ( ( G e. Toset /\\ Y e. B /\\ "
         f"X e. B ) -> ( Y {LT} X <-> -. X .<_ Y ) )"),
        ("t1", "syl3anc", "ts y x t0"),
        ("f4", "sylbird", "t1 f3"),
        ("fw", "con4d", "f4"),
        ("bm", "adantr", "gm", "|- ( ( ph /\\ X .<_ Y ) -> G e. oMnd )"),
        ("bo", "adantr", "om", f"|- ( ( ph /\\ X .<_ Y ) -> {OP} e. oMnd )"),
        ("bx", "adantr", "x", "|- ( ( ph /\\ X .<_ Y ) -> X e. B )"),
        ("by", "adantr", "y", "|- ( ( ph /\\ X .<_ Y ) -> Y e. B )"),
        ("bh", "simpr", "", "|- ( ( ph /\\ X .<_ Y ) -> X .<_ Y )"),
        ("b1", "omndadd2rd", "b l p bm by bx bx by bh bh bo",
         f"|- ( ( ph /\\ X .<_ Y ) -> {XX} .<_ {YY} )"),
        ("bw", "ex", "b1"),
        ("k", "impbid", "fw bw"),
        ("qed", "bitrd", "c k"),
    ],
)

ALL = [ogrpsubleinv]
