"""Conjugates and quotients of commuting group elements (Mathlib Commute).

Mathlib's ` Commute a b ` is written here as the hypothesis
` ( X .+ Y ) = ( Y .+ X ) ` , as in ~ mndmulgcomr .
"""
AUTHOR = "opus"
CBASIC = "Mathlib.Algebra.Group.Commute.Basic"
NAMES = {
    "b": "|- B = ( Base ` G )",
    "p": "|- .+ = ( +g ` G )",
    "i": "|- I = ( invg ` G )",
    "m": "|- .- = ( -g ` G )",
}


def thm(label, lean, text, hyps, ante, concl, steps):
    """Packs one closed theorem ` ( ante -> concl ) ` ."""
    return dict(
        label=label, lean=lean, module=CBASIC, text=text,
        hyps=[(c, NAMES[c]) for c in hyps],
        concl=f"|- ( {ante} -> {concl} )", steps=steps,
    )


def add(a, b):
    """Returns the sum of two expressions."""
    return f"( {a} .+ {b} )"


def sub(a, b):
    """Returns the difference of two expressions."""
    return f"( {a} .- {b} )"


def inv(a):
    """Returns the inverse of an expression."""
    return f"( I ` {a} )"


def com(a, b):
    """Returns the statement that two expressions commute."""
    return f"{add(a, b)} = {add(b, a)}"


def conj(a):
    """Returns the conjugate of an expression by ` Z ` ."""
    return sub(add("Z", a), "Z")


C3 = "( G e. Grp /\\ ( X e. B /\\ Y e. B /\\ Z e. B ) )"


def conjsum(pre, u, v):
    """Steps proving that a sum of conjugates is the conjugate of the sum."""
    zu, zv = add("Z", u), add("Z", v)
    cu = conj(u)
    return [
        (pre + "zu0", "grpcl", "b p", f"|- ( ( G e. Grp /\\ Z e. B /\\ "
         f"{u} e. B ) -> {zu} e. B )"),
        (pre + "zu", "syl3anc", f"g z {u.lower()} {pre}zu0"),
        (pre + "zv0", "grpcl", "b p", f"|- ( ( G e. Grp /\\ Z e. B /\\ "
         f"{v} e. B ) -> {zv} e. B )"),
        (pre + "zv", "syl3anc", f"g z {v.lower()} {pre}zv0"),
        (pre + "cu0", "grpsubcl", "b m", f"|- ( ( G e. Grp /\\ {zu} e. B "
         f"/\\ Z e. B ) -> {cu} e. B )"),
        (pre + "cu", "syl3anc", f"g {pre}zu z {pre}cu0"),
        (pre + "s0", "grpaddsubass", "b p m", f"|- ( ( G e. Grp /\\ ( {cu} "
         f"e. B /\\ {zv} e. B /\\ Z e. B ) ) -> {sub(add(cu, zv), 'Z')} = "
         f"{add(cu, conj(v))} )"),
        (pre + "s", "syl13anc", f"g {pre}cu {pre}zv z {pre}s0"),
        (pre + "a0", "grpassd", f"b p g {pre}cu z {v.lower()}"),
        (pre + "n0", "grpnpcan", "b p m", f"|- ( ( G e. Grp /\\ {zu} e. B "
         f"/\\ Z e. B ) -> {add(cu, 'Z')} = {zu} )"),
        (pre + "n", "syl3anc", f"g {pre}zu z {pre}n0"),
        (pre + "n1", "oveq1d", pre + "n", f"|- ( {C3} -> "
         f"{add(add(cu, 'Z'), v)} = {add(zu, v)} )"),
        (pre + "a1", "grpassd", f"b p g z {u.lower()} {v.lower()}"),
        (pre + "k1", "eqtr3d", f"{pre}a0 {pre}n1"),
        (pre + "k2", "eqtrd", f"{pre}k1 {pre}a1"),
        (pre + "k3", "oveq1d", pre + "k2", f"|- ( {C3} -> "
         f"{sub(add(cu, zv), 'Z')} = {sub(add('Z', add(u, v)), 'Z')} )"),
        (pre + "e", "eqtr3d", f"{pre}s {pre}k3"),
    ]


XY, YX = add("X", "Y"), add("Y", "X")
ZXY, ZYX = add("Z", XY), add("Z", YX)

grpcomconjb = thm(
    "grpcomconjb", "Commute.conj__iff",
    "The conjugates of two group elements by the same element commute "
    "exactly when the elements do.  Compare ~ conjghm .",
    "bpm", C3, f"( {com(conj('X'), conj('Y'))} <-> {com('X', 'Y')} )",
    [
        ("g", "simpl", "", f"|- ( {C3} -> G e. Grp )"),
        ("x", "simpr1", "", f"|- ( {C3} -> X e. B )"),
        ("y", "simpr2", "", f"|- ( {C3} -> Y e. B )"),
        ("z", "simpr3", "", f"|- ( {C3} -> Z e. B )"),
    ] + conjsum("e", "X", "Y") + conjsum("f", "Y", "X") + [
        ("q1", "eqeq12d", "ee fe"),
        ("xy0", "grpcl", "b p", "|- ( ( G e. Grp /\\ X e. B /\\ Y e. B ) -> "
         f"{XY} e. B )"),
        ("xy", "syl3anc", "g x y xy0"),
        ("yx0", "grpcl", "b p", "|- ( ( G e. Grp /\\ Y e. B /\\ X e. B ) -> "
         f"{YX} e. B )"),
        ("yx", "syl3anc", "g y x yx0"),
        ("zxy0", "grpcl", "b p", f"|- ( ( G e. Grp /\\ Z e. B /\\ {XY} e. B "
         f") -> {ZXY} e. B )"),
        ("zxy", "syl3anc", "g z xy zxy0"),
        ("zyx0", "grpcl", "b p", f"|- ( ( G e. Grp /\\ Z e. B /\\ {YX} e. B "
         f") -> {ZYX} e. B )"),
        ("zyx", "syl3anc", "g z yx zyx0"),
        ("q20", "grpsubrcan", "b m", f"|- ( ( G e. Grp /\\ ( {ZXY} e. B /\\ "
         f"{ZYX} e. B /\\ Z e. B ) ) -> ( {sub(ZXY, 'Z')} = {sub(ZYX, 'Z')} "
         f"<-> {ZXY} = {ZYX} ) )"),
        ("q2", "syl13anc", "g zxy zyx z q20"),
        ("q30", "grplcan", "b p", f"|- ( ( G e. Grp /\\ ( {XY} e. B /\\ "
         f"{YX} e. B /\\ Z e. B ) ) -> ( {ZXY} = {ZYX} <-> {XY} = {YX} ) )"),
        ("q3", "syl13anc", "g xy yx z q30"),
        ("qed", "3bitrd", "q1 q2 q3"),
    ],
)

E4 = "( G e. Grp /\\ ( X e. B /\\ Y e. B ) /\\ ( Z e. B /\\ W e. B ) )"
IY, IZ, IW = inv("Y"), inv("Z"), inv("W")
S4 = f"( {E4} /\\ ( {com('Z', 'W')} /\\ {com('Y', IZ)} ) )"
ZW = add("Z", "W")


def sel(ante, extra):
    """Steps selecting the group and the four elements from ` ante ` ."""
    return [
        ("g", "simpl1", "", f"|- ( {ante} -> G e. Grp )"),
        ("x", "simpl2l", "", f"|- ( {ante} -> X e. B )"),
        ("y", "simpl2r", "", f"|- ( {ante} -> Y e. B )"),
        ("z", "simpl3l", "", f"|- ( {ante} -> Z e. B )"),
        ("w", "simpl3r", "", f"|- ( {ante} -> W e. B )"),
        ("gm0", "grpmnd", "", "|- ( G e. Grp -> G e. Mnd )"),
        ("gm", "syl", "g gm0"),
    ] + [
        (f"i{v.lower()}", "grpinvcld", f"b i g {v.lower()}",
         f"|- ( {ante} -> {inv(v)} e. B )")
        for v in extra
    ]


def subval(name, ante, a, b):
    """Step writing ` ( a .- b ) ` as ` ( a .+ ( I ` b ) ) ` ."""
    return [
        (name + "0", "grpsubval", "b p i m", f"|- ( ( {a} e. B /\\ {b} e. B "
         f") -> {sub(a, b)} = {add(a, inv(b))} )"),
        (name, "syl2anc", f"{a.lower()} {b.lower()} {name}0"),
    ]


grpcomsub4 = thm(
    "grpcomsub4", "Commute.mul__div__mul__comm",
    "Rearrange a difference of sums in a group, given that ` Z ` and ` W ` "
    "commute and that ` Y ` commutes with the inverse of ` Z ` .  Compare "
    "~ ablsub4 .",
    "bpim", S4, f"{sub(XY, ZW)} = {add(sub('X', 'Z'), sub('Y', 'W'))}",
    sel(S4, "ZW") + [
        ("h1", "simprl", "", f"|- ( {S4} -> {com('Z', 'W')} )"),
        ("h2", "simprr", "", f"|- ( {S4} -> {com('Y', IZ)} )"),
        ("h2r", "eqcomd", "h2"),
        ("r1", "mnd4g", "b p gm x iz y iw h2r"),
    ] + subval("sz", S4, "X", "Z") + subval("sw", S4, "Y", "W") + [
        ("l1", "oveq12d", "sz sw", f"|- ( {S4} -> "
         f"{add(sub('X', 'Z'), sub('Y', 'W'))} = "
         f"{add(add('X', IZ), add('Y', IW))} )"),
        ("ia0", "grpinvadd", "b p i", "|- ( ( G e. Grp /\\ W e. B /\\ "
         f"Z e. B ) -> {inv(add('W', 'Z'))} = {add(IZ, IW)} )"),
        ("ia", "syl3anc", "g w z ia0"),
        ("cw", "eqcomd", "h1"),
        ("cf", "fveq2d", "cw", f"|- ( {S4} -> {inv(add('W', 'Z'))} = "
         f"{inv(ZW)} )"),
        ("i2", "eqtr3d", "ia cf"),
        ("xy0", "grpcl", "b p", "|- ( ( G e. Grp /\\ X e. B /\\ Y e. B ) -> "
         f"{XY} e. B )"),
        ("xy", "syl3anc", "g x y xy0"),
        ("zw0", "grpcl", "b p", "|- ( ( G e. Grp /\\ Z e. B /\\ W e. B ) -> "
         f"{ZW} e. B )"),
        ("zw", "syl3anc", "g z w zw0"),
        ("s30", "grpsubval", "b p i m", f"|- ( ( {XY} e. B /\\ {ZW} e. B ) "
         f"-> {sub(XY, ZW)} = {add(XY, inv(ZW))} )"),
        ("s3", "syl2anc", "xy zw s30"),
        ("r2", "oveq2d", "i2", f"|- ( {S4} -> {add(XY, add(IZ, IW))} = "
         f"{add(XY, inv(ZW))} )"),
        ("k1", "eqtrd", "l1 r1"),
        ("k2", "eqtrd", "k1 r2"),
        ("k3", "eqtr4d", "k2 s3"),
        ("qed", "eqcomd", "k3"),
    ],
)

T4 = (f"( {E4} /\\ ( {com('Y', 'Z')} /\\ {com(IY, 'W')} /\\ "
      f"{com(IZ, 'W')} ) )")
XW = add("X", "W")

grpcomsubsub4 = thm(
    "grpcomsubsub4", "Commute.div__div__div__comm",
    "Swap the middle terms of a difference of differences in a group, given "
    "that ` Y ` and ` Z ` commute and that ` W ` commutes with the inverses "
    "of ` Y ` and ` Z ` .  Compare ~ ablsubsub4com .",
    "bpim", T4, f"{sub(sub('X', 'Y'), sub('Z', 'W'))} = "
    f"{sub(sub('X', 'Z'), sub('Y', 'W'))}",
    sel(T4, "YZ") + [
        ("h1", "simpr1", "", f"|- ( {T4} -> {com('Y', 'Z')} )"),
        ("h2", "simpr2", "", f"|- ( {T4} -> {com(IY, 'W')} )"),
        ("h3", "simpr3", "", f"|- ( {T4} -> {com(IZ, 'W')} )"),
    ] + [
        (f"d{a.lower()}{b.lower()}", "grpsubcld", f"b m g {a.lower()} "
         f"{b.lower()}", f"|- ( {T4} -> {sub(a, b)} e. B )")
        for a, b in ["XY", "ZW", "XZ", "YW"]
    ] + [
        ("sl0", "grpsubval", "b p i m", f"|- ( ( {sub('X', 'Y')} e. B /\\ "
         f"{sub('Z', 'W')} e. B ) -> {sub(sub('X', 'Y'), sub('Z', 'W'))} = "
         f"{add(sub('X', 'Y'), inv(sub('Z', 'W')))} )"),
        ("sl", "syl2anc", "dxy dzw sl0"),
        ("ig0", "grpinvsub", "b m i", "|- ( ( G e. Grp /\\ Z e. B /\\ "
         f"W e. B ) -> {inv(sub('Z', 'W'))} = {sub('W', 'Z')} )"),
        ("ig", "syl3anc", "g z w ig0"),
        ("l2", "oveq2d", "ig", f"|- ( {T4} -> "
         f"{add(sub('X', 'Y'), inv(sub('Z', 'W')))} = "
         f"{add(sub('X', 'Y'), sub('W', 'Z'))} )"),
    ] + subval("sxy", T4, "X", "Y") + subval("swz", T4, "W", "Z") + [
        ("l3", "oveq12d", "sxy swz", f"|- ( {T4} -> "
         f"{add(sub('X', 'Y'), sub('W', 'Z'))} = "
         f"{add(add('X', IY), add('W', IZ))} )"),
        ("l4", "mnd4g", "b p gm x iy w iz h2"),
        ("sr0", "grpsubval", "b p i m", f"|- ( ( {sub('X', 'Z')} e. B /\\ "
         f"{sub('Y', 'W')} e. B ) -> {sub(sub('X', 'Z'), sub('Y', 'W'))} = "
         f"{add(sub('X', 'Z'), inv(sub('Y', 'W')))} )"),
        ("sr", "syl2anc", "dxz dyw sr0"),
        ("jg0", "grpinvsub", "b m i", "|- ( ( G e. Grp /\\ Y e. B /\\ "
         f"W e. B ) -> {inv(sub('Y', 'W'))} = {sub('W', 'Y')} )"),
        ("jg", "syl3anc", "g y w jg0"),
        ("r2", "oveq2d", "jg", f"|- ( {T4} -> "
         f"{add(sub('X', 'Z'), inv(sub('Y', 'W')))} = "
         f"{add(sub('X', 'Z'), sub('W', 'Y'))} )"),
    ] + subval("sxz", T4, "X", "Z") + subval("swy", T4, "W", "Y") + [
        ("r3", "oveq12d", "sxz swy", f"|- ( {T4} -> "
         f"{add(sub('X', 'Z'), sub('W', 'Y'))} = "
         f"{add(add('X', IZ), add('W', IY))} )"),
        ("r4", "mnd4g", "b p gm x iz w iy h3"),
        ("m0", "grpcominvinvb", "b p i", "|- ( ( G e. Grp /\\ Y e. B /\\ "
         f"Z e. B ) -> ( {com(IY, IZ)} <-> {com('Y', 'Z')} ) )"),
        ("mm", "syl3anc", "g y z m0"),
        ("mc", "mpbird", "h1 mm"),
        ("m2", "oveq2d", "mc", f"|- ( {T4} -> {add(XW, add(IY, IZ))} = "
         f"{add(XW, add(IZ, IY))} )"),
        ("a1", "eqtrd", "sl l2"),
        ("a2", "eqtrd", "a1 l3"),
        ("a3", "eqtrd", "a2 l4"),
        ("a4", "eqtrd", "a3 m2"),
        ("c1", "eqtrd", "sr r2"),
        ("c2", "eqtrd", "c1 r3"),
        ("c3", "eqtrd", "c2 r4"),
        ("qed", "eqtr4d", "a4 c3"),
    ],
)

ALL = [grpcomconjb, grpcomsub4, grpcomsubsub4]
